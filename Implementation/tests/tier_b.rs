#![cfg(tier_b)]

use alloy_rlp_verified::tier_b::*;

type Decoder = unsafe extern "C" fn(*const u8, usize, *mut HeapOut) -> u32;

#[repr(C)]
struct Guarded {
    before: [u64; 2],
    out: HeapOut,
    after: [u64; 2],
}

fn record() -> Guarded {
    Guarded {
        before: [0x5555; 2],
        out: HeapOut {
            data: 99usize as *mut u8,
            length: 99,
            capacity: 99,
            consumed: 99,
            error: 99,
        },
        after: [0xaaaa; 2],
    }
}

fn check_record(g: &Guarded, code: u32) {
    assert_eq!(g.before, [0x5555; 2]);
    assert_eq!(g.after, [0xaaaa; 2]);
    assert_eq!(code as u64, g.out.error);
    if code != 0 {
        assert_eq!(
            g.out,
            HeapOut {
                error: code as u64,
                ..HeapOut::default()
            }
        );
    }
}

fn decode_bytes(f: Decoder, input: &[u8], expected: Result<(&[u8], usize), u64>) {
    let original = input.to_vec();
    let mut g = record();
    let code = unsafe { f(input.as_ptr(), input.len(), &mut g.out) };
    check_record(&g, code);
    match expected {
        Err(error) => assert_eq!(g.out.error, error, "{input:02x?}"),
        Ok((want, consumed)) => {
            assert_eq!(code, 0, "{input:02x?}");
            assert!(g.out.capacity >= g.out.length);
            assert_eq!(g.out.consumed, consumed);
            let value = unsafe { Vec::from_raw_parts(g.out.data, g.out.length, g.out.capacity) };
            assert_eq!(value, want, "{input:02x?}");
        }
    }
    assert_eq!(input, original);
}

fn decode_words(input: &[u8], expected: Result<(&[u64], usize), u64>) {
    let original = input.to_vec();
    let mut g = record();
    let code = unsafe { rlp_decode_vec_u64(input.as_ptr(), input.len(), &mut g.out) };
    check_record(&g, code);
    match expected {
        Err(error) => assert_eq!(g.out.error, error, "{input:02x?}"),
        Ok((want, consumed)) => {
            assert_eq!(code, 0);
            assert!(g.out.capacity >= g.out.length);
            assert_eq!(g.out.consumed, consumed);
            assert_eq!(g.out.data as usize % 8, 0);
            let value = unsafe {
                Vec::from_raw_parts(g.out.data.cast::<u64>(), g.out.length, g.out.capacity)
            };
            assert_eq!(value, want, "{input:02x?}");
        }
    }
    assert_eq!(input, original);
}

// Appendix B fixtures, deliberately not computed by alloy-rlp.
fn uint(n: u64) -> Vec<u8> {
    if n == 0 {
        return vec![0x80];
    }
    if n < 128 {
        return vec![n as u8];
    }
    let bytes = n.to_be_bytes();
    let payload = &bytes[bytes.iter().position(|&x| x != 0).unwrap()..];
    [vec![0x80 + payload.len() as u8], payload.to_vec()].concat()
}

fn header(list: bool, len: usize) -> Vec<u8> {
    let base = if list { 0xc0 } else { 0x80 };
    if len < 56 {
        return vec![base + len as u8];
    }
    let digits = len.to_be_bytes();
    let digits = &digits[digits.iter().position(|&x| x != 0).unwrap()..];
    [vec![base + 55 + digits.len() as u8], digits.to_vec()].concat()
}

fn string(bytes: &[u8]) -> Vec<u8> {
    if bytes.len() == 1 && bytes[0] < 128 {
        bytes.to_vec()
    } else {
        [header(false, bytes.len()), bytes.to_vec()].concat()
    }
}

#[test]
fn all_decoder_header_errors_and_wrong_kinds() {
    let malformed = [
        (vec![], 1),
        (vec![0x81], 1),
        (vec![0xc1], 1),
        (vec![0x81, 0], 2),
        (vec![0x81, 127], 2),
        (vec![0xb8, 0], 3),
        (vec![0xf9, 0, 56], 3),
        (vec![0xb8, 55], 4),
        (vec![0xf8, 55], 4),
        (vec![0xb8, 56], 1),
        (vec![0xf8, 56], 1),
    ];
    for (input, error) in malformed {
        for f in [
            rlp_decode_vec_u8 as Decoder,
            rlp_decode_bytes,
            rlp_decode_string,
        ] {
            decode_bytes(f, &input, Err(error));
        }
        decode_words(&input, Err(error));
    }
    for width in 1..=8 {
        for base in [0xb7, 0xf7] {
            decode_bytes(
                rlp_decode_bytes,
                &[base + width, 1],
                Err(if width == 1 { 4 } else { 1 }),
            );
            decode_bytes(
                rlp_decode_string,
                &[base + width, 1],
                Err(if width == 1 { 4 } else { 1 }),
            );
            decode_bytes(
                rlp_decode_vec_u8,
                &[base + width, 1],
                Err(if width == 1 { 4 } else { 1 }),
            );
            decode_words(&[base + width, 1], Err(if width == 1 { 4 } else { 1 }));
        }
    }
    decode_bytes(rlp_decode_vec_u8, &[0x80], Err(8));
    decode_words(&[0x80], Err(8));
    decode_bytes(rlp_decode_bytes, &[0xc0], Err(9));
    decode_bytes(rlp_decode_string, &[0xc0], Err(9));
}

#[test]
fn integer_vectors_canonicality_boundaries_and_partial_errors() {
    decode_bytes(rlp_decode_vec_u8, &[0xc0, 0xff], Ok((&[], 1)));
    decode_words(&[0xc0, 0xff], Ok((&[], 1)));
    decode_bytes(
        rlp_decode_vec_u8,
        &[0xc4, 0x80, 1, 0x81, 255, 0xff],
        Ok((&[0, 1, 255], 5)),
    );
    for (input, error) in [
        (vec![0xc1, 0], 3),
        (vec![0xc2, 0x81, 0], 2),
        (vec![0xc2, 0x81, 127], 2),
        (vec![0xc1, 0xc0], 9),
        (vec![0xc1, 0x81, 0x80], 1), // cannot borrow the trailing byte
        (vec![0xc3, 1, 2, 0], 3),    // partial vector must be discarded
        (vec![0xc3, 1, 0x81, 1], 2),
        (vec![0xc3, 1, 0xb8, 55], 4),
    ] {
        decode_bytes(rlp_decode_vec_u8, &input, Err(error));
        decode_words(&input, Err(error));
    }
    decode_bytes(rlp_decode_vec_u8, &[0xc3, 0x82, 1, 0], Err(6));
    decode_bytes(rlp_decode_vec_u8, &[0xc3, 0x82, 0, 1], Err(6));
    decode_words(&[0xc3, 0x82, 0, 1], Err(3));
    decode_words(&[vec![0xca, 0x89], vec![1; 9]].concat(), Err(6));
    decode_words(&[0xc2, 0x82, 1, 0], Err(1));
    let values = [0, 1, 127, 128, 255, 256, u64::MAX];
    let payload: Vec<_> = values.iter().flat_map(|&n| uint(n)).collect();
    let input = [header(true, payload.len()), payload, vec![0xff]].concat();
    decode_words(&input, Ok((&values, input.len() - 1)));
    for count in [3, 4, 5, 7, 8, 9, 55, 56, 255, 256, 4097, 65536] {
        let payload = vec![0x80; count];
        let mut input = [header(true, count), payload].concat();
        let consumed = input.len();
        input.push(0xff);
        decode_bytes(rlp_decode_vec_u8, &input, Ok((&vec![0; count], consumed)));
        decode_words(&input, Ok((&vec![0; count], consumed)));
        // Fail after repeated reallocations, not only after the first push.
        input[consumed - 1] = 0;
        decode_bytes(rlp_decode_vec_u8, &input, Err(3));
        decode_words(&input, Err(3));
    }
}

#[test]
fn owned_binary_and_utf8_strings() {
    for payload in [
        vec![],
        vec![0],
        vec![127],
        vec![0xc2, 0x80],
        vec![0xe0, 0xa0, 0x80],
        vec![0xed, 0x9f, 0xbf],
        vec![0xef, 0xbf, 0xbf],
        vec![0xef, 0xbb, 0xbf],
        vec![0xf0, 0x90, 0x80, 0x80],
        vec![0xf4, 0x8f, 0xbf, 0xbf],
        vec![65; 56],
        vec![65; 256],
    ] {
        let mut input = string(&payload);
        let consumed = input.len();
        input.push(0xff);
        decode_bytes(rlp_decode_bytes, &input, Ok((&payload, consumed)));
        decode_bytes(rlp_decode_string, &input, Ok((&payload, consumed)));
    }
    for payload in [
        vec![0x80],
        vec![0xff],
        vec![0xc0, 0x80],
        vec![0xc2],
        vec![0xe0, 0x9f, 0xbf],
        vec![0xed, 0xa0, 0x80],
        vec![0xe2, 0x82],
        vec![0xf0, 0x8f, 0xbf, 0xbf],
        vec![0xf4, 0x90, 0x80, 0x80],
        vec![0xf5, 0x80, 0x80, 0x80],
    ] {
        let input = string(&payload);
        decode_bytes(rlp_decode_bytes, &input, Ok((&payload, input.len())));
        decode_bytes(rlp_decode_string, &input, Err(11));
    }
    for count in [55, 56, 255, 256, 65535, 65536] {
        let payload = vec![255; count];
        let input = string(&payload);
        decode_bytes(rlp_decode_bytes, &input, Ok((&payload, input.len())));
    }
}

fn encoded(f: impl FnOnce(*mut HeapOut) -> u32, want: &[u8]) {
    let mut g = record();
    let code = f(&mut g.out);
    check_record(&g, code);
    assert_eq!(code, 0);
    assert_eq!(g.out.consumed, 0);
    let value = unsafe { Vec::from_raw_parts(g.out.data, g.out.length, g.out.capacity) };
    assert_eq!(value, want);
}

#[test]
fn allocating_encoders_all_widths_and_string_length_transitions() {
    let mut values = vec![0, u64::MAX];
    for bit in 0..64 {
        values.push(1 << bit);
        values.push((1 << bit) - 1);
    }
    let mut state = 0x123456789abcdef0u64;
    for _ in 0..1000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        values.push(state);
    }
    for value in values {
        encoded(
            |out| unsafe { rlp_encode_u64_vec(value, out) },
            &uint(value),
        );
    }
    for payload in [
        vec![],
        vec![0],
        vec![127],
        vec![128],
        vec![0, 255],
        vec![42; 55],
        vec![42; 56],
        vec![42; 255],
        vec![42; 256],
        vec![42; 65535],
        vec![42; 65536],
    ] {
        let before = payload.clone();
        encoded(
            |out| unsafe { rlp_encode_bytes_vec(payload.as_ptr(), payload.len(), out) },
            &string(&payload),
        );
        assert_eq!(payload, before);
    }
}

#[test]
fn ownership_simultaneous_results_and_reused_output() {
    let mut first = HeapOut::default();
    let mut second = HeapOut::default();
    assert_eq!(unsafe { rlp_encode_u64_vec(u64::MAX, &mut first) }, 0);
    assert_eq!(
        unsafe { rlp_decode_bytes([0x82, 1, 255].as_ptr(), 3, &mut second) },
        0
    );
    let first_value = unsafe { Vec::from_raw_parts(first.data, first.length, first.capacity) };
    let second_value = unsafe { Vec::from_raw_parts(second.data, second.length, second.capacity) };
    for _ in 0..100 {
        decode_words(&[0xc4, 0x80, 1, 0x81, 255], Ok((&[0, 1, 255], 5)));
        decode_bytes(rlp_decode_vec_u8, &[0xc3, 1, 2, 0], Err(3));
    }
    assert_eq!(first_value, uint(u64::MAX));
    assert_eq!(second_value, [1, 255]);
    drop(first_value);
    drop(second_value);
    assert_eq!(
        unsafe { rlp_decode_vec_u8([0xc2, 1, 0].as_ptr(), 3, &mut first) },
        3
    );
    assert_eq!(
        first,
        HeapOut {
            error: 3,
            ..HeapOut::default()
        }
    );
    assert_eq!(
        unsafe { rlp_decode_bytes([0x80].as_ptr(), 1, &mut first) },
        0
    );
    assert_eq!(first.capacity, 0);
    assert_eq!(first.data as usize, 1);
    drop(unsafe { Vec::from_raw_parts(first.data, first.length, first.capacity) });
}

#[test]
fn heap_result_layout_is_exactly_five_words() {
    assert_eq!(core::mem::size_of::<HeapOut>(), 40);
    assert_eq!(core::mem::align_of::<HeapOut>(), 8);
    assert_eq!(core::mem::offset_of!(HeapOut, length), 8);
    assert_eq!(core::mem::offset_of!(HeapOut, capacity), 16);
    assert_eq!(core::mem::offset_of!(HeapOut, consumed), 24);
    assert_eq!(core::mem::offset_of!(HeapOut, error), 32);
}
