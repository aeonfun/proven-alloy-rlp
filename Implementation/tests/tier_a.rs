use alloy_rlp_verified::tier_a::*;
use alloy_rlp_verified::{rlp_header_decode, HeaderOut};

type ScalarDecoder = unsafe extern "C" fn(*const u8, usize, *mut ScalarOut) -> u32;
type ArrayDecoder = unsafe extern "C" fn(*const u8, usize, *mut ArrayOut) -> u32;
type SliceDecoder = unsafe extern "C" fn(*const u8, usize, *mut SliceOut) -> u32;

// Independent Appendix B fixtures, not calls to alloy-rlp's encoders.
fn uint_bytes(n: u128) -> Vec<u8> {
    if n == 0 {
        return vec![0x80];
    }
    if n < 128 {
        return vec![n as u8];
    }
    let bytes = n.to_be_bytes();
    let payload = &bytes[bytes.iter().position(|&b| b != 0).unwrap()..];
    [vec![0x80 + payload.len() as u8], payload.to_vec()].concat()
}

fn scalar(f: ScalarDecoder, input: &[u8], expected: Result<(u128, usize), u64>) {
    let original = input.to_vec();
    let mut out = ScalarOut {
        lo: 99,
        hi: 99,
        consumed: 99,
        error: 99,
    };
    let code = unsafe { f(input.as_ptr(), input.len(), &mut out) };
    let want = match expected {
        Ok((n, consumed)) => ScalarOut {
            lo: n as u64,
            hi: (n >> 64) as u64,
            consumed: consumed as u64,
            error: 0,
        },
        Err(error) => ScalarOut {
            error,
            ..ScalarOut::default()
        },
    };
    assert_eq!(out, want, "{input:02x?}");
    assert_eq!(code as u64, out.error);
    assert_eq!(input, original);
}

fn array(f: ArrayDecoder, input: &[u8], expected: Result<(&[u8], usize), u64>) {
    let original = input.to_vec();
    let mut out = ArrayOut {
        value: [99; 32],
        consumed: 99,
        error: 99,
    };
    let code = unsafe { f(input.as_ptr(), input.len(), &mut out) };
    let mut want = ArrayOut::default();
    match expected {
        Ok((data, consumed)) => {
            want.value[..data.len()].copy_from_slice(data);
            want.consumed = consumed as u64;
        }
        Err(error) => want.error = error,
    }
    assert_eq!(out, want, "{input:02x?}");
    assert_eq!(code as u64, out.error);
    assert_eq!(input, original);
}

fn slice(f: SliceDecoder, input: &[u8], expected: Result<(usize, usize, usize), u64>) {
    let original = input.to_vec();
    let mut out = SliceOut {
        offset: 99,
        length: 99,
        consumed: 99,
        error: 99,
    };
    let code = unsafe { f(input.as_ptr(), input.len(), &mut out) };
    let want = match expected {
        Ok((offset, length, consumed)) => SliceOut {
            offset: offset as u64,
            length: length as u64,
            consumed: consumed as u64,
            error: 0,
        },
        Err(error) => SliceOut {
            error,
            ..SliceOut::default()
        },
    };
    assert_eq!(out, want, "{input:02x?}");
    assert_eq!(code as u64, out.error);
    assert_eq!(input, original);
}

fn encoded(expected: &[u8], f: impl Fn(*mut u8, usize) -> usize) {
    // Every capacity around the exact requirement, plus prefix/suffix canaries.
    for cap in 0..=expected.len() + 3 {
        let mut storage = vec![0x55; cap + 6];
        let count = f(unsafe { storage.as_mut_ptr().add(3) }, cap);
        let mut want = vec![0x55; cap + 6];
        if cap < expected.len() {
            assert_eq!(count, SHORT_OUTPUT);
        } else {
            assert_eq!(count, expected.len());
            want[3..3 + count].copy_from_slice(expected);
        }
        assert_eq!(storage, want, "capacity {cap}");
    }
}

fn malformed() -> Vec<(Vec<u8>, u64)> {
    vec![
        (vec![], 1),
        (vec![0x81], 1),
        (vec![0x82, 1], 1),
        (vec![0x81, 0], 2),
        (vec![0x81, 127], 2),
        (vec![0xb8, 0], 3),
        (vec![0xb9, 0, 56], 3),
        (vec![0xb8, 1], 4),
        (vec![0xb8, 55], 4),
        (vec![0xb8, 56], 1),
        (vec![0xbf, 0, 0, 0, 0, 0, 0, 0], 1),
        ([vec![0xbf], vec![0xff; 8]].concat(), 1),
    ]
}

#[test]
fn header_and_payload_exports() {
    for (input, error) in malformed() {
        let mut out = HeaderOut {
            list: 99,
            payload_length: 99,
            consumed: 99,
            error: 99,
        };
        let code = unsafe { rlp_header_decode(input.as_ptr(), input.len(), &mut out) };
        assert_eq!(
            out,
            HeaderOut {
                error,
                ..HeaderOut::default()
            }
        );
        assert_eq!(code as u64, error);
        for f in [
            rlp_header_decode_bytes_string as SliceDecoder,
            rlp_header_decode_bytes_list,
            rlp_header_decode_str,
        ] {
            slice(f, &input, Err(error));
        }
    }
    let mut out = HeaderOut::default();
    assert_eq!(
        unsafe { rlp_header_decode([0, 9].as_ptr(), 2, &mut out) },
        0
    );
    assert_eq!(
        out,
        HeaderOut {
            list: 0,
            payload_length: 1,
            consumed: 0,
            error: 0
        }
    );
    slice(rlp_header_decode_bytes_string, &[0, 0xff], Ok((0, 1, 1)));
    slice(rlp_header_decode_bytes_string, &[0x80, 1], Ok((1, 0, 1)));
    slice(
        rlp_header_decode_bytes_list,
        &[0xc1, 0xff, 1],
        Ok((1, 1, 2)),
    );
    slice(rlp_header_decode_bytes_list, &[0x80], Err(8));
    slice(rlp_header_decode_bytes_string, &[0xc0], Err(9));
    for n in [55usize, 56, 255, 256, 65535, 65536] {
        let h = match n {
            55 => vec![0xb7],
            56 => vec![0xb8, 56],
            255 => vec![0xb8, 255],
            256 => vec![0xb9, 1, 0],
            65535 => vec![0xb9, 255, 255],
            _ => vec![0xba, 1, 0, 0],
        };
        let input = [h.clone(), vec![42; n], vec![0xff]].concat();
        slice(
            rlp_header_decode_bytes_string,
            &input,
            Ok((h.len(), n, h.len() + n)),
        );
        let mut list = input.clone();
        list[0] += 64;
        slice(
            rlp_header_decode_bytes_list,
            &list,
            Ok((h.len(), n, h.len() + n)),
        );
    }
}

#[test]
fn utf8_scalar_boundaries_and_rejections() {
    for payload in [
        vec![],
        vec![0],
        vec![127],
        vec![0xc2, 0x80],
        vec![0xdf, 0xbf],
        vec![0xe0, 0xa0, 0x80],
        vec![0xed, 0x9f, 0xbf],
        vec![0xee, 0x80, 0x80],
        vec![0xef, 0xbf, 0xbf],
        vec![0xef, 0xbb, 0xbf],
        vec![0xf0, 0x90, 0x80, 0x80],
        vec![0xf4, 0x8f, 0xbf, 0xbf],
    ] {
        let mut input = if payload.len() == 1 && payload[0] < 128 {
            payload.clone()
        } else {
            [vec![0x80 + payload.len() as u8], payload.clone()].concat()
        };
        let consumed = input.len();
        let offset = consumed - payload.len();
        input.push(0xff); // Not part of the UTF-8 payload.
        slice(
            rlp_header_decode_str,
            &input,
            Ok((offset, payload.len(), consumed)),
        );
    }
    for payload in [
        vec![0x80],
        vec![0xbf],
        vec![0xc0, 0x80],
        vec![0xc1, 0xbf],
        vec![0xc2],
        vec![0xc2, 0x7f],
        vec![0xc2, 0xc0],
        vec![0xe0, 0x9f, 0xbf],
        vec![0xe1, 0x80],
        vec![0xe1, 0x7f, 0x80],
        vec![0xe1, 0x80, 0x7f],
        vec![0xed, 0xa0, 0x80],
        vec![0xf0, 0x8f, 0xbf, 0xbf],
        vec![0xf1, 0x80, 0x80],
        vec![0xf1, 0x80, 0x80, 0x7f],
        vec![0xf4, 0x90, 0x80, 0x80],
        vec![0xf5, 0x80, 0x80, 0x80],
        vec![0xff],
    ] {
        let input = [vec![0x80 + payload.len() as u8], payload].concat();
        slice(rlp_header_decode_str, &input, Err(11));
    }
    slice(rlp_header_decode_str, &[0xc0], Err(9));
    slice(rlp_header_decode_str, &[0x83, 0xe2, 0x82], Err(1));
}

#[test]
fn all_unsigned_decoders_and_bool() {
    let fs: [(ScalarDecoder, usize); 5] = [
        (rlp_decode_u8, 1),
        (rlp_decode_u16, 2),
        (rlp_decode_u32, 4),
        (rlp_decode_u64, 8),
        (rlp_decode_u128, 16),
    ];
    for (f, width) in fs {
        for (input, error) in malformed() {
            scalar(f, &input, Err(error));
        }
        scalar(f, &[0], Err(3));
        scalar(f, &[0xc0], Err(9));
        scalar(f, &[0x82, 0, 1], Err(if width == 1 { 6 } else { 3 }));
        scalar(
            f,
            &[vec![0x81 + width as u8], vec![1; width + 1]].concat(),
            Err(6),
        );
        let max = if width == 16 {
            u128::MAX
        } else {
            (1u128 << (8 * width)) - 1
        };
        for n in [0, 1, 127, 128, 255, 256, 1024, max] {
            if n > max {
                continue;
            }
            let input = uint_bytes(n);
            scalar(f, &input, Ok((n, input.len())));
            // Exercise both fast wide loads and the short end-of-buffer fold.
            for tail in [vec![0xff], vec![0xff; 32]] {
                scalar(f, &[input.clone(), tail].concat(), Ok((n, input.len())));
            }
        }
    }
    for (input, error) in malformed() {
        scalar(rlp_decode_bool, &input, Err(error));
    }
    for (input, expected) in [
        (vec![0x80, 0xff], Ok((0, 1))),
        (vec![1, 0xff], Ok((1, 1))),
        (vec![0], Err(3)),
        (vec![2], Err(12)),
        (vec![0x81, 255], Err(12)),
        (vec![0x82, 1, 0], Err(6)),
        (vec![0xc0], Err(9)),
    ] {
        scalar(rlp_decode_bool, &input, expected);
    }
}

#[test]
fn arrays_and_exact_decode() {
    for (f, n) in [
        (rlp_decode_array20 as ArrayDecoder, 20),
        (rlp_decode_array32, 32),
    ] {
        for (input, error) in malformed() {
            array(f, &input, Err(error));
        }
        array(f, &[0x80], Err(7));
        array(f, &[0xc0], Err(9));
        for size in [n - 1, n + 1] {
            array(
                f,
                &[vec![0x80 + size as u8], vec![0; size]].concat(),
                Err(7),
            );
        }
        let payload = vec![0; n];
        let input = [vec![0x80 + n as u8], payload.clone(), vec![0xff; 16]].concat();
        array(f, &input, Ok((&payload, n + 1)));
        array(f, &input[..n], Err(1));
    }
    for (input, error) in malformed() {
        scalar(rlp_decode_exact_u64, &input, Err(error));
        array(rlp_decode_exact_array32, &input, Err(error));
    }
    for n in [0, 1, 128, u64::MAX as u128] {
        let input = uint_bytes(n);
        scalar(rlp_decode_exact_u64, &input, Ok((n, input.len())));
        for tail in [0, 0x80, 0xff] {
            scalar(
                rlp_decode_exact_u64,
                &[input.clone(), vec![tail]].concat(),
                Err(7),
            );
        }
    }
    scalar(rlp_decode_exact_u64, &[0], Err(3));
    scalar(rlp_decode_exact_u64, &[0xc0], Err(9));
    scalar(
        rlp_decode_exact_u64,
        &[vec![0x89], vec![1; 9]].concat(),
        Err(6),
    );
    let payload = vec![0xff; 32];
    let input = [vec![0xa0], payload.clone()].concat();
    array(rlp_decode_exact_array32, &input, Ok((&payload, 33)));
    for tail in [0, 0x80, 0xff] {
        array(
            rlp_decode_exact_array32,
            &[input.clone(), vec![tail]].concat(),
            Err(7),
        );
    }
    array(rlp_decode_exact_array32, &[0xc0], Err(9));
    array(rlp_decode_exact_array32, &[0x80], Err(7));
}

#[test]
fn all_encoders_lengths_capacity_and_repeated_calls() {
    for (n, header) in [
        (0, vec![0x80]),
        (1, vec![0x81]),
        (55, vec![0xb7]),
        (56, vec![0xb8, 56]),
        (255, vec![0xb8, 255]),
        (256, vec![0xb9, 1, 0]),
        (65536, vec![0xba, 1, 0, 0]),
        (usize::MAX, [vec![0xbf], vec![255; 8]].concat()),
    ] {
        for flag in [0, 1, 2, u64::MAX] {
            let mut expected = header.clone();
            if flag != 0 {
                expected[0] += 64;
            }
            assert_eq!(rlp_header_length(flag, n), expected.len());
            encoded(&expected, |out, cap| unsafe {
                rlp_header_encode(flag, n, out, cap)
            });
        }
    }
    for flag in [0, 1, 2, u64::MAX] {
        let expected = [if flag == 0 { 0x80 } else { 1 }];
        assert_eq!(rlp_length_bool(flag), 1);
        encoded(&expected, |out, cap| unsafe {
            rlp_encode_bool(flag, out, cap)
        });
    }
    for n in [
        0u128,
        1,
        127,
        128,
        255,
        256,
        1024,
        u64::MAX as u128,
        1u128 << 64,
        u128::MAX,
    ] {
        let expected = uint_bytes(n);
        let (lo, hi) = (n as u64, (n >> 64) as u64);
        assert_eq!(rlp_length_u128(lo, hi), expected.len());
        encoded(&expected, |out, cap| unsafe {
            rlp_encode_u128(lo, hi, out, cap)
        });
        if hi == 0 {
            assert_eq!(rlp_length_u64(lo), expected.len());
            encoded(&expected, |out, cap| unsafe {
                rlp_encode_u64(lo, out, cap)
            });
        }
    }
    for bytes in [
        vec![],
        vec![0],
        vec![127],
        vec![128],
        vec![0, 255],
        vec![42; 55],
        vec![42; 56],
        vec![42; 255],
        vec![42; 256],
    ] {
        let expected = if bytes.len() == 1 && bytes[0] < 128 {
            bytes.clone()
        } else {
            let header = match bytes.len() {
                0..=55 => vec![0x80 + bytes.len() as u8],
                56..=255 => vec![0xb8, bytes.len() as u8],
                _ => vec![0xb9, 1, 0],
            };
            [header, bytes.clone()].concat()
        };
        assert_eq!(
            unsafe { rlp_length_bytes(bytes.as_ptr(), bytes.len()) },
            expected.len()
        );
        encoded(&expected, |out, cap| unsafe {
            rlp_encode_bytes(bytes.as_ptr(), bytes.len(), out, cap)
        });
    }
    let bytes = [0u8; 32];
    let expected = [vec![0xa0], bytes.to_vec()].concat();
    assert_eq!(unsafe { rlp_length_array32(&bytes) }, 33);
    encoded(&expected, |out, cap| unsafe {
        rlp_encode_array32(&bytes, out, cap)
    });
    for values in [
        vec![],
        vec![0, 1, 128, 1024],
        vec![0; 55],
        vec![0; 56],
        vec![0; 256],
    ] {
        let payload: Vec<_> = values.iter().flat_map(|&n| uint_bytes(n as u128)).collect();
        let header = match payload.len() {
            0..=55 => vec![0xc0 + payload.len() as u8],
            56..=255 => vec![0xf8, payload.len() as u8],
            _ => vec![0xf9, (payload.len() / 256) as u8, payload.len() as u8],
        };
        let expected = [header, payload].concat();
        assert_eq!(
            unsafe { rlp_list_length_u64(values.as_ptr(), values.len()) },
            expected.len()
        );
        encoded(&expected, |out, cap| unsafe {
            rlp_encode_list_u64(values.as_ptr(), values.len(), out, cap)
        });
    }
    // Reuse the same buffer across success, short-output, then success.
    let mut buffer = [0x55; 16];
    assert_eq!(unsafe { rlp_encode_u64(1024, buffer.as_mut_ptr(), 16) }, 3);
    let previous = buffer;
    assert_eq!(
        unsafe { rlp_encode_u128(0, 1, buffer.as_mut_ptr(), 2) },
        SHORT_OUTPUT
    );
    assert_eq!(buffer, previous);
    assert_eq!(unsafe { rlp_encode_bool(0, buffer.as_mut_ptr(), 16) }, 1);
    assert_eq!(&buffer[..3], &[0x80, 4, 0]);
}

#[test]
fn u64_all_byte_widths_and_deterministic_round_trips() {
    let mut values = vec![0, u64::MAX];
    for bit in 0..64 {
        values.push(1u64 << bit);
        values.push((1u64 << bit) - 1);
    }
    let mut n = 0x6a09e667f3bcc909u64;
    for _ in 0..1000 {
        n = n
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        values.push(n);
    }
    for n in values {
        let expected = uint_bytes(n as u128);
        let mut actual = [0x55; 16];
        let count = unsafe { rlp_encode_u64(n, actual.as_mut_ptr(), actual.len()) };
        assert_eq!(&actual[..count], expected);
        assert_eq!(rlp_length_u64(n), count);
        scalar(
            rlp_decode_exact_u64,
            &actual[..count],
            Ok((n as u128, count)),
        );
    }
}

#[test]
fn result_record_layouts_have_no_unspecified_padding() {
    assert_eq!(core::mem::size_of::<HeaderOut>(), 32);
    assert_eq!(core::mem::size_of::<SliceOut>(), 32);
    assert_eq!(core::mem::size_of::<ScalarOut>(), 32);
    assert_eq!(core::mem::size_of::<ArrayOut>(), 48);
    assert_eq!(core::mem::offset_of!(ArrayOut, consumed), 32);
    assert_eq!(core::mem::offset_of!(ArrayOut, error), 40);
}
