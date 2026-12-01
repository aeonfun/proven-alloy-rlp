// Allocation instrumentation belongs to the non-heap view. Tier B installs
// its own global allocator and is regression-tested separately.
#![cfg(all(tier_c, feature = "fixed-size", not(tier_b)))]

use alloy_rlp_verified::tier_a::ScalarOut;
use alloy_rlp_verified::tier_c::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::mem::{align_of, size_of, MaybeUninit};

struct CountAlloc;
thread_local! {
    static ALLOCS: Cell<Option<usize>> = const { Cell::new(None) };
}
fn count_alloc() {
    let _ = ALLOCS.try_with(|n| {
        if let Some(count) = n.get() {
            n.set(Some(count + 1));
        }
    });
}
unsafe impl GlobalAlloc for CountAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count_alloc();
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count_alloc();
        System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        count_alloc();
        System.realloc(ptr, layout, size)
    }
}
#[global_allocator]
static ALLOCATOR: CountAlloc = CountAlloc;

fn no_alloc<T>(f: impl FnOnce() -> T) -> T {
    ALLOCS.with(|n| n.set(Some(0)));
    let result = f();
    let count = ALLOCS.with(|n| n.replace(None)).unwrap();
    assert_eq!(count, 0, "the export allocated");
    result
}

// Independent Appendix B fixtures, no alloy-rlp encode/decode calls.
fn uint_wire(n: u64) -> Vec<u8> {
    if n == 0 {
        return vec![0x80];
    }
    if n < 128 {
        return vec![n as u8];
    }
    let digits = n.to_be_bytes();
    let payload = &digits[digits.iter().position(|&b| b != 0).unwrap()..];
    [vec![0x80 + payload.len() as u8], payload.to_vec()].concat()
}
fn header(list: bool, len: usize) -> Vec<u8> {
    let base = if list { 0xc0 } else { 0x80 };
    if len < 56 {
        return vec![base + len as u8];
    }
    let digits = len.to_be_bytes();
    let digits = &digits[digits.iter().position(|&b| b != 0).unwrap()..];
    [vec![base + 55 + digits.len() as u8], digits.to_vec()].concat()
}
fn string_wire(bytes: &[u8]) -> Vec<u8> {
    if bytes.len() == 1 && bytes[0] < 128 {
        return bytes.to_vec();
    }
    [header(false, bytes.len()), bytes.to_vec()].concat()
}
fn list_wire(values: &[u64]) -> Vec<u8> {
    let payload: Vec<u8> = values.iter().flat_map(|&n| uint_wire(n)).collect();
    [header(true, payload.len()), payload].concat()
}
unsafe fn cursor_words(cursor: &RlpCursor<'_>) -> [usize; 2] {
    (cursor as *const RlpCursor<'_>).cast::<[usize; 2]>().read()
}
fn open(bytes: &[u8]) -> RlpCursor<'_> {
    let mut cursor = MaybeUninit::uninit();
    assert_eq!(
        no_alloc(|| unsafe { rlp_new(bytes.as_ptr(), bytes.len(), cursor.as_mut_ptr()) }),
        0
    );
    unsafe { cursor.assume_init() }
}
fn next(cursor: &mut RlpCursor<'_>, expected: NextOut) {
    let mut out = NextOut {
        value: 99,
        present: 99,
        consumed: 99,
        error: 99,
    };
    let code = no_alloc(|| unsafe { rlp_get_next_u64(cursor, &mut out) });
    assert_eq!(code as u64, expected.error);
    assert_eq!(out, expected);
}

#[test]
fn new_layout_opaque_payload_suffix_and_errors() {
    assert_eq!(size_of::<RlpCursor<'_>>(), 16);
    assert_eq!(align_of::<RlpCursor<'_>>(), 8);
    assert_eq!(size_of::<NextOut>(), 32);
    for payload_len in [0, 1, 55, 56, 255, 256] {
        let mut bytes = header(true, payload_len);
        let offset = bytes.len();
        bytes.extend(vec![0xff; payload_len]); // malformed items still open
        bytes.extend([1, 2]); // outside suffix is not part of cursor
        let original = bytes.clone();
        let cursor = open(&bytes);
        assert_eq!(
            unsafe { cursor_words(&cursor) },
            [bytes.as_ptr() as usize + offset, payload_len]
        );
        assert_eq!(bytes, original);
    }
    let errors: &[(&[u8], u32)] = &[
        (&[], 1),
        (&[0xc1], 1),
        (&[0xb9, 1], 1),
        (&[0xf8, 56], 1),
        (&[0x81, 0], 2),
        (&[0x81, 127], 2),
        (&[0xb8, 0], 3),
        (&[0xf8, 0], 3),
        (&[0xb8, 1], 4),
        (&[0xf8, 55], 4),
        (&[0], 8),
        (&[0x80], 8),
        (&[0x81, 128], 8),
    ];
    for &(bytes, code) in errors {
        let mut cursor = MaybeUninit::<RlpCursor<'_>>::uninit();
        unsafe { cursor.as_mut_ptr().cast::<u8>().write_bytes(0xa5, 16) };
        assert_eq!(
            no_alloc(|| unsafe { rlp_new(bytes.as_ptr(), bytes.len(), cursor.as_mut_ptr()) }),
            code
        );
        let untouched = unsafe { cursor.as_ptr().cast::<[u8; 16]>().read() };
        assert_eq!(untouched, [0xa5; 16], "{bytes:02x?}");
    }
}

#[test]
fn next_sequence_zero_none_and_outer_boundary() {
    let bytes = [0xc7, 0x80, 1, 0x81, 128, 0x82, 1, 0, 0xff];
    let mut cursor = open(&bytes);
    let mut offset = 1;
    for (value, consumed) in [(0, 1), (1, 1), (128, 2), (256, 3)] {
        next(
            &mut cursor,
            NextOut {
                value,
                present: 1,
                consumed,
                error: 0,
            },
        );
        offset += consumed as usize;
        assert_eq!(
            unsafe { cursor_words(&cursor) },
            [bytes.as_ptr() as usize + offset, 8 - offset]
        );
    }
    let end = unsafe { cursor_words(&cursor) };
    next(&mut cursor, NextOut::default());
    next(&mut cursor, NextOut::default());
    assert_eq!(unsafe { cursor_words(&cursor) }, end);
    assert_eq!(bytes[8], 0xff);

    // The byte just outside the list would complete the inner string. It must
    // NOT be read as part of the remaining payload.
    let truncated = [0xc1, 0x81, 128];
    let mut cursor = open(&truncated);
    next(
        &mut cursor,
        NextOut {
            error: 1,
            ..NextOut::default()
        },
    );

    for value in (0..64).map(|bit| 1u64 << bit).chain([u64::MAX]) {
        let wire = uint_wire(value);
        let consumed = wire.len();
        let bytes = [header(true, consumed), wire, vec![0xff]].concat();
        let mut cursor = open(&bytes);
        next(
            &mut cursor,
            NextOut {
                value,
                present: 1,
                consumed: consumed as u64,
                error: 0,
            },
        );
        next(&mut cursor, NextOut::default());
        assert_eq!(
            unsafe { cursor_words(&cursor) },
            [bytes.as_ptr() as usize + 1 + consumed, 0]
        );
    }
}

#[test]
fn next_errors_rollback_after_prior_success_and_retry() {
    let errors: &[(&[u8], u64)] = &[
        (&[0], 3),
        (&[0x81, 0], 2),
        (&[0x81, 127], 2),
        (&[0x82, 0, 1], 3),
        (&[0xb8, 0], 3),
        (&[0xb8, 1], 4),
        (&[0xb9, 1], 1),
        (&[0xb8, 56], 1),
        (&[0xc0], 9),
        (&[0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9], 6),
    ];
    for &(bad, code) in errors {
        let bytes = [vec![0xc1 + bad.len() as u8, 1], bad.to_vec()].concat();
        let original = bytes.clone();
        let mut cursor = open(&bytes);
        next(
            &mut cursor,
            NextOut {
                value: 1,
                present: 1,
                consumed: 1,
                error: 0,
            },
        );
        let before = unsafe { cursor_words(&cursor) };
        for _ in 0..2 {
            next(
                &mut cursor,
                NextOut {
                    error: code,
                    ..NextOut::default()
                },
            );
            assert_eq!(unsafe { cursor_words(&cursor) }, before, "{bad:02x?}");
        }
        assert_eq!(bytes, original);
    }
}

#[test]
fn nonzero_decoder_range_canonicality_suffix_and_errors() {
    for n in (0..64).map(|bit| 1u64 << bit).chain([u64::MAX]) {
        let mut bytes = uint_wire(n);
        let consumed = bytes.len();
        bytes.extend([0xff, 0]);
        let mut out = ScalarOut::default();
        assert_eq!(
            no_alloc(|| unsafe { rlp_decode_nonzero_u64(bytes.as_ptr(), bytes.len(), &mut out) }),
            0
        );
        assert_eq!(
            out,
            ScalarOut {
                lo: n,
                hi: 0,
                consumed: consumed as u64,
                error: 0,
            }
        );
    }
    let errors: &[(&[u8], u64)] = &[
        (&[], 1),
        (&[0x81], 1),
        (&[0xb9, 1], 1),
        (&[0xb8, 56], 1),
        (&[0x81, 0], 2),
        (&[0x81, 127], 2),
        (&[0], 3),
        (&[0x82, 0, 1], 3),
        (&[0xb8, 0], 3),
        (&[0xb8, 1], 4),
        (&[0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9], 6),
        (&[0xc0], 9),
        (&[0x80, 1], 13),
    ];
    for &(bytes, error) in errors {
        let mut out = ScalarOut {
            lo: 99,
            hi: 99,
            consumed: 99,
            error: 99,
        };
        assert_eq!(
            no_alloc(|| unsafe { rlp_decode_nonzero_u64(bytes.as_ptr(), bytes.len(), &mut out) })
                as u64,
            error
        );
        assert_eq!(
            out,
            ScalarOut {
                error,
                ..ScalarOut::default()
            }
        );
    }
}

fn check_output(expected: &[u8], mut encode: impl FnMut(*mut u8, usize) -> usize) {
    for cap in 0..=expected.len() + 1 {
        let mut output = vec![0xa5; cap + 2];
        let result = no_alloc(|| encode(unsafe { output.as_mut_ptr().add(1) }, cap));
        if cap < expected.len() {
            assert_eq!(result, usize::MAX);
            assert_eq!(output, vec![0xa5; cap + 2]);
        } else {
            assert_eq!(result, expected.len());
            assert_eq!(&output[1..1 + result], expected);
            assert!(output[1 + result..].iter().all(|&b| b == 0xa5));
        }
        assert_eq!(output[0], 0xa5); // guard before the supplied slice
    }
}

#[test]
fn nonzero_encoder_and_length_all_width_boundaries() {
    for bit in 0..64 {
        let power = 1u64 << bit;
        for value in [power, power.saturating_add(1), u64::MAX] {
            let wire = uint_wire(value);
            assert_eq!(no_alloc(|| rlp_length_nonzero_u64(value)), wire.len());
            check_output(&wire, |out, cap| unsafe {
                rlp_encode_nonzero_u64(value, out, cap)
            });
        }
    }
    assert_eq!(no_alloc(|| rlp_length_nonzero_u64(0)), usize::MAX);
    let mut output = [0xa5; 10];
    assert_eq!(
        no_alloc(|| unsafe { rlp_encode_nonzero_u64(0, output.as_mut_ptr(), output.len()) }),
        usize::MAX
    );
    assert_eq!(output, [0xa5; 10]);
}

#[test]
fn str_utf8_and_wire_length_boundaries() {
    let mut valid = vec![
        vec![],
        vec![0],
        vec![127],
        b"cat".to_vec(),
        vec![0xc2, 0x80],
        vec![0xe2, 0x82, 0xac],
        vec![0xef, 0xbb, 0xbf],
        vec![0xef, 0xbf, 0xbf],
        vec![0xf4, 0x8f, 0xbf, 0xbf],
    ];
    valid.extend([55, 56, 255, 256].map(|n| vec![b'x'; n]));
    for bytes in valid {
        let wire = string_wire(&bytes);
        assert_eq!(
            no_alloc(|| unsafe { rlp_length_str(bytes.as_ptr(), bytes.len()) }),
            wire.len()
        );
        let original = bytes.clone();
        check_output(&wire, |out, cap| unsafe {
            rlp_encode_str(bytes.as_ptr(), bytes.len(), out, cap)
        });
        assert_eq!(bytes, original);
    }
    let invalid: &[&[u8]] = &[
        &[0x80],
        &[0xbf],
        &[0xc0, 0x80],
        &[0xc1, 0xbf],
        &[0xc2],
        &[0xc2, 0x7f],
        &[0xe0, 0x9f, 0xbf],
        &[0xed, 0xa0, 0x80],
        &[0xe2, 0x82],
        &[0xf0, 0x8f, 0xbf, 0xbf],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf5, 0x80, 0x80, 0x80],
        &[0xff],
        &[0xf0, 0x90, 0x80],
        &[b'a', 0x80, b'z'],
    ];
    for &bytes in invalid {
        assert_eq!(
            no_alloc(|| unsafe { rlp_length_str(bytes.as_ptr(), bytes.len()) }),
            usize::MAX
        );
        for cap in [0, 10] {
            let mut out = [0xa5; 10];
            assert_eq!(
                no_alloc(|| unsafe {
                    rlp_encode_str(bytes.as_ptr(), bytes.len(), out.as_mut_ptr(), cap)
                }),
                usize::MAX
            );
            assert_eq!(out, [0xa5; 10]);
        }
    }
}

#[test]
fn fixed_size_zero_maximum_and_every_width() {
    let mut values = vec![0, u64::MAX];
    for bit in 0..64 {
        let n = 1u64 << bit;
        values.extend([n - 1, n, n + 1]);
    }
    for value in values {
        check_output(&uint_wire(value), |out, cap| unsafe {
            rlp_encode_fixed_size_u64(value, out, cap)
        });
    }
}

#[test]
fn iter_empty_duplicates_short_long_and_multiple_passes() {
    let mut inputs = vec![
        vec![],
        vec![0],
        vec![0, 1, 0, 128, 256, u64::MAX],
        vec![u64::MAX; 6],
        vec![u64::MAX; 7],
    ];
    inputs.extend([55, 56, 255, 256].map(|n| vec![0; n]));
    for values in inputs {
        let original = values.clone();
        check_output(&list_wire(&values), |out, cap| unsafe {
            rlp_encode_iter_u64(values.as_ptr(), values.len(), out, cap)
        });
        assert_eq!(values, original);
    }
}
