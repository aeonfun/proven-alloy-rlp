#![cfg(tier_c_heap)]

use alloy_rlp_verified::{tier_b::*, tier_c_heap::*};

// Independent Appendix B fixtures, never computed using alloy-rlp.
fn header(list: bool, len: usize) -> Vec<u8> {
    let base = if list { 192 } else { 128 };
    if len < 56 {
        return vec![base + len as u8];
    }
    let be = len.to_be_bytes();
    let digits = &be[be.iter().position(|&b| b != 0).unwrap()..];
    [vec![base + 55 + digits.len() as u8], digits.to_vec()].concat()
}
fn list(payload: &[u8]) -> Vec<u8> {
    [header(true, payload.len()), payload.to_vec()].concat()
}
fn uint(n: u64) -> Vec<u8> {
    if n == 0 {
        return vec![128];
    }
    if n < 128 {
        return vec![n as u8];
    }
    let be = n.to_be_bytes();
    let digits = &be[be.iter().position(|&b| b != 0).unwrap()..];
    [vec![128 + digits.len() as u8], digits.to_vec()].concat()
}
fn words(values: &[u64]) -> Vec<u8> {
    list(&values.iter().flat_map(|&v| uint(v)).collect::<Vec<_>>())
}
fn nested(values: &[Vec<u8>]) -> Vec<u8> {
    list(
        &values
            .iter()
            .flat_map(|v| words(&v.iter().map(|&b| b as u64).collect::<Vec<_>>()))
            .collect::<Vec<_>>(),
    )
}

#[repr(C)]
struct Guard<T> {
    before: [u64; 2],
    out: T,
    after: [u64; 2],
}
fn guarded<T>(out: T) -> Guard<T> {
    Guard {
        before: [0x1234; 2],
        out,
        after: [0xabcd; 2],
    }
}
fn guard_ok<T>(g: &Guard<T>) {
    assert_eq!(g.before, [0x1234; 2]);
    assert_eq!(g.after, [0xabcd; 2]);
}
fn arbitrary() -> HeapOut {
    HeapOut {
        data: 99usize as *mut u8,
        length: 99,
        capacity: 99,
        consumed: 99,
        error: 99,
    }
}
unsafe fn take<T>(out: HeapOut) -> Vec<T> {
    assert!(out.length <= out.capacity);
    Vec::from_raw_parts(out.data.cast(), out.length, out.capacity)
}
fn nested_decode(input: &[u8], want: Result<(Vec<Vec<u8>>, usize), u64>) {
    let before = input.to_vec();
    let mut g = guarded(arbitrary());
    let code = unsafe { rlp_decode_vec_vec_u8(input.as_ptr(), input.len(), &mut g.out) };
    guard_ok(&g);
    match want {
        Err(error) => {
            assert_eq!(code as u64, error, "{input:02x?}");
            assert_eq!(
                g.out,
                HeapOut {
                    error,
                    ..HeapOut::default()
                }
            );
        }
        Ok((want, consumed)) => {
            assert_eq!(code, 0, "{input:02x?}");
            assert_eq!(g.out.error, 0);
            assert_eq!(g.out.consumed, consumed);
            let descriptors = unsafe { take::<OwnedBytes>(g.out) };
            if want.is_empty() {
                assert_eq!(descriptors.capacity(), 0);
                assert_eq!(descriptors.as_ptr() as usize, 8);
            }
            let values: Vec<Vec<u8>> = descriptors
                .iter()
                .map(|d| unsafe { Vec::from_raw_parts(d.data, d.length, d.capacity) })
                .collect();
            assert_eq!(values, want);
            // Children and descriptor array each own a different allocation.
            drop(values);
            drop(descriptors);
        }
    }
    assert_eq!(input, before);
}
fn raw(input: &[u8], want: Result<(bool, Vec<ItemSpan>, usize, usize, usize), u64>) {
    let before = input.to_vec();
    let mut g = guarded(RawOut {
        kind: 99,
        offset: 99,
        length: 99,
        data: 99usize as *mut ItemSpan,
        capacity: 99,
        consumed: 99,
        error: 99,
    });
    let code = unsafe { rlp_header_decode_raw(input.as_ptr(), input.len(), &mut g.out) };
    guard_ok(&g);
    match want {
        Err(error) => {
            assert_eq!(code as u64, error, "{input:02x?}");
            assert_eq!(g.out.error, error);
            assert_eq!(
                [
                    g.out.kind,
                    g.out.offset,
                    g.out.length,
                    g.out.data as usize,
                    g.out.capacity,
                    g.out.consumed
                ],
                [0; 6]
            );
        }
        Ok((is_list, spans, offset, length, consumed)) => {
            assert_eq!(code, 0, "{input:02x?}");
            assert_eq!(g.out.error, 0);
            assert_eq!(g.out.kind, is_list as usize);
            assert_eq!(g.out.offset, offset);
            assert_eq!(g.out.length, length);
            assert_eq!(g.out.consumed, consumed);
            if is_list {
                let actual =
                    unsafe { Vec::from_raw_parts(g.out.data, g.out.length, g.out.capacity) };
                assert_eq!(actual.capacity(), actual.len());
                if actual.is_empty() {
                    assert_eq!(actual.as_ptr() as usize, 8);
                }
                assert_eq!(actual, spans);
            } else {
                assert!(g.out.data.is_null());
                assert_eq!(g.out.capacity, 0);
            }
        }
    }
    assert_eq!(input, before);
}

#[test]
fn stable_record_layouts() {
    use core::mem::{align_of, offset_of, size_of};
    assert_eq!((size_of::<RawOut>(), align_of::<RawOut>()), (56, 8));
    assert_eq!(offset_of!(RawOut, data), 24);
    assert_eq!(offset_of!(RawOut, error), 48);
    assert_eq!((size_of::<ItemSpan>(), align_of::<ItemSpan>()), (16, 8));
    assert_eq!((size_of::<OwnedBytes>(), align_of::<OwnedBytes>()), (24, 8));
    assert_eq!(offset_of!(OwnedBytes, length), 8);
    assert_eq!(offset_of!(OwnedBytes, capacity), 16);
    assert_eq!((size_of::<ByteSlice>(), align_of::<ByteSlice>()), (16, 8));
}

#[test]
fn raw_is_shallow_and_preserves_encoded_spans() {
    raw(&[0], Ok((false, vec![], 0, 1, 1)));
    raw(&[128, 255], Ok((false, vec![], 1, 0, 1)));
    raw(&[129, 255, 0], Ok((false, vec![], 1, 1, 2)));
    raw(&[192, 255], Ok((true, vec![], 0, 0, 1)));
    raw(
        &[196, 0, 128, 193, 129, 255],
        Ok((
            true,
            vec![
                ItemSpan {
                    offset: 1,
                    length: 1,
                },
                ItemSpan {
                    offset: 2,
                    length: 1,
                },
                ItemSpan {
                    offset: 3,
                    length: 2,
                },
            ],
            0,
            3,
            5,
        )),
    ); // 0 is a legal raw string, and c1 81 has an opaque malformed descendant.
    raw(&[193, 129, 128], Err(1)); // suffix cannot complete an item inside the list
    raw(&[194, 129, 0], Err(2));
    for count in [1, 30, 31, 32, 33, 34, 55, 56, 255, 256, 4097] {
        let payload = vec![128; count];
        let mut input = list(&payload);
        let offset = input.len() - count;
        let consumed = input.len();
        input.push(255);
        raw(
            &input,
            Ok((
                true,
                (0..count)
                    .map(|i| ItemSpan {
                        offset: offset + i,
                        length: 1,
                    })
                    .collect(),
                0,
                count,
                consumed,
            )),
        );
        input[consumed - 1] = 129;
        raw(&input, Err(1));
    }
    for count in [55, 56, 255, 256, 65535, 65536] {
        let mut input = [header(false, count), vec![255; count]].concat();
        let offset = input.len() - count;
        let consumed = input.len();
        input.push(0);
        raw(&input, Ok((false, vec![], offset, count, consumed)));
    }
}

#[test]
fn malformed_headers_every_long_width_and_error_priority() {
    for (input, error) in [
        (vec![], 1),
        (vec![129], 1),
        (vec![193], 1),
        (vec![129, 0], 2),
        (vec![129, 127], 2),
        (vec![184, 0], 3),
        (vec![249, 0, 56], 3),
        (vec![184, 55], 4),
        (vec![248, 55], 4),
        (vec![184, 56], 1),
        (vec![248, 56], 1),
    ] {
        raw(&input, Err(error));
        nested_decode(&input, Err(error));
        append(&input, vec![7], error, &[7], None);
    }
    for width in 1..=8 {
        for base in [183, 247] {
            let truncated = vec![base + width, 1];
            let error = if width == 1 { 4 } else { 1 };
            raw(&truncated, Err(error));
            nested_decode(&truncated, Err(error));
            append(&truncated, vec![], error, &[], None);
            let mut zero_length = vec![base + width];
            zero_length.extend(vec![0; width as usize]);
            raw(&zero_length, Err(3));
            nested_decode(&zero_length, Err(3));
            append(&zero_length, vec![], 3, &[], None);
        }
    }
}

#[test]
fn nested_lists_not_byte_strings_and_partial_failure_cleanup() {
    nested_decode(&[192, 255], Ok((vec![], 1)));
    nested_decode(&[193, 192], Ok((vec![vec![]], 2)));
    nested_decode(&[194, 193, 128, 255], Ok((vec![vec![0]], 3)));
    nested_decode(
        &[197, 192, 195, 128, 129, 255],
        Ok((vec![vec![], vec![0, 255]], 6)),
    );
    for (input, error) in [
        (vec![128], 8),
        (vec![193, 128], 8),
        (vec![194, 193, 0], 3),
        (vec![195, 194, 129, 1], 2),
        (vec![194, 193, 192], 9),
        (vec![196, 195, 130, 1, 0], 6),
        (vec![194, 193, 129, 128], 1),
        (vec![195, 192, 193, 0], 3),
        (vec![195, 192, 184, 55], 4),
    ] {
        nested_decode(&input, Err(error));
    }
    for count in [3, 4, 5, 31, 32, 33, 55, 56, 255, 256, 4097] {
        let values = vec![vec![0, 1, 127, 128, 255]; count];
        let mut input = nested(&values);
        let consumed = input.len();
        input.push(255);
        nested_decode(&input, Ok((values, consumed)));
        input[consumed - 1] = 0; // failure after many inner allocations
        nested_decode(&input, Err(2)); // explicit one-byte string 81 00
    }
}

fn encoded(f: impl FnOnce(*mut HeapOut) -> u32, want: &[u8]) {
    let mut g = guarded(arbitrary());
    assert_eq!(f(&mut g.out), 0);
    guard_ok(&g);
    assert_eq!((g.out.error, g.out.consumed), (0, 0));
    assert_eq!(g.out.capacity, want.len());
    assert_eq!(unsafe { take::<u8>(g.out) }, want);
}

#[test]
fn actual_vec_u64_encodable_all_widths_and_growth() {
    let mut values = vec![0, 1, 127, 128, 255, 256, u64::MAX];
    for bit in 0..64 {
        values.extend([1 << bit, (1 << bit) - 1]);
    }
    let mut state = 0x123456789abcdef0u64;
    for _ in 0..1000 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        values.push(state);
    }
    for n in [0, 1, 3, 4, 5, 55, 56, 255, 256, values.len()] {
        let input = &values[..n];
        let before = input.to_vec();
        let want = words(input);
        encoded(
            |out| unsafe { rlp_encode_vec_u64(input.as_ptr(), input.len(), out) },
            &want,
        );
        assert_eq!(
            unsafe { rlp_length_vec_u64(input.as_ptr(), input.len()) },
            want.len()
        );
        assert_eq!(input, before);
    }
}

#[test]
fn actual_nested_encodable_length_boundaries() {
    for values in [
        vec![],
        vec![vec![]],
        vec![vec![0]],
        vec![vec![], vec![0, 1, 127, 128, 255], vec![]],
        vec![vec![0; 55]],
        vec![vec![0; 56]],
        vec![vec![255; 255]],
        vec![vec![255; 256]],
        vec![vec![]; 256],
        vec![vec![0; 65536]],
    ] {
        let before = values.clone();
        let descriptors: Vec<_> = values
            .iter()
            .map(|v| ByteSlice {
                data: v.as_ptr(),
                length: v.len(),
            })
            .collect();
        let want = nested(&values);
        encoded(
            |out| unsafe { rlp_encode_vec_vec_u8(descriptors.as_ptr(), descriptors.len(), out) },
            &want,
        );
        assert_eq!(
            unsafe { rlp_length_vec_vec_u8(descriptors.as_ptr(), descriptors.len()) },
            want.len()
        );
        assert_eq!(values, before);
    }
}

fn own(values: Vec<u64>) -> HeapOut {
    let mut values = core::mem::ManuallyDrop::new(values);
    HeapOut {
        data: values.as_mut_ptr().cast(),
        length: values.len(),
        capacity: values.capacity(),
        consumed: 99,
        error: 99,
    }
}
fn append(input: &[u8], values: Vec<u64>, error: u64, want: &[u64], consumed: Option<usize>) {
    let before = input.to_vec();
    let old = values.as_ptr();
    let capacity = values.capacity();
    let mut g = guarded(own(values));
    assert_eq!(
        unsafe { rlp_decode_append_u64(input.as_ptr(), input.len(), &mut g.out) } as u64,
        error
    );
    guard_ok(&g);
    assert_eq!(g.out.error, error);
    assert_eq!(g.out.consumed, consumed.unwrap_or(0));
    assert!(g.out.capacity >= capacity);
    if want.len() <= capacity {
        assert_eq!(g.out.data.cast_const().cast::<u64>(), old);
        assert_eq!(g.out.capacity, capacity);
    }
    assert_eq!(unsafe { take::<u64>(g.out) }, want);
    assert_eq!(input, before);
}

#[test]
fn append_existing_spare_capacity_errors_and_growth() {
    let mut values = Vec::with_capacity(16);
    values.push(7);
    append(
        &[195, 128, 1, 127, 255],
        values,
        0,
        &[7, 0, 1, 127],
        Some(4),
    );
    append(&[195, 1, 2, 0], vec![7], 3, &[7, 1, 2], None);
    append(&[195, 1, 129, 1], vec![7], 2, &[7, 1], None);
    append(&[194, 1, 192], vec![7], 9, &[7, 1], None);
    append(&[194, 1, 129, 128], vec![7], 1, &[7, 1], None);
    append(&[128], vec![7], 8, &[7], None);
    append(&[192, 255], Vec::with_capacity(16), 0, &[], Some(1));
    append(&[192], vec![], 0, &[], Some(1));
    append(
        &[202, 137, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        vec![7],
        6,
        &[7],
        None,
    );
    let mut input = list(&vec![1; 4097]);
    *input.last_mut().unwrap() = 0;
    let mut want = vec![7];
    want.extend(vec![1; 4096]);
    append(&input, vec![7], 3, &want, None);
}

#[test]
fn append_retries_partial_state_and_simultaneous_live_results() {
    let mut unrelated = HeapOut::default();
    assert_eq!(unsafe { rlp_encode_u64_vec(u64::MAX, &mut unrelated) }, 0);
    let mut g = guarded(own(Vec::with_capacity(16)));
    for _ in 0..3 {
        assert_eq!(
            unsafe { rlp_decode_append_u64([194, 1, 0].as_ptr(), 3, &mut g.out) },
            3
        );
        assert_eq!(g.out.consumed, 0);
    }
    assert_eq!(g.out.length, 3); // retry appends again, deliberately not transactional
    assert_eq!(
        unsafe { rlp_decode_append_u64([194, 128, 2, 255].as_ptr(), 4, &mut g.out) },
        0
    );
    assert_eq!(g.out.consumed, 3);
    for _ in 0..2 {
        assert_eq!(
            unsafe { rlp_decode_append_u64([192].as_ptr(), 1, &mut g.out) },
            0
        );
    }
    guard_ok(&g);
    assert_eq!(unsafe { take::<u64>(g.out) }, [1, 1, 1, 0, 2]);
    assert_eq!(unsafe { take::<u8>(unrelated) }, uint(u64::MAX));
}

#[test]
fn reviewed_raw_parts_capacities() {
    // Concrete expectations from pinned Rust's allocation policy. In-place
    // descriptor collection retains the decoded outer Vec's growth capacity.
    for (length, capacity) in [(0, 0), (1, 4), (3, 4), (4, 4), (5, 8), (9, 16)] {
        let input = words(&vec![1; length]);
        let mut out = arbitrary();
        assert_eq!(
            unsafe { rlp_decode_vec_u64(input.as_ptr(), input.len(), &mut out) },
            0
        );
        assert_eq!(out.capacity, capacity);
        if length == 0 {
            assert_eq!(out.data as usize, 8);
        }
        assert_eq!(unsafe { take::<u64>(out) }, vec![1; length]);

        let values = vec![vec![]; length];
        let input = nested(&values);
        let mut out = arbitrary();
        assert_eq!(
            unsafe { rlp_decode_vec_vec_u8(input.as_ptr(), input.len(), &mut out) },
            0
        );
        assert_eq!(out.capacity, capacity);
        let descriptors = unsafe { take::<OwnedBytes>(out) };
        for d in &descriptors {
            assert_eq!((d.data as usize, d.length, d.capacity), (1, 0, 0));
            drop(unsafe { Vec::from_raw_parts(d.data, d.length, d.capacity) });
        }
    }
    for (length, capacity) in [(0, 0), (1, 8), (7, 8), (8, 8), (9, 16), (17, 32)] {
        let values = vec![vec![1; length]];
        let input = nested(&values);
        let mut out = arbitrary();
        assert_eq!(
            unsafe { rlp_decode_vec_vec_u8(input.as_ptr(), input.len(), &mut out) },
            0
        );
        let descriptors = unsafe { take::<OwnedBytes>(out) };
        assert_eq!(descriptors[0].capacity, capacity);
        let d = &descriptors[0];
        assert_eq!(
            unsafe { Vec::from_raw_parts(d.data, d.length, d.capacity) },
            values[0]
        );
    }
    for (old_capacity, length, capacity) in [
        (0, 1, 4),
        (0, 5, 8),
        (1, 2, 4),
        (1, 17, 32),
        (3, 4, 6),
        (3, 7, 12),
        (4, 5, 8),
        (8, 9, 16),
    ] {
        for fail_after in [false, true] {
            let mut old = Vec::with_capacity(old_capacity);
            old.resize(old_capacity, 7);
            let mut payload = vec![1; length - old_capacity];
            if fail_after {
                payload.push(0);
            }
            let input = list(&payload);
            let mut out = own(old);
            assert_eq!(
                unsafe { rlp_decode_append_u64(input.as_ptr(), input.len(), &mut out) },
                if fail_after { 3 } else { 0 }
            );
            assert_eq!(out.capacity, capacity);
            assert_eq!(out.length, length);
            let values = unsafe { take::<u64>(out) };
            assert_eq!(&values[..old_capacity], vec![7; old_capacity]);
            assert_eq!(&values[old_capacity..], vec![1; length - old_capacity]);
        }
    }
    // A zero-capacity raw-parts input may have any aligned non-null pointer.
    let mut out = HeapOut {
        data: 4096usize as *mut u8,
        ..HeapOut::default()
    };
    assert_eq!(
        unsafe { rlp_decode_append_u64([192].as_ptr(), 1, &mut out) },
        0
    );
    assert_eq!((out.data as usize, out.length, out.capacity), (4096, 0, 0));
    drop(unsafe { take::<u64>(out) });
}

#[test]
fn one_mib_tiny_children_resource_domain_regression() {
    // Exactly 1 MiB on the wire, with the largest nonempty-child population.
    // This runs normally even though the coarse formal resource envelope does
    // not fit this host. It is not evidence that the envelope can be weakened.
    let count = (1024 * 1024 - 4) / 2;
    let mut input = vec![0xfa, 0x0f, 0xff, 0xfc];
    for _ in 0..count {
        input.extend_from_slice(&[0xc1, 1]);
    }
    assert_eq!(input.len(), 1024 * 1024);
    let mut out = arbitrary();
    assert_eq!(
        unsafe { rlp_decode_vec_vec_u8(input.as_ptr(), input.len(), &mut out) },
        0
    );
    assert_eq!(
        (out.length, out.capacity, out.consumed),
        (count, 524288, input.len())
    );
    let descriptors = unsafe { take::<OwnedBytes>(out) };
    for d in &descriptors {
        assert_eq!((d.length, d.capacity), (1, 8));
        assert_eq!(
            unsafe { Vec::from_raw_parts(d.data, d.length, d.capacity) },
            [1]
        );
    }
}
