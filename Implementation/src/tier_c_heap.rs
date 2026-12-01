//! Allocating Tier C ABI. Built with both tier_b and tier_c_heap, reusing the
//! stock System/musl allocator, not a second allocator or a runtime hook.
use crate::tier_b::HeapOut;
use alloy_rlp::{Decodable, Encodable, Error, Header, PayloadView};
use core::mem::ManuallyDrop;
use std::vec::Vec;

/// Borrowed raw item span, relative to the original input. Includes its header.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ItemSpan {
    pub offset: usize,
    pub length: usize,
}

/// Stable nested ownership descriptor, not the private Rust Vec layout.
#[repr(C)]
#[derive(Debug)]
pub struct OwnedBytes {
    pub data: *mut u8,
    pub length: usize,
    pub capacity: usize,
}

/// Borrowed input descriptor for nested encoding/length.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct ByteSlice {
    pub data: *const u8,
    pub length: usize,
}

/// kind=0: borrowed string at offset/length, null data and zero capacity.
/// kind=1: owned Vec<ItemSpan> at data, length/capacity count spans, offset=0.
/// Error clears every other word. Borrowed spans remain tied to the input.
#[repr(C)]
#[derive(Debug, Default)]
pub struct RawOut {
    pub kind: usize,
    pub offset: usize,
    pub length: usize,
    pub data: *mut ItemSpan,
    pub capacity: usize,
    pub consumed: usize,
    pub error: u64,
}

fn code(error: Error) -> u64 {
    match error {
        Error::InputTooShort => 1,
        Error::NonCanonicalSingleByte => 2,
        Error::LeadingZero => 3,
        Error::NonCanonicalSize => 4,
        Error::Custom(_) => 5, // Input-too-big, unreachable on AArch64.
        Error::Overflow => 6,
        Error::UnexpectedLength => 7,
        Error::UnexpectedString => 8,
        Error::UnexpectedList => 9,
        Error::ListLengthMismatch { .. } => 10,
    }
}

fn parts<T>(value: Vec<T>, consumed: usize, error: u64) -> HeapOut {
    let mut value = ManuallyDrop::new(value);
    HeapOut {
        data: value.as_mut_ptr().cast(),
        length: value.len(),
        capacity: value.capacity(),
        consumed,
        error,
    }
}

unsafe fn finish<T>(value: Result<(Vec<T>, usize), Error>, out: *mut HeapOut) -> u32 {
    let result = match value {
        Ok((v, n)) => parts(v, n, 0),
        Err(e) => HeapOut {
            error: code(e),
            ..HeapOut::default()
        },
    };
    let error = result.error;
    out.write(result);
    error as u32
}

// Safety: all input slices are non-null, valid, aligned for their element,
// <= isize::MAX bytes, and read-only for the call. Nested input descriptors
// each describe such a u8 slice. Output records are aligned, fully writable,
// disjoint from every input and contain arbitrary bytes, not live ownership.
// No region wraps. Allocation failure is stock Rust abort, not an RLP error.
// Successful HeapOut results transfer a Vec<u8>, or Vec<OwnedBytes> for the
// nested decoder. Reconstruct/drop every inner Vec<u8> before dropping that
// descriptor Vec. RawOut list data transfers Vec<ItemSpan>; strings borrow.

#[no_mangle]
pub unsafe extern "C" fn rlp_header_decode_raw(
    buf: *const u8,
    len: usize,
    out: *mut RawOut,
) -> u32 {
    let mut input = core::slice::from_raw_parts(buf, len);
    let result = match Header::decode_raw(&mut input) {
        Ok(PayloadView::String(payload)) => RawOut {
            offset: payload.as_ptr() as usize - buf as usize,
            length: payload.len(),
            consumed: len - input.len(),
            ..RawOut::default()
        },
        Ok(PayloadView::List(items)) => {
            let spans: Vec<_> = items
                .iter()
                .map(|item| ItemSpan {
                    offset: item.as_ptr() as usize - buf as usize,
                    length: item.len(),
                })
                .collect();
            let mut spans = ManuallyDrop::new(spans);
            RawOut {
                kind: 1,
                length: spans.len(),
                data: spans.as_mut_ptr(),
                capacity: spans.capacity(),
                consumed: len - input.len(),
                ..RawOut::default()
            }
        }
        Err(e) => RawOut {
            error: code(e),
            ..RawOut::default()
        },
    };
    let error = result.error;
    out.write(result);
    error as u32
}

#[no_mangle]
pub unsafe extern "C" fn rlp_decode_vec_vec_u8(
    buf: *const u8,
    len: usize,
    out: *mut HeapOut,
) -> u32 {
    let mut input = core::slice::from_raw_parts(buf, len);
    let decoded = Vec::<Vec<u8>>::decode(&mut input).map(|values| {
        let values = values
            .into_iter()
            .map(|value| {
                let mut value = ManuallyDrop::new(value);
                OwnedBytes {
                    data: value.as_mut_ptr(),
                    length: value.len(),
                    capacity: value.capacity(),
                }
            })
            .collect::<Vec<_>>();
        (values, len - input.len())
    });
    finish(decoded, out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_encode_vec_u64(buf: *const u64, len: usize, out: *mut HeapOut) -> u32 {
    let values = core::slice::from_raw_parts(buf, len).to_vec();
    let mut encoded = Vec::with_capacity(values.length());
    values.encode(&mut encoded);
    finish(Ok((encoded, 0)), out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_length_vec_u64(buf: *const u64, len: usize) -> usize {
    let values = core::slice::from_raw_parts(buf, len).to_vec();
    values.length()
}

unsafe fn nested_input(buf: *const ByteSlice, len: usize) -> Vec<Vec<u8>> {
    core::slice::from_raw_parts(buf, len)
        .iter()
        .map(|s| core::slice::from_raw_parts(s.data, s.length).to_vec())
        .collect()
}

#[no_mangle]
pub unsafe extern "C" fn rlp_encode_vec_vec_u8(
    buf: *const ByteSlice,
    len: usize,
    out: *mut HeapOut,
) -> u32 {
    let values = nested_input(buf, len);
    let mut encoded = Vec::with_capacity(values.length());
    values.encode(&mut encoded);
    finish(Ok((encoded, 0)), out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_length_vec_vec_u8(buf: *const ByteSlice, len: usize) -> usize {
    nested_input(buf, len).length()
}

/// Unlike fresh decoders, this record owns an existing Vec<u64> on entry AND
/// exit, including on error. Raw parts must be from this same allocator;
/// data/length/capacity must be valid, error/consumed entry words are ignored.
/// The record and full allocation are disjoint from input. Partial successful
/// appends survive errors, matching decode_append. Failure consumed is zero.
/// Repeated calls consume/reissue ownership; never free the stale entry pointer.
#[no_mangle]
pub unsafe extern "C" fn rlp_decode_append_u64(
    buf: *const u8,
    len: usize,
    state: *mut HeapOut,
) -> u32 {
    let old = state.read();
    let mut values = Vec::from_raw_parts(old.data.cast::<u64>(), old.length, old.capacity);
    let mut input = core::slice::from_raw_parts(buf, len);
    let (consumed, error) = match alloy_rlp::decode_append::<u64>(&mut input, &mut values) {
        Ok(()) => (len - input.len(), 0),
        Err(e) => (0, code(e)),
    };
    state.write(parts(values, consumed, error));
    error as u32
}
