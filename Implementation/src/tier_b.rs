use alloy_rlp::{Bytes, Decodable, Error};
use core::mem::ManuallyDrop;
use std::{string::String, vec::Vec};

// A non-ZST carrier gives the object exporter a real data symbol for the
// allocator's address. All four operations delegate to unmodified System.
struct SystemHeap {
    _identity: u8,
}

unsafe impl std::alloc::GlobalAlloc for SystemHeap {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        std::alloc::System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
        std::alloc::System.dealloc(ptr, layout)
    }
    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        std::alloc::System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: std::alloc::Layout, size: usize) -> *mut u8 {
        std::alloc::System.realloc(ptr, layout, size)
    }
}

#[global_allocator]
static HEAP: SystemHeap = SystemHeap { _identity: 0 };

/// Owned Vec raw parts, with element counts (not byte counts) in length/capacity.
/// Bytes and String results are losslessly converted into Vec<u8> for this ABI.
/// Failure initializes every field to zero except error. Success transfers
/// ownership to the caller, including any spare capacity.
#[repr(C)]
#[derive(Debug, Default, PartialEq, Eq)]
pub struct HeapOut {
    pub data: *mut u8,
    pub length: usize,
    pub capacity: usize,
    pub consumed: usize,
    pub error: u64,
}

fn error_code(error: Error) -> u64 {
    match error {
        Error::InputTooShort => 1,
        Error::NonCanonicalSingleByte => 2,
        Error::LeadingZero => 3,
        Error::NonCanonicalSize => 4,
        Error::Custom(_) => 11, // Only String's invalid UTF-8 can reach Custom.
        Error::Overflow => 6,
        Error::UnexpectedLength => 7,
        Error::UnexpectedString => 8,
        Error::UnexpectedList => 9,
        Error::ListLengthMismatch { .. } => 10,
    }
}

unsafe fn finish<T>(value: Result<(Vec<T>, usize), Error>, out: *mut HeapOut) -> u32 {
    let result = match value {
        Ok((value, consumed)) => {
            let mut value = ManuallyDrop::new(value);
            HeapOut {
                data: value.as_mut_ptr().cast(),
                length: value.len(),
                capacity: value.capacity(),
                consumed,
                error: 0,
            }
        }
        Err(e) => HeapOut {
            error: error_code(e),
            ..HeapOut::default()
        },
    };
    let code = result.error;
    out.write(result);
    code as u32
}

// Safety for every export: readable non-null input slice, len <= isize::MAX;
// aligned writable 40-byte HeapOut, disjoint from input. No address wraps.
// Existing out contents are arbitrary bytes, NOT
// an owned value to be dropped. Release an earlier result before overwriting it.
// On success, reconstruct exactly one Vec<u8> (all but decode_vec_u64) or
// Vec<u64> from data/length/capacity in Rust with this same allocator.
// In C, free(data) once iff capacity != 0; never free an empty dangling sentinel.
// Allocation failure follows stock Rust abort behavior, not an RLP error.

#[no_mangle]
pub unsafe extern "C" fn rlp_decode_vec_u8(buf: *const u8, len: usize, out: *mut HeapOut) -> u32 {
    let mut input = core::slice::from_raw_parts(buf, len);
    let value = Vec::<u8>::decode(&mut input);
    finish(value.map(|v| (v, len - input.len())), out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_decode_bytes(buf: *const u8, len: usize, out: *mut HeapOut) -> u32 {
    let mut input = core::slice::from_raw_parts(buf, len);
    let value = Bytes::decode(&mut input);
    finish(value.map(|v| (Vec::<u8>::from(v), len - input.len())), out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_decode_string(buf: *const u8, len: usize, out: *mut HeapOut) -> u32 {
    let mut input = core::slice::from_raw_parts(buf, len);
    let value = String::decode(&mut input);
    finish(value.map(|v| (v.into_bytes(), len - input.len())), out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_decode_vec_u64(buf: *const u8, len: usize, out: *mut HeapOut) -> u32 {
    let mut input = core::slice::from_raw_parts(buf, len);
    let value = Vec::<u64>::decode(&mut input);
    finish(value.map(|v| (v, len - input.len())), out)
}

/// Encoder consumed is zero: no input RLP cursor is involved.
#[no_mangle]
pub unsafe extern "C" fn rlp_encode_u64_vec(value: u64, out: *mut HeapOut) -> u32 {
    finish(Ok((alloy_rlp::encode::<u64>(value), 0)), out)
}

#[no_mangle]
pub unsafe extern "C" fn rlp_encode_bytes_vec(
    buf: *const u8,
    len: usize,
    out: *mut HeapOut,
) -> u32 {
    let value = core::slice::from_raw_parts(buf, len);
    finish(Ok((alloy_rlp::encode::<&[u8]>(value), 0)), out)
}
