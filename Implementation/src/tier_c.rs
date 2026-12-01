//! Non-allocating Tier C adapters. Erroring encoders leave the entire output
//! unchanged and return usize::MAX, including invalid raw NonZero/UTF-8 input.
//! Pointer, alignment, disjointness and slice-size requirements are the same as
//! Tier A. Cursor storage and result storage must additionally be disjoint.

use crate::tier_a::{ScalarOut, SHORT_OUTPUT};
use alloy_rlp::{Decodable, Encodable, Error, Rlp};
use core::num::NonZeroU64;

fn error_code(error: Error, custom: u64) -> u64 {
    match error {
        Error::InputTooShort => 1,
        Error::NonCanonicalSingleByte => 2,
        Error::LeadingZero => 3,
        Error::NonCanonicalSize => 4,
        Error::Custom(_) => custom,
        Error::Overflow => 6,
        Error::UnexpectedLength => 7,
        Error::UnexpectedString => 8,
        Error::UnexpectedList => 9,
        Error::ListLengthMismatch { .. } => 10,
    }
}

/// Opaque borrowed cursor, initialized only by successful rlp_new. On this pinned
/// compiler its 16 bytes are the payload pointer followed by its length. No
/// transmute or assumption about layout is used to execute the Rust wrapper.
#[repr(transparent)]
#[derive(Debug)]
pub struct RlpCursor<'a>(Rlp<'a>);

#[repr(C)]
#[derive(Debug, Default, PartialEq, Eq)]
pub struct NextOut {
    pub value: u64,
    pub present: u64,
    pub consumed: u64,
    pub error: u64,
}

/// # Safety
/// The input must remain readable and unchanged for the lifetime of the cursor.
/// out is 16 writable bytes aligned to 8; it need not be initialized on entry.
/// Failure preserves all its bytes, and does not initialize a usable cursor.
#[no_mangle]
pub unsafe extern "C" fn rlp_new<'a>(buf: *const u8, len: usize, out: *mut RlpCursor<'a>) -> u32 {
    match Rlp::new(core::slice::from_raw_parts(buf, len)) {
        Ok(decoder) => {
            out.write(RlpCursor(decoder));
            0
        }
        Err(e) => error_code(e, 5) as u32,
    }
}

/// # Safety
/// cursor must contain a cursor produced by successful rlp_new (or by this
/// function), whose borrowed input is still live. out is a writable NextOut.
/// Errors leave the cursor unchanged, intentionally hiding upstream's partial
/// error-path advancement. None and Some(0) are distinguished by present.
#[no_mangle]
pub unsafe extern "C" fn rlp_get_next_u64(cursor: *mut RlpCursor<'_>, out: *mut NextOut) -> u32 {
    // Rlp owns only an immutable slice, has no Drop, and is never freed here.
    // Reading a temporary copy lets us commit only successful cursor updates.
    let mut next = cursor.read();
    let result = match next.0.get_next::<u64>() {
        Ok(value) => {
            cursor.write(next);
            match value {
                Some(value) => NextOut {
                    value,
                    present: 1,
                    consumed: value.length() as u64,
                    error: 0,
                },
                None => NextOut::default(),
            }
        }
        Err(e) => NextOut {
            error: error_code(e, 5),
            ..NextOut::default()
        },
    };
    let code = result.error;
    out.write(result);
    code as u32
}

#[no_mangle]
pub unsafe extern "C" fn rlp_decode_nonzero_u64(
    buf: *const u8,
    len: usize,
    out: *mut ScalarOut,
) -> u32 {
    let mut slice = core::slice::from_raw_parts(buf, len);
    let result = match NonZeroU64::decode(&mut slice) {
        Ok(value) => ScalarOut {
            lo: value.get(),
            hi: 0,
            consumed: (len - slice.len()) as u64,
            error: 0,
        },
        Err(e) => ScalarOut {
            error: error_code(e, 13),
            ..ScalarOut::default()
        },
    };
    let code = result.error;
    out.write(result);
    code as u32
}

#[no_mangle]
pub unsafe extern "C" fn rlp_encode_nonzero_u64(value: u64, out: *mut u8, cap: usize) -> usize {
    let Some(value) = NonZeroU64::new(value) else {
        return SHORT_OUTPUT;
    };
    if cap < value.length() {
        return SHORT_OUTPUT;
    }
    let mut slice = core::slice::from_raw_parts_mut(out, cap);
    value.encode(&mut slice);
    cap - slice.len()
}

#[no_mangle]
pub extern "C" fn rlp_length_nonzero_u64(value: u64) -> usize {
    NonZeroU64::new(value).map_or(SHORT_OUTPUT, |value| value.length())
}

#[no_mangle]
pub unsafe extern "C" fn rlp_encode_str(
    buf: *const u8,
    len: usize,
    out: *mut u8,
    cap: usize,
) -> usize {
    let Ok(value) = core::str::from_utf8(core::slice::from_raw_parts(buf, len)) else {
        return SHORT_OUTPUT;
    };
    if cap < value.length() {
        return SHORT_OUTPUT;
    }
    let mut slice = core::slice::from_raw_parts_mut(out, cap);
    value.encode(&mut slice);
    cap - slice.len()
}

#[no_mangle]
pub unsafe extern "C" fn rlp_length_str(buf: *const u8, len: usize) -> usize {
    core::str::from_utf8(core::slice::from_raw_parts(buf, len))
        .map_or(SHORT_OUTPUT, |value| value.length())
}

#[cfg(feature = "fixed-size")]
#[no_mangle]
pub unsafe extern "C" fn rlp_encode_fixed_size_u64(value: u64, out: *mut u8, cap: usize) -> usize {
    // ArrayVec stores all nine possible bytes inline, never on the heap.
    let encoded = alloy_rlp::encode_fixed_size::<u64, 9>(&value);
    if cap < encoded.len() {
        return SHORT_OUTPUT;
    }
    core::ptr::copy_nonoverlapping(encoded.as_ptr(), out, encoded.len());
    encoded.len()
}

#[no_mangle]
pub unsafe extern "C" fn rlp_encode_iter_u64(
    buf: *const u64,
    len: usize,
    out: *mut u8,
    cap: usize,
) -> usize {
    let values = core::slice::from_raw_parts(buf, len);
    let needed = alloy_rlp::list_length::<u64, u64>(values);
    if cap < needed {
        return SHORT_OUTPUT;
    }
    let mut slice = core::slice::from_raw_parts_mut(out, cap);
    alloy_rlp::encode_iter::<_, _, u64>(values.iter(), &mut slice);
    cap - slice.len()
}
