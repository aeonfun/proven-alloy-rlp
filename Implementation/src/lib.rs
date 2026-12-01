#![no_std]

#[cfg(tier_b)]
extern crate std;

// System is Rust's stock libc allocator, hence mallocng on the musl target.
// The separate Tier B view leaves the verified no-allocation views unchanged.
#[cfg(tier_b)]
pub mod tier_b;

use alloy_rlp::{Error, Header};

/// All fields are initialized on every return. On error, the first three are zero.
#[repr(C)]
#[derive(Debug, Default, PartialEq, Eq)]
pub struct HeaderOut {
    pub list: u64,
    pub payload_length: u64,
    pub consumed: u64,
    pub error: u64,
}

/// Decode one header without consuming its payload.
///
/// # Safety
/// `buf` must describe a valid Rust slice of `len` readable bytes (non-null even
/// when empty). `out` must be aligned, writable for 32 bytes, and disjoint from
/// the input. Neither region may wrap the address space.
#[no_mangle]
pub unsafe extern "C" fn rlp_header_decode(buf: *const u8, len: usize, out: *mut HeaderOut) -> u32 {
    let mut slice = core::slice::from_raw_parts(buf, len);
    let (list, payload_length, consumed, error) = match Header::decode(&mut slice) {
        Ok(header) => (
            header.list as u64,
            header.payload_length as u64,
            (len - slice.len()) as u64,
            0,
        ),
        Err(error) => {
            let code = match error {
                Error::InputTooShort => 1,
                Error::NonCanonicalSingleByte => 2,
                Error::LeadingZero => 3,
                Error::NonCanonicalSize => 4,
                Error::Custom(_) => 5,
                Error::Overflow => 6,
                Error::UnexpectedLength => 7,
                Error::UnexpectedString => 8,
                Error::UnexpectedList => 9,
                Error::ListLengthMismatch { .. } => 10,
            };
            (0, 0, 0, code)
        }
    };
    out.write(HeaderOut {
        list,
        payload_length,
        consumed,
        error,
    });
    error as u32
}

// The header-only build keeps the already verified 89-instruction view intact.
// The normal build exports this module as well, from this same wrapper crate.
#[cfg(not(header_only))]
pub mod tier_a {
    use super::*;
    use alloy_rlp::{Decodable, Encodable};

    pub const SHORT_OUTPUT: usize = usize::MAX;

    /// Stable codes, shared with the Lean models. Custom errors are classified by
    /// the calling operation (11 = UTF-8, 12 = bool); 5 is a header size error.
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

    #[repr(C)]
    #[derive(Debug, Default, PartialEq, Eq)]
    pub struct SliceOut {
        pub offset: u64,
        pub length: u64,
        pub consumed: u64,
        pub error: u64,
    }

    /// All failed decoders zero all non-error fields, hiding Rust's error-path
    /// cursor mutation. Success reports the total bytes consumed.
    #[repr(C)]
    #[derive(Debug, Default, PartialEq, Eq)]
    pub struct ScalarOut {
        pub lo: u64,
        pub hi: u64,
        pub consumed: u64,
        pub error: u64,
    }

    #[repr(C)]
    #[derive(Debug, Default, PartialEq, Eq)]
    pub struct ArrayOut {
        pub value: [u8; 32],
        pub consumed: u64,
        pub error: u64,
    }

    // Safety for all exports below: input pointers describe valid non-null Rust
    // slices/arrays, including the isize::MAX size bound; u64 inputs are aligned.
    // Result pointers are aligned and valid for their complete repr(C) object.
    // Output byte slices are valid even at capacity zero. Inputs, result objects,
    // and writable output slices are disjoint. No region wraps the address space.
    // Nonzero u64 flags mean true. u128 values use low-word, high-word arguments.
    // Encoders return SHORT_OUTPUT without any writes if capacity is insufficient;
    // otherwise they return bytes written and leave the unused output suffix intact.

    unsafe fn decode_payload(buf: *const u8, len: usize, out: *mut SliceOut, list: bool) -> u32 {
        let mut slice = core::slice::from_raw_parts(buf, len);
        let result = match Header::decode_bytes(&mut slice, list) {
            Ok(value) => SliceOut {
                offset: (len - slice.len() - value.len()) as u64,
                length: value.len() as u64,
                consumed: (len - slice.len()) as u64,
                error: 0,
            },
            Err(e) => SliceOut {
                error: error_code(e, 5),
                ..SliceOut::default()
            },
        };
        let code = result.error;
        out.write(result);
        code as u32
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_header_decode_bytes_string(
        buf: *const u8,
        len: usize,
        out: *mut SliceOut,
    ) -> u32 {
        decode_payload(buf, len, out, false)
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_header_decode_bytes_list(
        buf: *const u8,
        len: usize,
        out: *mut SliceOut,
    ) -> u32 {
        decode_payload(buf, len, out, true)
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_header_decode_str(
        buf: *const u8,
        len: usize,
        out: *mut SliceOut,
    ) -> u32 {
        let mut slice = core::slice::from_raw_parts(buf, len);
        let result = match Header::decode_str(&mut slice) {
            Ok(value) => SliceOut {
                offset: (len - slice.len() - value.len()) as u64,
                length: value.len() as u64,
                consumed: (len - slice.len()) as u64,
                error: 0,
            },
            Err(e) => SliceOut {
                error: error_code(e, 11),
                ..SliceOut::default()
            },
        };
        let code = result.error;
        out.write(result);
        code as u32
    }

    unsafe fn decode_scalar<T: Decodable + Into<u128>>(
        buf: *const u8,
        len: usize,
        out: *mut ScalarOut,
        exact: bool,
        custom: u64,
    ) -> u32 {
        let mut slice = core::slice::from_raw_parts(buf, len);
        let decoded = if exact {
            alloy_rlp::decode_exact::<T>(slice)
        } else {
            T::decode(&mut slice)
        };
        let result = match decoded {
            Ok(value) => {
                let value = value.into();
                ScalarOut {
                    lo: value as u64,
                    hi: (value >> 64) as u64,
                    consumed: if exact {
                        len as u64
                    } else {
                        (len - slice.len()) as u64
                    },
                    error: 0,
                }
            }
            Err(e) => ScalarOut {
                error: error_code(e, custom),
                ..ScalarOut::default()
            },
        };
        let code = result.error;
        out.write(result);
        code as u32
    }

    macro_rules! scalar_decoder {
        ($name:ident, $t:ty, $exact:expr, $custom:expr) => {
            #[no_mangle]
            pub unsafe extern "C" fn $name(buf: *const u8, len: usize, out: *mut ScalarOut) -> u32 {
                decode_scalar::<$t>(buf, len, out, $exact, $custom)
            }
        };
    }
    scalar_decoder!(rlp_decode_bool, bool, false, 12);
    scalar_decoder!(rlp_decode_u8, u8, false, 5);
    scalar_decoder!(rlp_decode_u16, u16, false, 5);
    scalar_decoder!(rlp_decode_u32, u32, false, 5);
    scalar_decoder!(rlp_decode_u64, u64, false, 5);
    scalar_decoder!(rlp_decode_u128, u128, false, 5);
    scalar_decoder!(rlp_decode_exact_u64, u64, true, 5);

    unsafe fn decode_array<const N: usize>(
        buf: *const u8,
        len: usize,
        out: *mut ArrayOut,
        exact: bool,
    ) -> u32 {
        let mut slice = core::slice::from_raw_parts(buf, len);
        let decoded = if exact {
            alloy_rlp::decode_exact::<[u8; N]>(slice)
        } else {
            <[u8; N]>::decode(&mut slice)
        };
        let result = match decoded {
            Ok(value) => {
                let mut result = ArrayOut::default();
                result.value[..N].copy_from_slice(&value);
                result.consumed = if exact {
                    len as u64
                } else {
                    (len - slice.len()) as u64
                };
                result
            }
            Err(e) => ArrayOut {
                error: error_code(e, 5),
                ..ArrayOut::default()
            },
        };
        let code = result.error;
        out.write(result);
        code as u32
    }

    macro_rules! array_decoder {
        ($name:ident, $n:expr, $exact:expr) => {
            #[no_mangle]
            pub unsafe extern "C" fn $name(buf: *const u8, len: usize, out: *mut ArrayOut) -> u32 {
                decode_array::<$n>(buf, len, out, $exact)
            }
        };
    }
    array_decoder!(rlp_decode_array20, 20, false);
    array_decoder!(rlp_decode_array32, 32, false);
    array_decoder!(rlp_decode_exact_array32, 32, true);

    unsafe fn encode_value<T: Encodable + ?Sized>(value: &T, out: *mut u8, cap: usize) -> usize {
        let needed = value.length();
        if cap < needed {
            return SHORT_OUTPUT;
        }
        let mut slice = core::slice::from_raw_parts_mut(out, cap);
        value.encode(&mut slice);
        cap - slice.len()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_header_encode(
        list: u64,
        payload_length: usize,
        out: *mut u8,
        cap: usize,
    ) -> usize {
        let header = Header {
            list: list != 0,
            payload_length,
        };
        let needed = header.length();
        if cap < needed {
            return SHORT_OUTPUT;
        }
        let mut slice = core::slice::from_raw_parts_mut(out, cap);
        header.encode(&mut slice);
        cap - slice.len()
    }

    #[no_mangle]
    pub extern "C" fn rlp_header_length(list: u64, payload_length: usize) -> usize {
        Header {
            list: list != 0,
            payload_length,
        }
        .length()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_encode_bool(value: u64, out: *mut u8, cap: usize) -> usize {
        encode_value(&(value != 0), out, cap)
    }

    #[no_mangle]
    pub extern "C" fn rlp_length_bool(value: u64) -> usize {
        (value != 0).length()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_encode_u64(value: u64, out: *mut u8, cap: usize) -> usize {
        encode_value(&value, out, cap)
    }

    #[no_mangle]
    pub extern "C" fn rlp_length_u64(value: u64) -> usize {
        value.length()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_encode_u128(lo: u64, hi: u64, out: *mut u8, cap: usize) -> usize {
        encode_value(&((hi as u128) << 64 | lo as u128), out, cap)
    }

    #[no_mangle]
    pub extern "C" fn rlp_length_u128(lo: u64, hi: u64) -> usize {
        ((hi as u128) << 64 | lo as u128).length()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_encode_bytes(
        buf: *const u8,
        len: usize,
        out: *mut u8,
        cap: usize,
    ) -> usize {
        let value = core::slice::from_raw_parts(buf, len);
        encode_value(&value, out, cap)
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_length_bytes(buf: *const u8, len: usize) -> usize {
        let value = core::slice::from_raw_parts(buf, len);
        value.length()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_encode_array32(
        buf: *const [u8; 32],
        out: *mut u8,
        cap: usize,
    ) -> usize {
        encode_value(&*buf, out, cap)
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_length_array32(buf: *const [u8; 32]) -> usize {
        (*buf).length()
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_list_length_u64(buf: *const u64, len: usize) -> usize {
        alloy_rlp::list_length::<u64, u64>(core::slice::from_raw_parts(buf, len))
    }

    #[no_mangle]
    pub unsafe extern "C" fn rlp_encode_list_u64(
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
        alloy_rlp::encode_list::<u64, u64>(values, &mut slice);
        cap - slice.len()
    }
}

// Independent non-heap view. Existing export bodies and source locations stay intact.
#[cfg(tier_c)]
pub mod tier_c;

// Separate allocating Tier C view; the earlier views do not compile this module.
#[cfg(tier_c_heap)]
pub mod tier_c_heap;
