use alloy_rlp_verified::{rlp_header_decode, HeaderOut};

#[test]
fn explicit_low_byte_mutation_is_observable_and_isolated() {
    let input = [0x81, 0x01];
    let mut out = HeaderOut::default();
    assert_eq!(
        unsafe { rlp_header_decode(input.as_ptr(), input.len(), &mut out) },
        0
    );
    assert_eq!(
        out,
        HeaderOut {
            list: 0,
            payload_length: 1,
            consumed: 1,
            error: 0
        }
    );
    for b in 0..0x80 {
        let bytes = [0x81, b];
        let mut slice = bytes.as_slice();
        assert_eq!(
            alloy_rlp::Header::decode(&mut slice),
            Ok(alloy_rlp::Header {
                list: false,
                payload_length: 1
            })
        );
        assert_eq!(slice, &[b]);
    }
    assert_eq!(
        alloy_rlp::Header::decode(&mut &[0x81][..]),
        Err(alloy_rlp::Error::InputTooShort)
    );
    assert_eq!(
        alloy_rlp::decode_exact::<u64>([0x01, 0x00]),
        Err(alloy_rlp::Error::UnexpectedLength)
    );
}
