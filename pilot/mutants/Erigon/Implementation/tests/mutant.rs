use alloy_rlp_verified::tier_a::{rlp_decode_exact_u64, ScalarOut};

#[test]
fn trailing_bytes_mutation_is_observable_and_isolated() {
    let input = [0x01, 0x00];
    assert_eq!(alloy_rlp::decode_exact::<u64>(input), Ok(1));
    let mut out = ScalarOut::default();
    assert_eq!(
        unsafe { rlp_decode_exact_u64(input.as_ptr(), input.len(), &mut out) },
        0
    );
    assert_eq!(
        out,
        ScalarOut {
            lo: 1,
            hi: 0,
            consumed: 2,
            error: 0
        }
    );
    assert_eq!(alloy_rlp::decode_exact::<u64>([0x01]), Ok(1));
    assert_eq!(
        alloy_rlp::Header::decode(&mut &[0x81, 0x01][..]),
        Err(alloy_rlp::Error::NonCanonicalSingleByte)
    );
    assert_eq!(
        alloy_rlp::decode_exact::<u64>([0x00]),
        Err(alloy_rlp::Error::LeadingZero)
    );
}
