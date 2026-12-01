module

import CaseStudies.AlloyRlp.Spec

namespace CaseStudies.AlloyRlp

example : decodeHeader [] = .error .inputTooShort := by decide
example : decodeHeader [0] = .ok (⟨false, 1⟩, 0) := by decide
example : decodeHeader [127, 42] = .ok (⟨false, 1⟩, 0) := by decide
example : decodeHeader [128] = .ok (⟨false, 0⟩, 1) := by decide
example : decodeHeader [129, 128] = .ok (⟨false, 1⟩, 1) := by decide
example : decodeHeader [131, 99, 97, 116] = .ok (⟨false, 3⟩, 1) := by decide
example : decodeHeader [192] = .ok (⟨true, 0⟩, 1) := by decide
example : decodeHeader [194, 128, 192] = .ok (⟨true, 2⟩, 1) := by decide
example : decodeHeader (183 :: List.replicate 55 42) = .ok (⟨false, 55⟩, 1) := by decide
example : decodeHeader (184 :: 56 :: List.replicate 56 42) =
    .ok (⟨false, 56⟩, 2) := by decide
example : decodeHeader (248 :: 56 :: List.replicate 56 128) =
    .ok (⟨true, 56⟩, 2) := by decide
example : decodeHeader (185 :: 1 :: 0 :: List.replicate 256 42) =
    .ok (⟨false, 256⟩, 3) := by decide
example : decodeHeader (249 :: 1 :: 0 :: List.replicate 256 128) =
    .ok (⟨true, 256⟩, 3) := by decide
example : decodeHeader [129, 0] = .error .nonCanonicalSingleByte := by decide
example : decodeHeader [129, 127] = .error .nonCanonicalSingleByte := by decide
example : decodeHeader [129] = .error .inputTooShort := by decide
example : decodeHeader [130, 128] = .error .inputTooShort := by decide
example : decodeHeader [193] = .error .inputTooShort := by decide
example : decodeHeader [185, 1] = .error .inputTooShort := by decide
example : decodeHeader [184, 0] = .error .leadingZero := by decide
example : decodeHeader [249, 0, 56] = .error .leadingZero := by decide
example : decodeHeader [184, 1] = .error .nonCanonicalSize := by decide
example : decodeHeader [248, 55] = .error .nonCanonicalSize := by decide
example : decodeHeader [184, 56] = .error .inputTooShort := by decide
example : decodeHeader [191, 255, 255, 255, 255, 255, 255, 255, 255] =
    .error .inputTooShort := by decide
example : outputFields [] = (0, 0, 0, 1) := by decide


-- Header::decode_bytes string/list and all reachable header error categories.
example : decodeBytesString [0, 0xff] = .ok ([0], 1) := by decide
example : decodeBytesString [0x80, 1] = .ok ([], 1) := by decide
example : decodeBytesString [0x83, 100, 111, 103, 0xff] = .ok ([100, 111, 103], 4) := by decide
example : decodeBytesList [0xc0, 1] = .ok ([], 1) := by decide
-- An opaque list payload need not contain valid nested RLP.
example : decodeBytesList [0xc1, 0xff, 1] = .ok ([0xff], 2) := by decide
example : decodeBytesString [0xc0] = .error .unexpectedList := by decide
example : decodeBytesList [0x80] = .error .unexpectedString := by decide
example : decodeBytesList [0] = .error .unexpectedString := by decide

-- UTF-8 is checked only inside the selected payload, not in a trailing suffix.
example : decodeStr [0x80] = .ok ([], 1) := by decide
example : decodeStr [0, 0xff] = .ok ([0], 1) := by decide
example : decodeStr [0x83, 100, 111, 103] = .ok ([100, 111, 103], 4) := by decide
example : decodeStr [0x82, 0xc2, 0x80, 0xff] = .ok ([0xc2, 0x80], 3) := by decide
example : decodeStr [0x83, 0xe2, 0x82, 0xac] = .ok ([0xe2, 0x82, 0xac], 4) := by decide
example : decodeStr [0x84, 0xf0, 0x9f, 0x92, 0xa9] =
    .ok ([0xf0, 0x9f, 0x92, 0xa9], 5) := by decide
example : decodeStr [0xc0] = .error .unexpectedList := by decide
example : decodeStr [0x81, 0x80] = .error .invalidUtf8 := by decide
example : decodeStr [0x82, 0xc0, 0x80] = .error .invalidUtf8 := by decide
example : decodeStr [0x83, 0xed, 0xa0, 0x80] = .error .invalidUtf8 := by decide
example : decodeStr [0x84, 0xf4, 0x90, 0x80, 0x80] = .error .invalidUtf8 := by decide
example : decodeStr [0x82, 0xe2, 0x82] = .error .invalidUtf8 := by decide
example : decodeStr [0x83, 0xe2, 0x82] = .error (.header .inputTooShort) := by decide

-- RFC 3629 scalar boundaries, including valid noncharacters and BOM.
example : ([
    [], [0], [0x7f], [0xc2, 0x80], [0xdf, 0xbf],
    [0xe0, 0xa0, 0x80], [0xed, 0x9f, 0xbf], [0xee, 0x80, 0x80],
    [0xef, 0xbf, 0xbf], [0xef, 0xbb, 0xbf],
    [0xf0, 0x90, 0x80, 0x80], [0xf4, 0x8f, 0xbf, 0xbf],
    [0x61, 0xc2, 0xa2, 0xe2, 0x82, 0xac, 0xf0, 0x90, 0x8d, 0x88]
  ] : List (List UInt8)).all utf8Valid = true := by decide
example : ([
    [0x80], [0xbf], [0xc0, 0x80], [0xc1, 0xbf], [0xc2], [0xc2, 0x7f],
    [0xc2, 0xc0], [0xe0, 0x9f, 0xbf], [0xe1, 0x80], [0xe1, 0x7f, 0x80],
    [0xe1, 0x80, 0x7f], [0xed, 0xa0, 0x80], [0xf0, 0x8f, 0xbf, 0xbf],
    [0xf1, 0x80, 0x80], [0xf1, 0x80, 0x80, 0x7f],
    [0xf4, 0x90, 0x80, 0x80], [0xf5, 0x80, 0x80, 0x80], [0xff]
  ] : List (List UInt8)).all (fun bs => !utf8Valid bs) = true := by decide
example : Utf8Valid [0xf4, 0x8f, 0xbf, 0xbf] := by decide

-- Bool accepts exactly canonical zero/one, not arbitrary nonzero integers.
example : decodeBool [0x80, 0xff] = .ok (false, 1) := by decide
example : decodeBool [1, 0xff] = .ok (true, 1) := by decide
example : decodeBool [2] = .error .invalidBool := by decide
example : decodeBool [0x81, 0xff] = .error .invalidBool := by decide
example : decodeBool [0x82, 1, 0] = .error .overflow := by decide
example : decodeBool [0] = .error (.header .leadingZero) := by decide

-- All unsigned decoders: zero, literal, explicit byte, suffix, width and errors.
example : decodeU8 [0x81, 0xff, 9] = .ok (255, 2) := by decide
example : decodeU16 [0x82, 0xff, 0xff, 9] = .ok (65535, 3) := by decide
example : decodeU32 (0x84 :: List.replicate 4 0xff ++ [9]) =
    .ok (2^32 - 1, 5) := by decide
example : decodeU64 (0x88 :: List.replicate 8 0xff ++ [9]) =
    .ok (2^64 - 1, 9) := by decide
example : decodeU128 (0x90 :: List.replicate 16 0xff ++ [9]) =
    .ok (2^128 - 1, 17) := by decide
example : decodeU128 [0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] =
    .ok (2^64, 10) := by decide

-- Array lengths describe bytes, not integers: zero prefixes within data are fine.
example : decodeArray20 (0x94 :: List.replicate 20 0 ++ [9]) =
    .ok (List.replicate 20 0, 21) := by decide
example : decodeArray32 (0xa0 :: List.replicate 32 0xff ++ [9]) =
    .ok (List.replicate 32 0xff, 33) := by decide
example : decodeExactArray32 (0xa0 :: List.replicate 32 0) =
    .ok (List.replicate 32 0, 33) := by decide
example : decodeExactArray32 (0xa0 :: List.replicate 32 0 ++ [0x80]) =
    .error .unexpectedLength := by decide
example : decodeExactArray32 (0xa0 :: List.replicate 32 0 ++ [0xff]) =
    .error .unexpectedLength := by decide

-- Erigon class: normal decode consumes one item; exact decode rejects ANY suffix.
example : decodeU64 [1, 2] = .ok (1, 1) := by decide
example : decodeExactU64 [1, 2] = .error .unexpectedLength := by decide
example : decodeExactU64 [0x80, 0] = .error .unexpectedLength := by decide
example : decodeExactU64 [0x81, 0x80, 0xff] = .error .unexpectedLength := by decide
example : decodeExactU64 [0x82, 4, 0] = .ok (1024, 3) := by decide
example : decodeExactU64 (0x88 :: List.replicate 8 0xff) =
    .ok (2^64 - 1, 9) := by decide

-- ABI records: source offsets, total consumption, little-endian values and clearing.
example : sliceFields (decodeBytesString [0, 9]) = (0, 1, 1, 0) := by decide
example : sliceFields (decodeBytesList [0xc0]) = (1, 0, 1, 0) := by decide
example : sliceFields (decodeStr [0x81, 0xff]) = (0, 0, 0, 11) := by decide
example : boolFields [2] = (0, 0, 0, 12) := by decide
example : scalarFields (decodeU128 [0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0]) =
    (0, 1, 10, 0) := by decide
example : arrayFields (decodeArray20 (0x94 :: List.replicate 20 7)) =
    (List.replicate 20 7 ++ List.replicate 12 0, 21, 0) := by decide
example : arrayFields (decodeArray32 []) = (List.replicate 32 0, 0, 1) := by decide

-- Header-only encoding always writes the header, including 0x81.
example : encodeHeader ⟨false, 0⟩ = [0x80] := by decide
example : encodeHeader ⟨true, 0⟩ = [0xc0] := by decide
example : encodeHeader ⟨false, 1⟩ = [0x81] := by decide
example : encodeHeader ⟨false, 55⟩ = [0xb7] := by decide
example : encodeHeader ⟨true, 55⟩ = [0xf7] := by decide
example : encodeHeader ⟨false, 56⟩ = [0xb8, 56] := by decide
example : encodeHeader ⟨true, 56⟩ = [0xf8, 56] := by decide
example : encodeHeader ⟨false, 255⟩ = [0xb8, 255] := by decide
example : encodeHeader ⟨true, 256⟩ = [0xf9, 1, 0] := by decide
example : encodeHeader ⟨false, 65536⟩ = [0xba, 1, 0, 0] := by decide
example : encodeHeader ⟨true, 2^64 - 1⟩ = 0xff :: List.replicate 8 0xff := by decide
example : headerLength ⟨false, 55⟩ = 1 := by decide
example : headerLength ⟨true, 56⟩ = 2 := by decide
example : headerLength ⟨false, 256⟩ = 3 := by decide
example : headerLength ⟨false, 2^64 - 1⟩ = 9 := by decide

-- Integer, string and list encoders follow Appendix B, with independent literals.
example : encodeBool false = [0x80] := by decide
example : encodeBool true = [1] := by decide
example : boolLength false = 1 ∧ boolLength true = 1 := by decide
example : encodeU64 0 = [0x80] := by decide
example : encodeU64 127 = [127] := by decide
example : encodeU64 128 = [0x81, 128] := by decide
example : encodeU64 255 = [0x81, 255] := by decide
example : encodeU64 1024 = [0x82, 4, 0] := by decide
example : encodeU64 (2^64 - 1) = 0x88 :: List.replicate 8 0xff := by decide
example : u64Length 0 = 1 ∧ u64Length 128 = 2 ∧ u64Length (2^64 - 1) = 9 := by decide
example : encodeU128 (2^64) = [0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
example : encodeU128 (2^128 - 1) = 0x90 :: List.replicate 16 0xff := by decide
example : u128Length 0 = 1 ∧ u128Length (2^64) = 10 ∧
    u128Length (2^128 - 1) = 17 := by decide
example : encodeBytes [] = [0x80] := by decide
example : encodeBytes [0] = [0] := by decide
example : encodeBytes [127] = [127] := by decide
example : encodeBytes [128] = [0x81, 128] := by decide
example : encodeBytes [100, 111, 103] = [0x83, 100, 111, 103] := by decide
example : encodeBytes [0, 0xff] = [0x82, 0, 0xff] := by decide
example : encodeBytes (List.replicate 55 42) = 0xb7 :: List.replicate 55 42 := by decide
example : encodeBytes (List.replicate 56 42) = 0xb8 :: 56 :: List.replicate 56 42 := by decide
example : encodeBytes (List.replicate 256 42) =
    [0xb9, 1, 0] ++ List.replicate 256 42 := by decide
example : bytesLength [] = 1 ∧ bytesLength [0] = 1 ∧ bytesLength [128] = 2 ∧
    bytesLength (List.replicate 55 42) = 56 ∧
    bytesLength (List.replicate 56 42) = 58 := by decide
example : encodeArray32 (List.replicate 32 0) = 0xa0 :: List.replicate 32 0 := by decide
example : array32Length (List.replicate 32 0) = 33 := by decide
example : encodeListU64 [] = [0xc0] := by decide
example : encodeListU64 [0, 1, 128, 1024] = [0xc7, 0x80, 1, 0x81, 128, 0x82, 4, 0] := by decide
example : encodeListU64 [0xBBCCB5, 0xFFC0B5] =
    [0xc8, 0x83, 0xBB, 0xCC, 0xB5, 0x83, 0xFF, 0xC0, 0xB5] := by decide
example : listLengthU64 [] = 1 ∧ listLengthU64 [0, 1, 128, 1024] = 8 := by decide
example : encodeListU64 (List.replicate 55 0) = 0xf7 :: List.replicate 55 0x80 := by decide
example : encodeListU64 (List.replicate 56 0) = 0xf8 :: 56 :: List.replicate 56 0x80 := by decide
example : listLengthU64 (List.replicate 56 0) = 58 := by decide

-- Concrete round trips are examples, NOT proofs of U64RoundTrip/BytesRoundTrip.
example : ([0, 1, 127, 128, 255, 256, 1024, 2^64 - 1] : List Nat).all
    (fun n => decide (decodeExactU64 (encodeU64 n) = .ok (n, (encodeU64 n).length))) =
    true := by decide
example : ([[], [0], [127], [128], [0xff], [0, 0xff], List.replicate 56 0] :
    List (List UInt8)).all
    (fun bs => decide (decodeExact (decodeBytes false) (encodeBytes bs) =
      .ok (bs, (encodeBytes bs).length))) = true := by decide

-- ABI byte order and flag conventions are separate from the wire format.
example : wordLE 1024 = [0, 4, 0, 0, 0, 0, 0, 0] := by decide
example : u64Slice [1#64, 256#64] =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by decide
example : u128Value 7#64 1#64 = 2^64 + 7 := by decide
example : encodeBool (2#64 != 0) = [1] := by decide

-- Shared malformed RLP is rejected by decodeBytesString.
example : decodeBytesString [] = .error (.header .inputTooShort) := by decide
example : decodeBytesString [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeBytesString [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeBytesString [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeBytesString [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeBytesString [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeBytesList.
example : decodeBytesList [] = .error (.header .inputTooShort) := by decide
example : decodeBytesList [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeBytesList [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeBytesList [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeBytesList [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeBytesList [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeStr.
example : decodeStr [] = .error (.header .inputTooShort) := by decide
example : decodeStr [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeStr [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeStr [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeStr [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeStr [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeBool.
example : decodeBool [] = .error (.header .inputTooShort) := by decide
example : decodeBool [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeBool [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeBool [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeBool [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeBool [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeU8.
example : decodeU8 [] = .error (.header .inputTooShort) := by decide
example : decodeU8 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU8 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU8 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeU8 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeU8 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeU16.
example : decodeU16 [] = .error (.header .inputTooShort) := by decide
example : decodeU16 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU16 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU16 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeU16 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeU16 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeU32.
example : decodeU32 [] = .error (.header .inputTooShort) := by decide
example : decodeU32 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU32 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU32 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeU32 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeU32 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeU64.
example : decodeU64 [] = .error (.header .inputTooShort) := by decide
example : decodeU64 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU64 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU64 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeU64 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeU64 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeU128.
example : decodeU128 [] = .error (.header .inputTooShort) := by decide
example : decodeU128 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU128 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeU128 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeU128 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeU128 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeArray20.
example : decodeArray20 [] = .error (.header .inputTooShort) := by decide
example : decodeArray20 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeArray20 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeArray20 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeArray20 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeArray20 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeArray32.
example : decodeArray32 [] = .error (.header .inputTooShort) := by decide
example : decodeArray32 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeArray32 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeArray32 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeArray32 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeArray32 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeExactU64.
example : decodeExactU64 [] = .error (.header .inputTooShort) := by decide
example : decodeExactU64 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeExactU64 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeExactU64 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeExactU64 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeExactU64 [0xb8, 56] = .error (.header .inputTooShort) := by decide

-- Shared malformed RLP is rejected by decodeExactArray32.
example : decodeExactArray32 [] = .error (.header .inputTooShort) := by decide
example : decodeExactArray32 [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeExactArray32 [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeExactArray32 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeExactArray32 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : decodeExactArray32 [0xb8, 56] = .error (.header .inputTooShort) := by decide

example : decodeU8 [0x80] = .ok (0, 1) := by decide
example : decodeU8 [1] = .ok (1, 1) := by decide
example : decodeU8 [0] = .error (.header .leadingZero) := by decide
example : decodeU8 [0x82, 0, 1] = .error .overflow := by decide
example : decodeU8 [0xc0] = .error .unexpectedList := by decide
example : decodeU8 (130 :: List.replicate 2 1) = .error .overflow := by decide
example : decodeU8 (130 :: List.replicate 1 1) = .error (.header .inputTooShort) := by decide

example : decodeU16 [0x80] = .ok (0, 1) := by decide
example : decodeU16 [1] = .ok (1, 1) := by decide
example : decodeU16 [0] = .error (.header .leadingZero) := by decide
example : decodeU16 [0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : decodeU16 [0xc0] = .error .unexpectedList := by decide
example : decodeU16 (131 :: List.replicate 3 1) = .error .overflow := by decide
example : decodeU16 (131 :: List.replicate 2 1) = .error (.header .inputTooShort) := by decide

example : decodeU32 [0x80] = .ok (0, 1) := by decide
example : decodeU32 [1] = .ok (1, 1) := by decide
example : decodeU32 [0] = .error (.header .leadingZero) := by decide
example : decodeU32 [0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : decodeU32 [0xc0] = .error .unexpectedList := by decide
example : decodeU32 (133 :: List.replicate 5 1) = .error .overflow := by decide
example : decodeU32 (133 :: List.replicate 4 1) = .error (.header .inputTooShort) := by decide

example : decodeU64 [0x80] = .ok (0, 1) := by decide
example : decodeU64 [1] = .ok (1, 1) := by decide
example : decodeU64 [0] = .error (.header .leadingZero) := by decide
example : decodeU64 [0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : decodeU64 [0xc0] = .error .unexpectedList := by decide
example : decodeU64 (137 :: List.replicate 9 1) = .error .overflow := by decide
example : decodeU64 (137 :: List.replicate 8 1) = .error (.header .inputTooShort) := by decide

example : decodeU128 [0x80] = .ok (0, 1) := by decide
example : decodeU128 [1] = .ok (1, 1) := by decide
example : decodeU128 [0] = .error (.header .leadingZero) := by decide
example : decodeU128 [0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : decodeU128 [0xc0] = .error .unexpectedList := by decide
example : decodeU128 (145 :: List.replicate 17 1) = .error .overflow := by decide
example : decodeU128 (145 :: List.replicate 16 1) = .error (.header .inputTooShort) := by decide

example : decodeExactU64 [0x80] = .ok (0, 1) := by decide
example : decodeExactU64 [1] = .ok (1, 1) := by decide
example : decodeExactU64 [0] = .error (.header .leadingZero) := by decide
example : decodeExactU64 [0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : decodeExactU64 [0xc0] = .error .unexpectedList := by decide
example : decodeExactU64 (137 :: List.replicate 9 1) = .error .overflow := by decide
example : decodeExactU64 (137 :: List.replicate 8 1) = .error (.header .inputTooShort) := by decide

example : decodeArray20 [0x80] = .error .unexpectedLength := by decide
example : decodeArray20 [0xc0] = .error .unexpectedList := by decide
example : decodeArray20 (147 :: List.replicate 19 0) = .error .unexpectedLength := by decide
example : decodeArray20 (149 :: List.replicate 21 0) = .error .unexpectedLength := by decide
example : decodeArray20 (148 :: List.replicate 19 0) = .error (.header .inputTooShort) := by decide

example : decodeArray32 [0x80] = .error .unexpectedLength := by decide
example : decodeArray32 [0xc0] = .error .unexpectedList := by decide
example : decodeArray32 (159 :: List.replicate 31 0) = .error .unexpectedLength := by decide
example : decodeArray32 (161 :: List.replicate 33 0) = .error .unexpectedLength := by decide
example : decodeArray32 (160 :: List.replicate 31 0) = .error (.header .inputTooShort) := by decide

example : decodeExactArray32 [0x80] = .error .unexpectedLength := by decide
example : decodeExactArray32 [0xc0] = .error .unexpectedList := by decide
example : decodeExactArray32 (159 :: List.replicate 31 0) = .error .unexpectedLength := by decide
example : decodeExactArray32 (161 :: List.replicate 33 0) = .error .unexpectedLength := by decide
example : decodeExactArray32 (160 :: List.replicate 31 0) = .error (.header .inputTooShort) := by decide

example : decodeBool [0xc0] = .error .unexpectedList := by decide

-- rlp_encode_header: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeHeader ⟨false, 56⟩) ([0xb8, 56]) = (([0xb8, 56] : List UInt8).length, [0xb8, 56]) := by decide
example : encodeInto (encodeHeader ⟨false, 56⟩) (List.replicate (([0xb8, 56] : List UInt8).length + 2) 0x55) =
    (([0xb8, 56] : List UInt8).length, [0xb8, 56] ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeHeader ⟨false, 56⟩) (List.replicate (([0xb8, 56] : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (([0xb8, 56] : List UInt8).length - 1) 0x55) := by decide

-- rlp_encode_bool: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeBool false) ([0x80]) = (([0x80] : List UInt8).length, [0x80]) := by decide
example : encodeInto (encodeBool false) (List.replicate (([0x80] : List UInt8).length + 2) 0x55) =
    (([0x80] : List UInt8).length, [0x80] ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeBool false) (List.replicate (([0x80] : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (([0x80] : List UInt8).length - 1) 0x55) := by decide

-- rlp_encode_u64: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeU64 1024) ([0x82, 4, 0]) = (([0x82, 4, 0] : List UInt8).length, [0x82, 4, 0]) := by decide
example : encodeInto (encodeU64 1024) (List.replicate (([0x82, 4, 0] : List UInt8).length + 2) 0x55) =
    (([0x82, 4, 0] : List UInt8).length, [0x82, 4, 0] ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeU64 1024) (List.replicate (([0x82, 4, 0] : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (([0x82, 4, 0] : List UInt8).length - 1) 0x55) := by decide

-- rlp_encode_u128: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeU128 (2^64)) ([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0]) = (([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length, [0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide
example : encodeInto (encodeU128 (2^64)) (List.replicate (([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length + 2) 0x55) =
    (([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length, [0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeU128 (2^64)) (List.replicate (([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (([0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).length - 1) 0x55) := by decide

-- rlp_encode_bytes: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeBytes [0, 0xff]) ([0x82, 0, 0xff]) = (([0x82, 0, 0xff] : List UInt8).length, [0x82, 0, 0xff]) := by decide
example : encodeInto (encodeBytes [0, 0xff]) (List.replicate (([0x82, 0, 0xff] : List UInt8).length + 2) 0x55) =
    (([0x82, 0, 0xff] : List UInt8).length, [0x82, 0, 0xff] ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeBytes [0, 0xff]) (List.replicate (([0x82, 0, 0xff] : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (([0x82, 0, 0xff] : List UInt8).length - 1) 0x55) := by decide

-- rlp_encode_array32: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeArray32 (List.replicate 32 0)) ((0xa0 :: List.replicate 32 0)) = (((0xa0 :: List.replicate 32 0) : List UInt8).length, (0xa0 :: List.replicate 32 0)) := by decide
example : encodeInto (encodeArray32 (List.replicate 32 0)) (List.replicate (((0xa0 :: List.replicate 32 0) : List UInt8).length + 2) 0x55) =
    (((0xa0 :: List.replicate 32 0) : List UInt8).length, (0xa0 :: List.replicate 32 0) ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeArray32 (List.replicate 32 0)) (List.replicate (((0xa0 :: List.replicate 32 0) : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (((0xa0 :: List.replicate 32 0) : List UInt8).length - 1) 0x55) := by decide

-- rlp_encode_list_u64: exact-fit, extra capacity, and short output preserve semantics.
example : encodeInto (encodeListU64 [0, 1, 128]) ([0xc4, 0x80, 1, 0x81, 128]) = (([0xc4, 0x80, 1, 0x81, 128] : List UInt8).length, [0xc4, 0x80, 1, 0x81, 128]) := by decide
example : encodeInto (encodeListU64 [0, 1, 128]) (List.replicate (([0xc4, 0x80, 1, 0x81, 128] : List UInt8).length + 2) 0x55) =
    (([0xc4, 0x80, 1, 0x81, 128] : List UInt8).length, [0xc4, 0x80, 1, 0x81, 128] ++ [0x55, 0x55]) := by decide
example : encodeInto (encodeListU64 [0, 1, 128]) (List.replicate (([0xc4, 0x80, 1, 0x81, 128] : List UInt8).length - 1) 0x55) =
    (2^64 - 1, List.replicate (([0xc4, 0x80, 1, 0x81, 128] : List UInt8).length - 1) 0x55) := by decide


-- Export manifest: no missing or accidentally added C ABI entry points.
example : alloyRlpMultiLib.exports = [
  "rlp_header_decode",
  "rlp_header_decode_bytes_string",
  "rlp_header_decode_bytes_list",
  "rlp_header_decode_str",
  "rlp_decode_bool",
  "rlp_decode_u8",
  "rlp_decode_u16",
  "rlp_decode_u32",
  "rlp_decode_u64",
  "rlp_decode_u128",
  "rlp_decode_array20",
  "rlp_decode_array32",
  "rlp_decode_exact_u64",
  "rlp_decode_exact_array32",
  "rlp_header_encode",
  "rlp_header_length",
  "rlp_encode_bool",
  "rlp_length_bool",
  "rlp_encode_u64",
  "rlp_length_u64",
  "rlp_encode_u128",
  "rlp_length_u128",
  "rlp_encode_bytes",
  "rlp_length_bytes",
  "rlp_encode_array32",
  "rlp_length_array32",
  "rlp_list_length_u64",
  "rlp_encode_list_u64"
] := by decide
-- Tier B draft specs. Vec<u8> is NOT Bytes: it contains integer elements.
example : decodeVecU8 [0xc0] = .ok ([], 1) := by decide
example : decodeVecU8 [0xc4, 0x80, 1, 0x81, 255, 0xff] = .ok ([0, 1, 255], 5) := by decide
example : decodeVecU8 [0xc0, 0, 0xff] = .ok ([], 1) := by decide
example : decodeVecU8 [0xc1, 0x80, 1] = .ok ([0], 2) := by decide
example : decodeVecU8 [0x80] = .error .unexpectedString := by decide
example : decodeVecU8 [0] = .error .unexpectedString := by decide
example : decodeVecU8 [] = .error (.header .inputTooShort) := by decide
example : decodeVecU8 [0xc1] = .error (.header .inputTooShort) := by decide
example : decodeVecU8 [0x81, 1] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeVecU8 [0xf8, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU8 [0xf8, 55] = .error (.header .nonCanonicalSize) := by decide
example : decodeVecU8 [0xf9, 1] = .error (.header .inputTooShort) := by decide
example : decodeVecU8 [0xf8, 56] = .error (.header .inputTooShort) := by decide
example : decodeVecU8 [0xc1, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU8 [0xc2, 0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeVecU8 [0xc2, 0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeVecU8 [0xc3, 0x82, 1, 0] = .error .overflow := by decide
example : decodeVecU8 [0xc3, 0x82, 0, 1] = .error .overflow := by decide
example : decodeVecU8 [0xc1, 0xc0] = .error .unexpectedList := by decide
-- Truncated item cannot steal bytes from after its enclosing list.
example : decodeVecU8 [0xc1, 0x81, 0x80] = .error (.header .inputTooShort) := by decide
-- Errors after earlier successful elements must free the partial vector.
example : decodeVecU8 [0xc3, 1, 2, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU8 (0xf8 :: 56 :: List.replicate 56 0x80 ++ [0xff]) =
    .ok (List.replicate 56 0, 58) := by decide

example : decodeVecU64 [0xc0, 0xff] = .ok ([], 1) := by decide
example : decodeVecU64 [0xc7, 0x80, 1, 0x81, 128, 0x82, 4, 0, 0xff] =
    .ok ([0, 1, 128, 1024], 8) := by decide
example : decodeVecU64 (0xc9 :: 0x88 :: List.replicate 8 255 ++ [0xff]) =
    .ok ([2^64 - 1], 10) := by decide
example : decodeVecU64 [] = .error (.header .inputTooShort) := by decide
example : decodeVecU64 [0xc2, 1] = .error (.header .inputTooShort) := by decide
example : decodeVecU64 [0x81, 1] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeVecU64 [0xf9, 0, 56] = .error (.header .leadingZero) := by decide
example : decodeVecU64 [0xf8, 55] = .error (.header .nonCanonicalSize) := by decide
example : decodeVecU64 [0xf9, 1] = .error (.header .inputTooShort) := by decide
example : decodeVecU64 [0xf8, 56] = .error (.header .inputTooShort) := by decide
example : decodeVecU64 [0x80] = .error .unexpectedString := by decide
example : decodeVecU64 [0] = .error .unexpectedString := by decide
example : decodeVecU64 [0xc1, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU64 [0xc3, 0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : decodeVecU64 [0xc2, 0x81, 1] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeVecU64 (0xca :: 0x89 :: List.replicate 9 1) = .error .overflow := by decide
example : decodeVecU64 [0xc1, 0xc0] = .error .unexpectedList := by decide
example : decodeVecU64 [0xc2, 0x82, 1, 0, 0xff] =
    .error (.header .inputTooShort) := by decide
example : decodeVecU64 [0xc4, 1, 2, 3, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU64 (0xf8 :: 56 :: List.replicate 56 0x80) =
    .ok (List.replicate 56 0, 58) := by decide

-- Bytes preserves binary data, including literal zero and invalid UTF-8.
example : decodeOwnedBytes [0x80, 0xff] = .ok ([], 1) := by decide
example : decodeOwnedBytes [0, 0xff] = .ok ([0], 1) := by decide
example : decodeOwnedBytes [0x82, 0, 255, 1] = .ok ([0, 255], 3) := by decide
example : decodeOwnedBytes [0x81, 128] = .ok ([128], 2) := by decide
example : decodeOwnedBytes [] = .error (.header .inputTooShort) := by decide
example : decodeOwnedBytes [0x81] = .error (.header .inputTooShort) := by decide
example : decodeOwnedBytes [0x82, 1] = .error (.header .inputTooShort) := by decide
example : decodeOwnedBytes [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeOwnedBytes [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeOwnedBytes [0xb9, 0, 56] = .error (.header .leadingZero) := by decide
example : decodeOwnedBytes [0xb8, 55] = .error (.header .nonCanonicalSize) := by decide
example : decodeOwnedBytes [0xb9, 1] = .error (.header .inputTooShort) := by decide
example : decodeOwnedBytes [0xb8, 56] = .error (.header .inputTooShort) := by decide
example : decodeOwnedBytes [0xc0] = .error .unexpectedList := by decide
example : decodeOwnedBytes [0xc1] = .error (.header .inputTooShort) := by decide
example : decodeOwnedBytes (0xb8 :: 56 :: List.replicate 56 255 ++ [0]) =
    .ok (List.replicate 56 255, 58) := by decide
example : decodeOwnedBytes (0xb9 :: 1 :: 0 :: List.replicate 256 42) =
    .ok (List.replicate 256 42, 259) := by decide

-- String owns the exact valid UTF-8 payload, never a lossy conversion.
example : decodeString [0x80, 0xff] = .ok ([], 1) := by decide
example : decodeString [0, 0xff] = .ok ([0], 1) := by decide
example : decodeString [0x83, 100, 111, 103, 0xff] = .ok ([100, 111, 103], 4) := by decide
example : decodeString [0x84, 0xf4, 0x8f, 0xbf, 0xbf, 0xff] =
    .ok ([0xf4, 0x8f, 0xbf, 0xbf], 5) := by decide
example : decodeString [] = .error (.header .inputTooShort) := by decide
example : decodeString [0x81] = .error (.header .inputTooShort) := by decide
example : decodeString [0x83, 0xe2, 0x82] = .error (.header .inputTooShort) := by decide
example : decodeString [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeString [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeString [0xb9, 0, 56] = .error (.header .leadingZero) := by decide
example : decodeString [0xb8, 55] = .error (.header .nonCanonicalSize) := by decide
example : decodeString [0xb9, 1] = .error (.header .inputTooShort) := by decide
example : decodeString [0xb8, 56] = .error (.header .inputTooShort) := by decide
example : decodeString [0xc0] = .error .unexpectedList := by decide
example : decodeString [0x81, 0x80] = .error .invalidUtf8 := by decide
example : decodeString [0x82, 0xc0, 0x80] = .error .invalidUtf8 := by decide
example : decodeString [0x83, 0xed, 0xa0, 0x80] = .error .invalidUtf8 := by decide
example : decodeString [0x84, 0xf4, 0x90, 0x80, 0x80] = .error .invalidUtf8 := by decide
example : decodeString [0x82, 0xe2, 0x82] = .error .invalidUtf8 := by decide
example : decodeString (0xb8 :: 56 :: List.replicate 56 65 ++ [0xff]) =
    .ok (List.replicate 56 65, 58) := by decide

-- Allocating encoders cannot report an RLP error or short-buffer sentinel.
-- Their only failure mode is stock Rust allocation abort, excluded from the
-- total-return contract by explicit HeapResourcesFit, not reclassified as RLP.
example : encodeU64Vec 0 = [0x80] := by decide
example : encodeU64Vec 1 = [1] := by decide
example : encodeU64Vec 127 = [127] := by decide
example : encodeU64Vec 128 = [0x81, 128] := by decide
example : encodeU64Vec 256 = [0x82, 1, 0] := by decide
example : encodeU64Vec (2^64 - 1) = 0x88 :: List.replicate 8 255 := by decide
example : encodeU64VecResult 0 = ⟨[0x80], 1, 0, 0⟩ := by decide
example : decodeExactU64 (encodeU64Vec 128 ++ [0]) = .error .unexpectedLength := by decide
example : decodeU64 (encodeU64Vec 128 ++ [0xff]) = .ok (128, 2) := by decide
example : decodeU64 [0x81, 1] = .error (.header .nonCanonicalSingleByte) := by decide
example : encodeBytesVec [] = [0x80] := by decide
example : encodeBytesVec [0] = [0] := by decide
example : encodeBytesVec [127] = [127] := by decide
example : encodeBytesVec [128] = [0x81, 128] := by decide
example : encodeBytesVec [0, 255] = [0x82, 0, 255] := by decide
example : encodeBytesVec (List.replicate 55 42) = 0xb7 :: List.replicate 55 42 := by decide
example : encodeBytesVec (List.replicate 56 42) = 0xb8 :: 56 :: List.replicate 56 42 := by decide
example : encodeBytesVec (List.replicate 256 42) =
    0xb9 :: 1 :: 0 :: List.replicate 256 42 := by decide
example : encodeBytesVecResult [] = ⟨[0x80], 1, 0, 0⟩ := by decide
example : decodeOwnedBytes (encodeBytesVec [0] ++ [0xff]) = .ok ([0], 1) := by decide
example : decodeExact decodeOwnedBytes (encodeBytesVec [0] ++ [0xff]) =
    .error .unexpectedLength := by decide

-- Exact ABI contents for every export, including zeroed partially decoded
-- errors and u64 element-count versus byte-count distinction.
example : decodeVecU8 [0xc3, 1, 0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU8 [0xc3, 1, 0xb8, 55] = .error (.header .nonCanonicalSize) := by decide
example : decodeVecU8 [0xc3, 1, 0xb9, 1] = .error (.header .inputTooShort) := by decide
example : decodeVecU8 [0xc2, 1, 0xc0] = .error .unexpectedList := by decide
example : decodeVecU64 [0xc3, 1, 0xb8, 0] = .error (.header .leadingZero) := by decide
example : decodeVecU64 [0xc3, 1, 0xb8, 55] = .error (.header .nonCanonicalSize) := by decide
example : decodeVecU64 [0xc3, 1, 0xb9, 1] = .error (.header .inputTooShort) := by decide
example : decodeVecU64 [0xc2, 1, 0xc0] = .error .unexpectedList := by decide
example : decodeOwnedBytes (0xb7 :: List.replicate 55 42) =
    .ok (List.replicate 55 42, 56) := by decide
example : decodeOwnedBytes (0xb8 :: 255 :: List.replicate 255 42) =
    .ok (List.replicate 255 42, 257) := by decide
example : decodeString [0x82, 0xdf, 0xbf] = .ok ([0xdf, 0xbf], 3) := by decide
example : decodeString [0x84, 0xf5, 0x80, 0x80, 0x80] = .error .invalidUtf8 := by decide
example : decodeVecU8Result [0xc2, 0x80, 1] = ⟨[0, 1], 2, 3, 0⟩ := by decide
example : decodeVecU8Result [0xc3, 1, 2, 0] = ⟨[], 0, 0, 3⟩ := by decide
example : decodeVecU64Result [0xc3, 0x82, 1, 0] =
    ⟨[0, 1, 0, 0, 0, 0, 0, 0], 1, 4, 0⟩ := by decide
example : decodeVecU64Result [0xc2, 1, 0] = ⟨[], 0, 0, 3⟩ := by decide
example : decodeBytesResult [0x82, 0, 255, 0xff] = ⟨[0, 255], 2, 3, 0⟩ := by decide
example : decodeBytesResult [0x81, 0] = ⟨[], 0, 0, 2⟩ := by decide
example : decodeStringResult [0, 0xff] = ⟨[0], 1, 1, 0⟩ := by decide
example : decodeStringResult [0x81, 128] = ⟨[], 0, 0, 11⟩ := by decide
example : heapRecord 0x1234 8 (decodeVecU8Result [0xc1, 1]) =
    wordLE 0x1234 ++ wordLE 1 ++ wordLE 8 ++ wordLE 2 ++ wordLE 0 := by decide
example : heapRecord 1234 999 (decodeVecU64Result [0xc2, 1, 0]) =
    List.replicate 32 0 ++ wordLE 3 := by decide
example : (heapRecord 1 0 (decodeBytesResult [0x80])).length = 40 := by decide
example : (heapRecord 1234 1 (encodeU64VecResult 0)).length = 40 := by decide
example : (heapRecord 1234 1 (encodeBytesVecResult [])).length = 40 := by decide

-- Tier C draft: Rlp::new checks only the first outer list header. Malformed
-- inner items are accepted here and rejected only when get_next reaches them.
example : rlpNew [] = .error (.header .inputTooShort) := by decide
example : rlpNew [0xc0, 1] = .ok ([], 1) := by decide
example : rlpNew [0xc2, 1, 0x80, 0xff] = .ok ([1, 0x80], 3) := by decide
example : rlpNew [0xc1, 0xff, 1] = .ok ([0xff], 2) := by decide
example : rlpNew [0xc1, 0x81, 0x80] = .ok ([0x81], 2) := by decide
example : rlpNew (0xf8 :: 56 :: List.replicate 56 0x80 ++ [0xff]) =
    .ok (List.replicate 56 0x80, 58) := by decide
example : rlpNew [0xc1] = .error (.header .inputTooShort) := by decide
example : rlpNew [0xf9, 1] = .error (.header .inputTooShort) := by decide
example : rlpNew [0xf8, 56] = .error (.header .inputTooShort) := by decide
example : rlpNew [0x81, 0] = .error (.header .nonCanonicalSingleByte) := by decide
example : rlpNew [0x81, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : rlpNew [0xf8, 0] = .error (.header .leadingZero) := by decide
example : rlpNew [0xf8, 55] = .error (.header .nonCanonicalSize) := by decide
example : rlpNew [0] = .error .unexpectedString := by decide
example : rlpNew [0x80] = .error .unexpectedString := by decide
example : rlpNew [0x81, 128] = .error .unexpectedString := by decide
example : rlpNewResult 4096 [0xc0, 1] (List.replicate 16 99) =
    (0, rlpCursorRecord 4097 0) := by decide
example : rlpNewResult 4096 [0xc2, 1, 2, 3] (List.replicate 16 99) =
    (0, rlpCursorRecord 4097 2) := by decide
example : rlpNewResult 4096 [0xc1] (List.replicate 16 99) =
    (1, List.replicate 16 99) := by decide

-- Empty iteration, Some(0), suffix after one item, and exact next ABI fields.
example : rlpNextU64 [] = .ok (none, 0) := by decide
example : rlpNextU64 [0x80] = .ok (some 0, 1) := by decide
example : rlpNextU64 [1, 0xff] = .ok (some 1, 1) := by decide
example : rlpNextU64 [0x81, 128, 1] = .ok (some 128, 2) := by decide
example : rlpNextU64 [0x88, 255, 255, 255, 255, 255, 255, 255, 255, 1] =
    .ok (some (2^64 - 1), 9) := by decide
example : rlpNextFields [] = (0, 0, 0, 0) := by decide
example : rlpNextFields [0x80, 1] = (0, 1, 1, 0) := by decide
example : rlpNextFields [0x81, 128, 1] = (128, 1, 2, 0) := by decide
example : rlpNextFields [0x81] = (0, 0, 0, 1) := by decide
example : rlpNextU64 [0x81, 1] =
    .error (.header .nonCanonicalSingleByte) := by decide
example : rlpNextU64 [0x81, 127] =
    .error (.header .nonCanonicalSingleByte) := by decide
example : rlpNextU64 [0] = .error (.header .leadingZero) := by decide
example : rlpNextU64 [0x82, 0, 1] = .error (.header .leadingZero) := by decide
example : rlpNextU64 [0xb8, 0] = .error (.header .leadingZero) := by decide
example : rlpNextU64 [0xb8, 1] = .error (.header .nonCanonicalSize) := by decide
example : rlpNextU64 [0xb9, 1] = .error (.header .inputTooShort) := by decide
example : rlpNextU64 [0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9] =
    .error .overflow := by decide
example : rlpNextU64 [0xc0] = .error .unexpectedList := by decide
example : rlpNextRemaining [0x80, 1, 0xff] = [1, 0xff] := by decide
example : rlpNextU64 (rlpNextRemaining [0x80, 1, 0xff]) = .ok (some 1, 1) := by decide
example : rlpNextRemaining (rlpNextRemaining [0x80, 1, 0xff]) = [0xff] := by decide
example : rlpNextRemaining [0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9] =
    [0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
example : rlpNextAdvance [0xb8, 0] = 0 := by decide
example : rlpNextU64 (rlpNextRemaining [0xb8, 0]) =
    .error (.header .leadingZero) := by decide
example : rlpNextU64 (rlpNextRemaining [1]) = .ok (none, 0) := by decide
example : rlpNextU64 (rlpNextRemaining []) = .ok (none, 0) := by decide

-- NonZeroU64 retains canonical u64 errors and rejects canonical zero distinctly.
example : decodeNonZeroU64 [1, 0xff] = .ok (1, 1) := by decide
example : decodeNonZeroU64 [0x81, 128] = .ok (128, 2) := by decide
example : decodeNonZeroU64 [0x82, 1, 0] = .ok (256, 3) := by decide
example : decodeNonZeroU64 [0x88, 255, 255, 255, 255, 255, 255, 255, 255] =
    .ok (2^64 - 1, 9) := by decide
example : decodeNonZeroU64 [0x80, 1] = .error .zeroInteger := by decide
example : decodeNonZeroU64 [] = .error (.decode (.header .inputTooShort)) := by decide
example : decodeNonZeroU64 [0x81] = .error (.decode (.header .inputTooShort)) := by decide
example : decodeNonZeroU64 [0xb9, 1] = .error (.decode (.header .inputTooShort)) := by decide
example : decodeNonZeroU64 [0xb8, 56] = .error (.decode (.header .inputTooShort)) := by decide
example : decodeNonZeroU64 [0x81, 0] =
    .error (.decode (.header .nonCanonicalSingleByte)) := by decide
example : decodeNonZeroU64 [0x81, 127] =
    .error (.decode (.header .nonCanonicalSingleByte)) := by decide
example : decodeNonZeroU64 [0] = .error (.decode (.header .leadingZero)) := by decide
example : decodeNonZeroU64 [0x82, 0, 1] =
    .error (.decode (.header .leadingZero)) := by decide
example : decodeNonZeroU64 [0xb8, 0] =
    .error (.decode (.header .leadingZero)) := by decide
example : decodeNonZeroU64 [0xb8, 1] =
    .error (.decode (.header .nonCanonicalSize)) := by decide
example : decodeNonZeroU64 [0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9] =
    .error (.decode .overflow) := by decide
example : decodeNonZeroU64 [0xc0] = .error (.decode .unexpectedList) := by decide
example : nonZeroFields [0x80] = (0, 0, 0, 13) := by decide
example : nonZeroFields [1, 0xff] = (1, 0, 1, 0) := by decide
example : nonZeroFields [0x81, 1] = (0, 0, 0, 2) := by decide
example : encodeNonZeroU64Into 0 [99, 99] = (2^64 - 1, [99, 99]) := by decide
example : encodeNonZeroU64Into 1 [99, 99] = (1, [1, 99]) := by decide
example : encodeNonZeroU64Into 127 [99, 99] = (1, [127, 99]) := by decide
example : encodeNonZeroU64Into 128 [99] = (2^64 - 1, [99]) := by decide
example : encodeNonZeroU64Into 128 [99, 99, 99] = (2, [0x81, 128, 99]) := by decide
example : encodeNonZeroU64Into 256 [] = (2^64 - 1, []) := by decide
example : encodeNonZeroU64Into (2^64 - 1) (List.replicate 10 99) =
    (9, [0x88, 255, 255, 255, 255, 255, 255, 255, 255, 99]) := by decide
example : nonZeroU64Length 0 = 2^64 - 1 := by decide
example : nonZeroU64Length 1 = 1 := by decide
example : nonZeroU64Length 127 = 1 := by decide
example : nonZeroU64Length 128 = 2 := by decide
example : nonZeroU64Length 256 = 3 := by decide
example : nonZeroU64Length (2^64 - 1) = 9 := by decide

-- Raw str adapters accept exactly UTF-8, including NUL and noncharacters.
example : encodeStrInto [] [99, 99] = (1, [0x80, 99]) := by decide
example : encodeStrInto [0] [99, 99] = (1, [0, 99]) := by decide
example : encodeStrInto [1] [99, 99] = (1, [1, 99]) := by decide
example : encodeStrInto [127] [99] = (1, [127]) := by decide
example : encodeStrInto [99, 97, 116] (List.replicate 5 99) =
    (4, [0x83, 99, 97, 116, 99]) := by decide
example : encodeStrInto [0xc2, 0x80] [99, 99, 99] =
    (3, [0x82, 0xc2, 0x80]) := by decide
example : encodeStrInto [0xe2, 0x82, 0xac] [99, 99, 99] =
    (2^64 - 1, [99, 99, 99]) := by decide
example : encodeStrInto [0xf4, 0x8f, 0xbf, 0xbf] (List.replicate 5 99) =
    (5, [0x84, 0xf4, 0x8f, 0xbf, 0xbf]) := by decide
example : encodeStrInto [0x80] [99, 99] = (2^64 - 1, [99, 99]) := by decide
example : encodeStrInto [0xc0, 0x80] [99, 99] = (2^64 - 1, [99, 99]) := by decide
example : encodeStrInto [0xed, 0xa0, 0x80] [99, 99] = (2^64 - 1, [99, 99]) := by decide
example : encodeStrInto [0xf4, 0x90, 0x80, 0x80] [] = (2^64 - 1, []) := by decide
example : encodeStrInto [0xe2, 0x82] [] = (2^64 - 1, []) := by decide
example : encodeStrInto [] [] = (2^64 - 1, []) := by decide
example : strLength [] = 1 := by decide
example : strLength [0] = 1 := by decide
example : strLength [0xc2, 0x80] = 3 := by decide
example : strLength [0xef, 0xbb, 0xbf] = 4 := by decide
example : strLength [0xef, 0xbf, 0xbf] = 4 := by decide
example : strLength (List.replicate 55 97) = 56 := by decide
example : strLength (List.replicate 56 97) = 58 := by decide
example : strLength (List.replicate 255 97) = 257 := by decide
example : strLength (List.replicate 256 97) = 259 := by decide
example : strLength [0xbf] = 2^64 - 1 := by decide
example : strLength [0xc1, 0xbf] = 2^64 - 1 := by decide
example : strLength [0xc2] = 2^64 - 1 := by decide
example : strLength [0xe0, 0x9f, 0xbf] = 2^64 - 1 := by decide
example : strLength [0xf0, 0x8f, 0xbf, 0xbf] = 2^64 - 1 := by decide
example : strLength [0xf5, 0x80, 0x80, 0x80] = 2^64 - 1 := by decide
example : strLength [0xff] = 2^64 - 1 := by decide

-- Fixed-size encoding shares canonical wire bytes and preserves unused output.
example : encodeFixedSizeU64Into 0 [99, 99] = (1, [0x80, 99]) := by decide
example : encodeFixedSizeU64Into 1 [99, 99] = (1, [1, 99]) := by decide
example : encodeFixedSizeU64Into 127 [99, 99] = (1, [127, 99]) := by decide
example : encodeFixedSizeU64Into 128 [99, 99] = (2, [0x81, 128]) := by decide
example : encodeFixedSizeU64Into 256 [99, 99, 99, 99] =
    (3, [0x82, 1, 0, 99]) := by decide
example : encodeFixedSizeU64Into 0 [] = (2^64 - 1, []) := by decide
example : encodeFixedSizeU64Into 128 [99] = (2^64 - 1, [99]) := by decide
example : encodeFixedSizeU64Into (2^64 - 1) (List.replicate 8 99) =
    (2^64 - 1, List.replicate 8 99) := by decide
example : encodeFixedSizeU64Into (2^64 - 1) (List.replicate 10 99) =
    (9, [0x88, 255, 255, 255, 255, 255, 255, 255, 255, 99]) := by decide
example : decodeU64 ((encodeFixedSizeU64Into 1 [99, 99]).2) = .ok (1, 1) := by decide

-- encode_iter emits one list, not bare concatenation, and does not lose the
-- first pass's items. Duplicate zeros and long list length boundaries matter.
example : encodeIterU64Into [] [99, 99] = (1, [0xc0, 99]) := by decide
example : encodeIterU64Into [0] [99, 99, 99] = (2, [0xc1, 0x80, 99]) := by decide
example : encodeIterU64Into [1] [99, 99, 99] = (2, [0xc1, 1, 99]) := by decide
example : encodeIterU64Into [127] [99, 99] = (2, [0xc1, 127]) := by decide
example : encodeIterU64Into [0, 1, 0, 128] (List.replicate 7 99) =
    (6, [0xc5, 0x80, 1, 0x80, 0x81, 128, 99]) := by decide
example : encodeIterU64Into [] [] = (2^64 - 1, []) := by decide
example : encodeIterU64Into [128] [99, 99] = (2^64 - 1, [99, 99]) := by decide
example : encodeIterU64Into (List.replicate 55 0) (List.replicate 57 99) =
    (56, 0xf7 :: List.replicate 55 0x80 ++ [99]) := by decide
example : encodeIterU64Into (List.replicate 56 0) (List.replicate 59 99) =
    (58, [0xf8, 56] ++ List.replicate 56 0x80 ++ [99]) := by decide
example : encodeIterU64Into (List.replicate 256 0) (List.replicate 260 99) =
    (259, [0xf9, 1, 0] ++ List.replicate 256 0x80 ++ [99]) := by decide
example : rlpNew ((encodeIterU64Into [1] [99, 99, 99]).2) = .ok ([1], 2) := by decide

-- Tier C review regressions: width-2 payload pointers, outer kind, overloaded
-- encoder failures, and the ASCII/continuation boundary.
example : rlpNew ([0xf9, 1, 0] ++ List.replicate 256 0x80 ++ [0xff]) =
    .ok (List.replicate 256 0x80, 259) := by decide
example : rlpNewResult 4096 ([0xf9, 1, 0] ++ List.replicate 256 0x80 ++ [0xff]) [] =
    (0, rlpCursorRecord 4099 256) := by decide
example : rlpNewResult 4096 ([0xf8, 56] ++ List.replicate 56 0x80) [] =
    (0, rlpCursorRecord 4098 56) := by decide
example : rlpNew ([0xb8, 56] ++ List.replicate 56 0x80) =
    .error .unexpectedString := by decide
example : encodeNonZeroU64Into 0 [99] = encodeNonZeroU64Into 128 [99] := by decide
example : strLength [0x80] = 2^64 - 1 := by decide
example : strLength [0x7f] = 1 := by decide
example : rlpNewThenNextU64 [0xc2, 0x80, 1, 0xff] = .ok (some 0, 1) := by decide
example : rlpNewThenNextU64 [0xc3, 0x82, 1, 0, 0xff] = .ok (some 256, 3) := by decide
example : rlpNewThenNextU64 [0xc0, 1] = .ok (none, 0) := by decide
example : rlpNewThenNextU64 [0xc1, 0x81, 0x80] =
    .error (.header .inputTooShort) := by decide
example : rlpNewThenNextU64 [0xc2, 0x81, 1] =
    .error (.header .nonCanonicalSingleByte) := by decide
example : rlpNewThenNextU64 [0xc1, 0] = .error (.header .leadingZero) := by decide
example : rlpNewThenNextU64 [0xc1] = .error (.header .inputTooShort) := by decide
example : rlpNewResult (2^64 - 1) [0xc0] [] =
    (0, rlpCursorRecord 0 0) := by decide

/-! Tier C heap DRAFT: item 13, item 17, item 18. All expected values are
concrete Appendix B fixtures. Existing Tier B examples still cover the reused
Vec<u64> decoder; the additional examples below exercise the new export view. -/

-- Raw string slices, shallow item spans, ignored outer suffix, no typed zero rule.
example : decodeRawResult [0] = ⟨0, 0, 1, [], 1, 0⟩ := by decide
example : decodeRawResult [127, 255] = ⟨0, 0, 1, [], 1, 0⟩ := by decide
example : decodeRawResult [128, 255] = ⟨0, 1, 0, [], 1, 0⟩ := by decide
example : decodeRawResult [129, 255, 0] = ⟨0, 1, 1, [], 2, 0⟩ := by decide
example : decodeRawResult [192, 255] = ⟨1, 0, 0, [], 1, 0⟩ := by decide
example : decodeRawResult [196, 0, 128, 193, 129, 255] =
    ⟨1, 0, 3, [(1, 1), (2, 1), (3, 2)], 5, 0⟩ := by decide
example : decodeRawResult [194, 193, 0] =
    ⟨1, 0, 1, [(1, 2)], 3, 0⟩ := by decide
example : (decodeRawResult []).error = 1 := by decide
example : (decodeRawResult [129]).error = 1 := by decide
example : (decodeRawResult [193]).error = 1 := by decide
example : (decodeRawResult [129, 0]).error = 2 := by decide
example : (decodeRawResult [129, 127]).error = 2 := by decide
example : (decodeRawResult [184, 0]).error = 3 := by decide
example : (decodeRawResult [249, 0, 56]).error = 3 := by decide
example : (decodeRawResult [184, 55]).error = 4 := by decide
example : (decodeRawResult [248, 55]).error = 4 := by decide
example : (decodeRawResult [184, 56]).error = 1 := by decide
example : (decodeRawResult [193, 129, 128]).error = 1 := by decide
example : (decodeRawResult [194, 129, 1]).error = 2 := by decide
example : (decodeRawResult [195, 1, 184, 55]).error = 4 := by decide
example : decodeRawResult (184 :: 56 :: List.replicate 56 255) =
    ⟨0, 2, 56, [], 58, 0⟩ := by decide
example : decodeRawResult (185 :: 1 :: 0 :: List.replicate 256 255) =
    ⟨0, 3, 256, [], 259, 0⟩ := by decide
example : (decodeRawResult (224 :: List.replicate 32 128)).spans =
    (List.range 32).map (fun i => (i + 1, 1)) := by decide
example : (decodeRawResult (225 :: List.replicate 33 128)).spans =
    (List.range 33).map (fun i => (i + 1, 1)) := by decide
example : (decodeRawResult (226 :: (List.replicate 33 128 ++ [129]))).error = 1 := by decide
example : rawRecord 0 0 (decodeRawResult [194, 129, 0]) =
    wordLE 0 ++ wordLE 0 ++ wordLE 0 ++ wordLE 0 ++ wordLE 0 ++ wordLE 0 ++ wordLE 2 := by decide
example : rawSpanBytes [(1, 2), (3, 1)] =
    wordLE 1 ++ wordLE 2 ++ wordLE 3 ++ wordLE 1 := by decide

-- Vec<u64> trait encoder and length, and the existing decoder in the new view.
example : encodeVecU64 [] = [192] := by decide
example : lengthVecU64 [] = 1 := by decide
example : encodeVecU64 [0, 1, 127, 128, 255, 256] =
    [202, 128, 1, 127, 129, 128, 129, 255, 130, 1, 0] := by decide
example : lengthVecU64 [0, 1, 127, 128, 255, 256] = 11 := by decide
example : encodeVecU64 [2^64 - 1] = [201, 136, 255, 255, 255, 255, 255, 255, 255, 255] := by decide
example : lengthVecU64 [2^64 - 1] = 10 := by decide
example : decodeVecU64 [194, 128, 1, 255] = .ok ([0, 1], 3) := by decide
example : (decodeVecU64Result [194, 129, 0]).error = 2 := by decide
example : (decodeVecU64Result [193, 0]).error = 3 := by decide
example : (decodeVecU64Result [202, 137, 1, 1, 1, 1, 1, 1, 1, 1, 1]).error = 6 := by decide
example : (decodeVecU64Result [128]).error = 8 := by decide
example : (decodeVecU64Result [193, 192]).error = 9 := by decide
example : (decodeVecU64Result [195, 1, 184, 55]).error = 4 := by decide
example : (decodeVecU64Result [195, 1, 184, 0]).error = 3 := by decide
example : (decodeVecU64Result [194, 1, 129, 128]).error = 1 := by decide
example : encodeVecU64Result [0, 1] = ⟨[194, 128, 1], 3, 0, 0⟩ := by decide
example : encodeVecU64 (List.replicate 56 0) = 248 :: 56 :: List.replicate 56 128 := by decide
example : lengthVecU64 (List.replicate 56 0) = 58 := by decide

-- Nested Vec<u8> means a list of canonical INTEGER LISTS, not strings.
example : encodeVecVecU8 [] = [192] := by decide
example : encodeVecVecU8 [[]] = [193, 192] := by decide
example : encodeVecVecU8 [[0]] = [194, 193, 128] := by decide
example : encodeVecVecU8 [[], [0, 255]] = [197, 192, 195, 128, 129, 255] := by decide
example : lengthVecVecU8 [] = 1 := by decide
example : lengthVecVecU8 [[]] = 2 := by decide
example : lengthVecVecU8 [[0]] = 3 := by decide
example : lengthVecVecU8 [[], [0, 255]] = 6 := by decide
example : encodeVecVecU8Result [[0]] = ⟨[194, 193, 128], 3, 0, 0⟩ := by decide
example : encodeVecVecU8 (List.replicate 56 []) = 248 :: 56 :: List.replicate 56 192 := by decide
example : lengthVecVecU8 (List.replicate 56 []) = 58 := by decide
example : decodeVecVecU8 [192, 255] = .ok ([], 1) := by decide
example : decodeVecVecU8 [193, 192] = .ok ([[]], 2) := by decide
example : decodeVecVecU8 [194, 193, 128, 255] = .ok ([[0]], 3) := by decide
example : decodeVecVecU8 [197, 192, 195, 128, 129, 255] = .ok ([[], [0, 255]], 6) := by decide
example : decodeVecVecU8Result [] = ⟨[], 0, 1⟩ := by decide
example : (decodeVecVecU8Result [129, 0]).error = 2 := by decide
example : (decodeVecVecU8Result [184, 0]).error = 3 := by decide
example : (decodeVecVecU8Result [248, 55]).error = 4 := by decide
example : (decodeVecVecU8Result [128]).error = 8 := by decide
example : (decodeVecVecU8Result [193, 128]).error = 8 := by decide
example : (decodeVecVecU8Result [194, 193, 0]).error = 3 := by decide
example : (decodeVecVecU8Result [195, 194, 129, 1]).error = 2 := by decide
example : (decodeVecVecU8Result [194, 193, 192]).error = 9 := by decide
example : (decodeVecVecU8Result [196, 195, 130, 1, 0]).error = 6 := by decide
example : (decodeVecVecU8Result [194, 193, 129, 128]).error = 1 := by decide
example : decodeVecVecU8Result [195, 192, 193, 0] = ⟨[], 0, 3⟩ := by decide
example : (decodeVecVecU8Result [195, 192, 184, 55]).error = 4 := by decide

-- Append is NOT transactional: retain old + complete preceding items on error.
example : decodeAppendU64 [] [192, 255] = ⟨[], 1, 0⟩ := by decide
example : decodeAppendU64 [7] [192] = ⟨[7], 1, 0⟩ := by decide
example : decodeAppendU64 [7] [195, 128, 1, 127, 255] = ⟨[7, 0, 1, 127], 4, 0⟩ := by decide
example : decodeAppendU64 [7] [] = ⟨[7], 0, 1⟩ := by decide
example : decodeAppendU64 [7] [129, 0] = ⟨[7], 0, 2⟩ := by decide
example : decodeAppendU64 [7] [184, 0] = ⟨[7], 0, 3⟩ := by decide
example : decodeAppendU64 [7] [248, 55] = ⟨[7], 0, 4⟩ := by decide
example : decodeAppendU64 [7] [128] = ⟨[7], 0, 8⟩ := by decide
example : decodeAppendU64 [7] [195, 1, 2, 0] = ⟨[7, 1, 2], 0, 3⟩ := by decide
example : decodeAppendU64 [7] [195, 1, 129, 1] = ⟨[7, 1], 0, 2⟩ := by decide
example : decodeAppendU64 [7] [194, 1, 192] = ⟨[7, 1], 0, 9⟩ := by decide
example : decodeAppendU64 [7] [194, 1, 129, 128] = ⟨[7, 1], 0, 1⟩ := by decide
example : decodeAppendU64 [7] [195, 1, 184, 55] = ⟨[7, 1], 0, 4⟩ := by decide
example : decodeAppendU64 [7] [202, 137, 1, 1, 1, 1, 1, 1, 1, 1, 1] = ⟨[7], 0, 6⟩ := by decide
example : decodeAppendU64 [7] [201, 136, 255, 255, 255, 255, 255, 255, 255, 255, 0] =
    ⟨[7, 2^64 - 1], 10, 0⟩ := by decide
example : decodeAppendU64 (decodeAppendU64 [7] [194, 1, 0]).values [194, 1, 0] =
    ⟨[7, 1, 1], 0, 3⟩ := by decide
example : decodeAppendU64 (decodeAppendU64 [7] [194, 1, 0]).values [193, 128] =
    ⟨[7, 1, 0], 2, 0⟩ := by decide
example : appendRecord 4096 16 (decodeAppendU64 [7] [194, 1, 0]) =
    wordLE 4096 ++ wordLE 2 ++ wordLE 16 ++ wordLE 0 ++ wordLE 3 := by decide
example : appendRecord 4096 16 (decodeAppendU64 [] [192]) =
    wordLE 4096 ++ wordLE 0 ++ wordLE 16 ++ wordLE 1 ++ wordLE 0 := by decide
example : heapRecord 8 0 (decodeVecU64Result [192]) =
    wordLE 8 ++ wordLE 0 ++ wordLE 0 ++ wordLE 1 ++ wordLE 0 := by decide
example : heapRecord 4096 8 (encodeVecVecU8Result [[0]]) =
    wordLE 4096 ++ wordLE 3 ++ wordLE 8 ++ wordLE 0 ++ wordLE 0 := by decide
example : rawRecord 4096 4 (decodeRawResult [194, 128, 192]) =
    wordLE 1 ++ wordLE 0 ++ wordLE 2 ++ wordLE 4096 ++
      wordLE 4 ++ wordLE 3 ++ wordLE 0 := by decide
example : tierCNestedRecords [[], [0, 255]]
    [⟨BitVec.ofNat 64 1, 0⟩, ⟨BitVec.ofNat 64 4096, 8⟩] =
    wordLE 1 ++ wordLE 0 ++ wordLE 0 ++
      wordLE 4096 ++ wordLE 2 ++ wordLE 8 := by decide
example : tierCNestedInputRecord [[0, 255], []] [4096#64, 1#64] =
    wordLE 4096 ++ wordLE 2 ++ wordLE 1 ++ wordLE 0 := by decide
example : tierCBlockCount [0, 8, 0, 24] = 2 := by decide
example : tierCBlockCost [0, 8, 0, 24] = 131072 := by decide
example : alloyRlpTierCHeapMultiLib.exports =
    ["rlp_header_decode_raw", "rlp_decode_vec_u64", "rlp_encode_vec_u64",
     "rlp_length_vec_u64", "rlp_decode_vec_vec_u8", "rlp_encode_vec_vec_u8",
     "rlp_length_vec_vec_u8", "rlp_decode_append_u64"] := by decide
-- No successful-path allocator/growth helper may remain an external stub.
-- These three abort/bounds failures remain obligations for future proofs.
example : alloyRlpTierCHeapMultiLib.blocks.all (fun b => b.externs.all (fun name =>
    ["_RNvCs1njKG4L9aB3_7___rustc26___rust_alloc_error_handler",
     "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflow",
     "_RNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_fail"].contains name)) = true := by decide

-- Tier C heap review regressions. Empty data words are typed sentinels,
-- not null; capacities are zero and the storage predicate owns no Block.
example : TierCFreshVecShape 8#64 8 0 0 := by decide
example : ¬ TierCFreshVecShape 4096#64 8 0 4 := by decide
example : ¬ TierCFreshVecShape 0#64 8 0 0 := by decide
example : TierCFreshVecShape 1#64 1 0 0 := by decide
example : tierCVecCapacity 4 0 0 = 0 := by decide
example : tierCVecCapacity 4 0 1 = 4 := by decide
example : tierCVecCapacity 4 0 5 = 8 := by decide
example : tierCVecCapacity 8 0 1 = 8 := by decide
example : tierCVecCapacity 8 0 9 = 16 := by decide
example : tierCVecCapacity 4 1 2 = 4 := by decide
example : tierCVecCapacity 4 3 4 = 6 := by decide
example : tierCVecCapacity 4 3 7 = 12 := by decide
example : tierCVecCapacity 4 1 17 = 32 := by decide
example : tierCVecCapacity 4 16 0 = 16 := by decide
example : tierCVecCapacity 4 16 16 = 16 := by decide
example : tierCVecCapacity 4 16 17 = 32 := by decide
example : decodeVecVecU8 (248 :: 56 :: List.replicate 56 192) =
    .ok (List.replicate 56 [], 58) := by decide
example : decodeVecVecU8 (249 :: 1 :: 0 :: List.replicate 256 192) =
    .ok (List.replicate 256 [], 259) := by decide
example : decodeVecVecU8 (248 :: 58 :: 248 :: 56 :: List.replicate 56 1) =
    .ok ([List.replicate 56 1], 60) := by decide
example : (decodeRawResult [193, 129]).error = 1 := by decide
example : lengthVecVecU8 (List.replicate 54 []) = 55 := by decide
example : lengthVecVecU8 (List.replicate 55 []) = 56 := by decide
example : lengthVecVecU8 (List.replicate 56 []) = 58 := by decide
example : lengthVecVecU8 (List.replicate 57 []) = 59 := by decide

end CaseStudies.AlloyRlp
