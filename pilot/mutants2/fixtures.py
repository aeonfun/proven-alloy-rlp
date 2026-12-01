from pathlib import Path
import json

def generate(P, W):
    cases = json.loads((W / "cases.json").read_text())
    for c in cases:
     n=c['name'];enc=c['args']is not None
     src='use alloy_rlp_verified as wrapper;\n\n#[test]\nfn witness() {\n'
     if enc:
      call='wrapper::tier_a::'+c['fn']
      params='0, output.as_mut_ptr(), 3' if n=='EncodeZero' else f'{1 if n=="EncodeListFlag" else 0}, {55 if n=="EncodeNonminimal" else 0}, output.as_mut_ptr(), 3'
      code=2 if n in ['EncodeNonminimal','EncodeMiscount'] else 1
      data=[0,165,165] if n=='EncodeZero' else ([184,55,165] if n=='EncodeNonminimal' else [128,165,165])
      src+=f'    let mut output = [0xa5u8; 3];\n    let code = unsafe {{ {call}({params}) }};\n    assert_eq!(code, {code});\n    assert_eq!(output, {data!r});\n'
     else:
      src+=f'    let input = {c["input"]!r};\n'
      if c['header']:
       ty='wrapper::HeaderOut';call='wrapper::'+c['fn']
      elif c['record']:
       ty='wrapper::tier_a::ArrayOut';call='wrapper::tier_a::'+c['fn']
      elif c['fn'].startswith('rlp_header_decode_bytes'):
       ty='wrapper::tier_a::SliceOut';call='wrapper::tier_a::'+c['fn']
      else:
       ty='wrapper::tier_a::ScalarOut';call='wrapper::tier_a::'+c['fn']
      src+=f'    let mut output = {ty}::default();\n    let code = unsafe {{ {call}(input.as_ptr(), input.len(), &mut output) }};\n'
      if c['record']:
       src+='    assert_eq!(code, 0);\n    assert_eq!(output.value, [1; 32]);\n    assert_eq!(output.consumed, 33);\n    assert_eq!(output.error, 0);\n'
      else:
       src+=f'    assert_eq!(code, {c["actual"][-1]});\n    let words = unsafe {{ core::ptr::read((&output as *const {ty}).cast::<[u64; 4]>()) }};\n    assert_eq!(words, {c["actual"]!r});\n'
     src+='}\n\n#[test]\nfn canonical_neighbor() {\n    let mut input = &[1u8][..];\n    let h = alloy_rlp::Header::decode(&mut input).unwrap();\n    assert!(!h.list);\n    assert_eq!(h.payload_length, 1);\n    assert_eq!(input, &[1]);\n}\n'
     d=W/n/'Implementation/tests';d.mkdir(exist_ok=True);(d/'mutant.rs').write_text(src)
