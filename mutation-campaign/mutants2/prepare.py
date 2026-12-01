from pathlib import Path
import shutil, difflib, json, argparse, os
import fixtures, vec, hashlib
# Default layout (see README.md): alloy-rlp/ and mutants2/ sit next to the
# code-verification checkout, i.e. four levels above this package.
PKG=Path(__file__).resolve().parents[2]
p=argparse.ArgumentParser();p.add_argument('--upstream',type=Path,default=PKG/'../../../../alloy-rlp');p.add_argument('--work',type=Path,default=PKG/'../../../../mutants2');p.add_argument('--package',type=Path,default=PKG);a=p.parse_args()
P=a.package.resolve(); W=a.work.resolve(); U=a.upstream.resolve()
baseline = json.loads((Path(__file__).parent/'baseline.json').read_text())
for root, entries in [(U, baseline['upstream']), (P, baseline['package'])]:
 for relative, expected in entries.items():
  actual = hashlib.sha256((root/relative).read_bytes()).hexdigest()
  if actual != expected:
   raise SystemExit(f'Baseline hash mismatch: {root/relative}')
lib=(P/'Implementation/src/lib.rs').read_text()
H='alloy-rlp/crates/rlp/src/header.rs';D='alloy-rlp/crates/rlp/src/decode.rs';E='alloy-rlp/crates/rlp/src/encode.rs';L='Implementation/src/lib.rs'
cases=[]
def add(n,fn,inp,spec,actual,edits,header=False,args=None,record=None,note=''):
 cases.append(dict(name=n,fn=fn,input=inp,spec=spec,actual=actual,edits=edits,header=header,args=args,record=record,note=note))
add('LongLeadingZero','rlp_header_decode',[0xb9,0,56]+[0]*56,'outputFields input',[0,56,3,0],[(H,'if len[0] == 0 {','if false {')],True,note='Accept leading zero in long-form length')
add('LongShortSize','rlp_header_decode',[0xb8,1,0x80],'outputFields input',[0,1,2,0],[(H,'if payload_length < 56 {','if false {')],True,note='Accept short payload encoded using long form')
add('PayloadBounds','rlp_header_decode',[0x82,0x80],'outputFields input',[0,2,1,0],[(H,'if buf.remaining() < payload_length {','if false {')],True,note='Remove payload-versus-buffer bounds check')
add('LengthWrap','rlp_header_decode',[0xb9,1,56]+[0]*56,'outputFields input',[0,56,3,0],[(H,'usize::try_from(len).map_err(|_| Error::Custom("Input too big"))?','(len as u8) as usize')],True,note='Truncate decoded length to u8, wrapping 312 to 56')
add('HeaderListFlag','rlp_header_decode',[0xc0],'outputFields input',[0,0,1,0],[(L,'header.list as u64,','0,')],True,note='Lose list/string discriminator in ABI record')
add('HeaderConsumed','rlp_header_decode',[0x80],'outputFields input',[0,0,2,0],[(L,'(len - slice.len()) as u64,','(len - slice.len() + 1) as u64,')],True,note='Header consumed count off by one')
add('WrongError','rlp_header_decode',[0xb9,0,56],'outputFields input',[0,0,0,4],[(L,'Error::LeadingZero => 3,','Error::LeadingZero => 4,')],True,note='Classify leading-zero length as noncanonical size')
add('HeaderBoundary','rlp_header_decode',[0xb8,56]+[0]*56,'outputFields input',[0,0,0,4],[(H,'if payload_length < 56 {','if payload_length <= 56 {')],True,note='Reject valid long-form size at 56-byte boundary')
add('IntegerLeadingZero','rlp_decode_u64',[0x82,0,1],'scalarFields (decodeU64 input)',[1,0,3,0],[(D,'} else if first == 0 {','} else if false {')],note='Integer fast path accepts a multi-byte leading zero')
add('IntegerSingleByte','rlp_decode_u64',[0x81,1],'scalarFields (decodeU64 input)',[1,0,2,0],[(D,'if first < EMPTY_STRING_CODE {','if false {')],note='Integer fast path accepts a noncanonical explicit low byte')
add('IntegerZero','rlp_decode_u64',[0],'scalarFields (decodeU64 input)',[0,0,1,0],[(D,'if b == 0 {','if false {')],note='Accept literal 00 as integer zero instead of requiring 80')
add('IntegerOverflow','rlp_decode_u64',[0x89,1]+[0]*8,'scalarFields (decodeU64 input)',[0,1,10,0],[(L,'scalar_decoder!(rlp_decode_u64, u64, false, 5);','scalar_decoder!(rlp_decode_u64, u128, false, 5);')],note='Use wrong integer width, accepting a nine-byte u64')
add('IntegerEndian','rlp_decode_u64',[0x88,1,2,3,4,5,6,7,8],'scalarFields (decodeU64 input)',[0x0807060504030201,0,9,0],[(D,'<$t>::from_be_bytes(word) >>','<$t>::from_le_bytes(word) >>')],note='Load integer fast path with host little-endian order')
add('ExactTrailingArray','rlp_decode_exact_array32',[0xa0]+[1]*32+[0],'arrayFields (decodeExactArray32 input)',None,[(L,'array_decoder!(rlp_decode_exact_array32, 32, true);','array_decoder!(rlp_decode_exact_array32, 32, false);')],record='arrayRecord ((List.replicate 32 1), 33, 0)',note='Exact array decoder accidentally uses prefix-decoding mode')
add('ListAsString','rlp_header_decode_bytes_string',[0xc0],'sliceFields (decodeBytesString input)',[1,0,1,0],[(L,'decode_payload(buf, len, out, false)','decode_payload(buf, len, out, true)')],note='String-payload export calls list decoder')
add('StringAsList','rlp_header_decode_bytes_list',[0x80],'sliceFields (decodeBytesList input)',[1,0,1,0],[(L,'decode_payload(buf, len, out, true)','decode_payload(buf, len, out, false)')],note='List-payload export calls string decoder')
add('PayloadConsumed','rlp_header_decode_bytes_string',[0x81,0x80],'sliceFields (decodeBytesString input)',[1,1,1,0],[(L,'consumed: (len - slice.len()) as u64,','consumed: (len - slice.len() - value.len()) as u64,')],note='Payload decoder reports only header bytes as consumed')
add('EncodeZero','rlp_encode_u64',[],'encodeInto (encodeU64 0) initial',None,[(E,'out.put_u8(EMPTY_STRING_CODE);','out.put_u8(0);')],args='[(.x0, 0), (.x1, 0x40000), (.x2, 3)]',record='[0, 0xa5, 0xa5]',note='Integer encoder emits literal 00 for zero')
add('EncodeNonminimal','rlp_header_encode',[],'encodeInto (encodeHeader ⟨false, 55⟩) initial',None,[(H,'if self.payload_length < 56 {','if self.payload_length < 55 {')],args='[(.x0, 0), (.x1, 55), (.x2, 0x40000), (.x3, 3)]',record='[0xb8, 55, 0xa5]',note='Encoder uses long header for 55-byte payload')
# Scope return-count edit to header encoder, avoiding unrelated wrappers.
old='header.encode(&mut slice);\n        cap - slice.len()';new='header.encode(&mut slice);\n        cap - slice.len() + 1'
add('EncodeMiscount','rlp_header_encode',[],'encodeInto (encodeHeader ⟨false, 0⟩) initial',None,[(L,old,new)],args='[(.x0, 0), (.x1, 0), (.x2, 0x40000), (.x3, 3)]',record='[0x80, 0xa5, 0xa5]',note='Header encoder returns one too many bytes written')
add('EncodeListFlag','rlp_header_encode',[],'encodeInto (encodeHeader ⟨true, 0⟩) initial',None,[(L,'list: list != 0,','list: false,')],args='[(.x0, 1), (.x1, 0), (.x2, 0x40000), (.x3, 3)]',record='[0x80, 0xa5, 0xa5]',note='Header encoder ignores requested list flag')
for c in cases:
 n=c['name']; root=W/n; crate=root/'Implementation'; (crate/'src').mkdir(parents=True,exist_ok=True)
 shutil.copytree(U,root/'alloy-rlp',ignore=shutil.ignore_patterns('.git','target'),dirs_exist_ok=True)
 for f in ['Cargo.toml','Cargo.lock','rust-toolchain.toml']:
  shutil.copyfile(P/'mutation-campaign/mutants/Erigon/Implementation'/f,crate/f)
 (crate/'src/lib.rs').write_text(lib)
 # The inactive modules must still be present for rustc source discovery.
 for src in (P/'Implementation/src').glob('*.rs'):
  if src.name!='lib.rs':shutil.copyfile(src,crate/'src'/src.name)
 diffs=[]
 for f,old,new in c['edits']:
  path=root/f; s=path.read_text();assert old in s,(n,f,old)
  t=s.replace(old,new,1);path.write_text(t)
  diffs.extend(difflib.unified_diff(s.splitlines(True),t.splitlines(True),fromfile='a/'+f,tofile='b/'+f,n=0))
 (P/'mutation-campaign/mutants2'/f'{n}.patch').write_text(''.join(diffs))
 out=P/'Mutants'/n;out.mkdir(exist_ok=True)
 cfg=f'''crate_dir = {json.dumps(os.path.relpath(crate,out))}
crates = ["alloy-rlp-verified"]
'''+('rustflags = ["--cfg", "header_only"]\n' if c['header'] else '')+f'''target = "aarch64-unknown-linux-musl"
obj_name = "{n[0].lower()+n[1:]}"
obj_file = "Generated/{n}Obj.lean"
namespace_prefix = "CaseStudies.AlloyRlp.Mutants.{n}"
hashed_inputs = ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "src/lib.rs", "../alloy-rlp/crates/rlp/src/header.rs", "../alloy-rlp/crates/rlp/src/decode.rs", "../alloy-rlp/crates/rlp/src/encode.rs"]
title = "Mutation: {c['note']}"

[placed]
placed_only = true
exports = ["{c['fn']}"]
'''
 if n == 'EncodeNonminimal':
  shutil.copyfile(P/'Implementation/build-memory.sh', crate/'build-memory.sh')
  cfg = cfg.replace('target = ', 'build_script = "build-memory.sh"\nc_objects = ["build/musl_memcpy.o"]\ntarget = ', 1)
  cfg = cfg.replace('"src/lib.rs",', '"src/lib.rs", "build-memory.sh",')
 (out/'translation.toml').write_text(cfg)
(W/'cases.json').write_text(json.dumps(cases,indent=2))
fixtures.generate(P, W)
vec.generate(P, W, U)
progress_path = W/'mutants2.json'
progress = json.loads(progress_path.read_text()) if progress_path.exists() else {}
for c in cases:
 progress.setdefault(c['name'], {'mutant':'open', 'input_hex':bytes(c['input']).hex(), 'note':c['note']})
progress.setdefault('VecGrowthLoss', {'mutant':'open', 'input_hex':'c101', 'note':'At full capacity, pop an old element instead of growing the Vec; old=[7], capacity=1'})
progress_path.write_text(json.dumps(progress,indent=2)+'\n')
(P/'mutation-campaign/mutants2/work-root.txt').write_text(os.path.relpath(W,P)+'\n')
print(f'Prepared {len(cases)+1} mutants in {W}')
