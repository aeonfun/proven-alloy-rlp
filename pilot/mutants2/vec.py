from pathlib import Path
import shutil, re, difflib, json, os

def generate(P, W, U):
    n='VecGrowthLoss';d=W/n;crate=d/'Implementation';(crate/'src').mkdir(parents=True,exist_ok=True)
    shutil.copytree(U,d/'alloy-rlp',ignore=shutil.ignore_patterns('.git','target'),dirs_exist_ok=True)
    for f in ['Cargo.toml','Cargo.lock','rust-toolchain.toml']:shutil.copyfile(P/'pilot/mutants/Erigon/Implementation'/f,crate/f)
    # Same append ABI and function source, without unrelated System allocator exports.
    heap=(P/'Implementation/src/tier_b.rs').read_text();heap=re.search(r'#\[repr\(C\)\]\n#\[derive\(Debug, Default, PartialEq, Eq\)\]\npub struct HeapOut \{.*?\n\}',heap,re.S).group()
    (crate/'src/lib.rs').write_text('#![no_std]\nextern crate alloc as std;\npub mod tier_b {\n'+heap+'\n}\npub mod tier_c_heap;\n')
    shutil.copyfile(P/'Implementation/src/tier_c_heap.rs',crate/'src/tier_c_heap.rs')
    f=d/'alloy-rlp/crates/rlp/src/decode.rs';s=f.read_text();t=s.replace('        out.push(T::decode(&mut payload)?);','        if out.len() == out.capacity() { out.pop(); }\n        out.push(T::decode(&mut payload)?);',1);assert t!=s;f.write_text(t)
    (P/'pilot/mutants2/VecGrowthLoss.patch').write_text(''.join(difflib.unified_diff(s.splitlines(True),t.splitlines(True),fromfile='a/alloy-rlp/crates/rlp/src/decode.rs',tofile='b/alloy-rlp/crates/rlp/src/decode.rs',n=0)))
    out=P/'Mutants'/n;out.mkdir(exist_ok=True)
    config = f'''crate_dir = "{os.path.relpath(crate,out)}"
    crates = ["alloy-rlp-verified"]
    target = "aarch64-unknown-linux-musl"
    obj_name = "vecGrowthLoss"
    obj_file = "Generated/VecGrowthLossObj.lean"
    namespace_prefix = "CaseStudies.AlloyRlp.Mutants.VecGrowthLoss"
    hashed_inputs = ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "src/lib.rs", "src/tier_c_heap.rs", "../alloy-rlp/crates/rlp/src/decode.rs", "../alloy-rlp/crates/rlp/src/header.rs"]
    title = "Mutation: pop old element to avoid growth at full Vec capacity"

    [placed]
    placed_only = true
    exports = ["rlp_decode_append_u64"]
    '''
    (out/'translation.toml').write_text('\n'.join(line.strip() for line in config.splitlines()).rstrip()+'\n')
    (crate/'tests').mkdir(exist_ok=True)
    (crate/'tests/mutant.rs').write_text('''use alloy_rlp_verified::{tier_b::HeapOut, tier_c_heap::rlp_decode_append_u64};
    #[test]
    fn loses_old_element_at_growth_boundary() {
        let mut old = Vec::with_capacity(1);
        old.push(7u64);
        assert_eq!(old.capacity(), 1);
        let mut old = core::mem::ManuallyDrop::new(old);
        let mut state = HeapOut { data: old.as_mut_ptr().cast(), length: 1, capacity: 1, consumed: 0, error: 0 };
        let input = [0xc1, 1];
        assert_eq!(unsafe { rlp_decode_append_u64(input.as_ptr(), input.len(), &mut state) }, 0);
        let result = unsafe { Vec::from_raw_parts(state.data.cast::<u64>(), state.length, state.capacity) };
        assert_eq!(result, [1]);
        assert_eq!(state.capacity, 1);
        assert_eq!(state.consumed, 2);
    }
    #[test]
    fn spare_capacity_keeps_existing_element() {
        let mut old = Vec::with_capacity(4);
        old.push(7u64);
        let capacity = old.capacity();
        let mut old = core::mem::ManuallyDrop::new(old);
        let mut state = HeapOut { data: old.as_mut_ptr().cast(), length: 1, capacity, consumed: 0, error: 0 };
        let input = [0xc1, 1];
        assert_eq!(unsafe { rlp_decode_append_u64(input.as_ptr(), input.len(), &mut state) }, 0);
        let result = unsafe { Vec::from_raw_parts(state.data.cast::<u64>(), state.length, state.capacity) };
        assert_eq!(result, [7, 1]);
    }
    ''')
