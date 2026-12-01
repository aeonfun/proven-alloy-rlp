#!/usr/bin/env python3
"""Mirror a DeepMind mallocng placed-body proof file onto the carried allocator table.

The upstream `VerifiedLibraries/Mallocng/Proofs/Placed*.lean` bodies are stated over the stock
`mallocngLib` table and the `MallocngMultiPlacement` class. The AlloyRlp heap export carries only
part of the allocator, so the same bodies are re-proved over `heapAllocatorCarried` and the
`HeapAllocatorCarriedPlacement` class. This script performs the mechanical part of that port; the
result is expected to elaborate unchanged because the carried fetch/step/relocation lemma families
mirror the upstream ones one-for-one.

Usage: mirror-carried.py <upstream-basename> [<upstream-basename> ...]
"""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UPSTREAM = os.path.normpath(os.path.join(ROOT, "..", "..", "VerifiedLibraries", "Mallocng", "Proofs"))
OUT = os.path.join(ROOT, "Proofs", "Carried")
UP_NS = "VerifiedLibraries.Mallocng.Proofs"
NEW_NS = "CaseStudies.AlloyRlp.Proofs"
CARRIED_IMPORT = "import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols"

# The `nontrivial_free` chain also needs the carried allocator's contracts, which are transcribed by
# hand in `HeapAllocatorCarriedSpecs` (they are statement-level, not proof-level, content).
SPECS_IMPORT = "import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedNontrivialFreeTop"

# Renames applied in order; each is a whole-token substitution.
RENAMES = [
    (r"\bMallocngMultiPlacement\b", "HeapAllocatorCarriedPlacement"),
    (r"\bmaddrs\b", "caddrs"),
    (r"\bmsvc\b", "csvc"),
    (r"\bmmpl\b", "cmpl"),
    (r"\bmbase\b", "cbase"),
    (r"\bBlkBase\b", "CarriedBlkBase"),
    # `MallocngAddrs` also names a `ProofLib` structure; qualify the allocator one.
    (r"(?<![.\w])MallocngAddrs\b", "VerifiedLibraries.Mallocng.MallocngAddrs"),
]


def block_ids(text):
    """Every `<prefix>_b<NN>` block identifier family used by the file."""
    return sorted({m.group(1) for m in re.finditer(r"\b(blk[A-Za-z0-9]*?)_b\d\d", text)})


def mirror(text, base=""):
    stem = re.sub(r"^Placed", "", base)
    body = re.sub(r"(Stage\d+|Proof)$", "", stem)
    body_re = re.escape(body)
    # Route the upstream stage chain at the carried module instead of the upstream modules, but keep
    # every unrelated upstream import: several stages borrow class-free definitions (e.g.
    # `Cs21Preserved` from `PlacedAllocMetaStage1`) from sibling body proofs.
    text = re.sub(
        r"^(public |private |protected )?import VerifiedLibraries\.Mallocng\.Proofs\.Placed" + body_re + r"(Stage\d+|Proof)$",
        lambda m: "%simport %s.Carried.%s%s" % (m.group(1) + " " if m.group(1) else "", NEW_NS, body, m.group(2)),
        text,
        flags=re.M,
    )
    if CARRIED_IMPORT not in text:
        m = re.search(r"^(?:public |private |protected )?import .*$", text, flags=re.M)
        text = text[: m.start()] + CARRIED_IMPORT + "\n" + text[m.start() :]
    # Only the top-level proof needs the carried top-level contract; the stage files define and
    # consume the fuel-indexed one themselves, so importing this there would cycle.
    if SPECS_IMPORT not in text and stem == "NontrivialFreeProof":
        m = re.search(r"^(?:public |private |protected )?import .*$", text, flags=re.M)
        text = text[: m.start()] + SPECS_IMPORT + "\n" + text[m.start() :]
    if CARRIED_IMPORT not in text:
        # Keep the remaining upstream imports (they only supply class-free lemmas) and add ours.
        m = re.search(r"^(?:public |private |protected )?import .*$", text, flags=re.M)
        text = text[: m.start()] + CARRIED_IMPORT + "\n" + text[m.start() :]

    # Per-block generated names: `blkPC_b05` -> `heapCarriedPC5`, `blkPl_b05` -> `heapCarriedPl5`, ...
    for i in range(24):
        tag = str(i)
        src = "b%02d" % i
        for pfx, new in (
            ("blkLib", "heapAllocatorCarriedBlockLib"),
            ("blkPl_rho_", "heapCarriedPlRho"),
            ("blkPl_base_", "heapCarriedPlBase"),
            ("blkPl", "heapCarriedPl"),
            ("blkPlaceable", "heapCarriedPlaceable"),
            ("blkPC0", "heapCarriedPC0"),
            ("blkPC", "heapCarriedPC"),
            ("blkTree", "heapCarriedTree"),
        ):
            text = re.sub(r"\b%s_%s(?!\w)" % (pfx, src), new + tag, text)
        # `gen_block_fetches` names the code/tree equalities differently.
        text = re.sub(r"\bblkCodeEq_%s\b" % src, "heapCarried%s_code_eq" % tag, text)
        text = re.sub(r"\bblkSizeEq_%s\b" % src, "heapCarried%s_tree_size" % tag, text)
        # `heapAllocatorCarriedBlockLib5.text` is not a member notation on a bare application.
        text = text.replace(
            "heapAllocatorCarriedBlockLib%s.text" % tag,
            "(heapAllocatorCarried.blockLib %s).text" % tag,
        )
        text = re.sub(
            r"\bheapAllocatorCarriedBlockLib%s\b" % tag,
            "(heapAllocatorCarried.blockLib %s)" % tag,
            text,
        )

    # Hand-written step theorems in the stage files carry the upstream block prefix too.
    text = re.sub(r"\bblkPC_b(\d\d)_", lambda m: "heapCarriedPC%d_" % int(m.group(1)), text)

    for pat, rep in RENAMES:
        text = re.sub(pat, rep, text)

    text = text.replace("namespace " + UP_NS, "namespace " + NEW_NS)
    text = text.replace("end " + UP_NS, "end " + NEW_NS)

    # `open` the upstream proof namespace so class-free lemmas resolve, plus our own namespace.
    text = re.sub(
        r"^(open [^\n]*\bVerifiedLibraries\.Mallocng\b[^\n]*)$",
        r"\1\nopen %s\nopen %s" % (UP_NS, NEW_NS),
        text,
        flags=re.M,
    )
    return text


def main(argv):
    os.makedirs(OUT, exist_ok=True)
    for base in argv:
        src = os.path.join(UPSTREAM, base + ".lean")
        dst = os.path.join(OUT, re.sub(r"^Placed", "", base) + ".lean")
        with open(src) as f:
            text = f.read()
        with open(dst, "w") as f:
            f.write(mirror(text, base))
        print("mirrored %s -> %s (%d lines)" % (base, os.path.relpath(dst, ROOT), text.count("\n")))


if __name__ == "__main__":
    main(sys.argv[1:])
