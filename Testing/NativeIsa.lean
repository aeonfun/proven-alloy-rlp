module

import Arm64.Testing.Harness.Serve

/-!
Native hardware differential-test adapter. This executable reuses the engine's
framed oracle server, which decodes instruction bytes and calls `Arm64.execInst`.
It adds a census mode for the exact instruction words embedded by AlloyRlp's
generated placed objects.
-/

open Arm64 Testing.Harness

/-- Command 6 adds one exclusive-failure oracle bit before each ordinary TestInput.
The existing protocol has no way to initialize `State.exclFails`. An isolated
native STXR has no preceding reservation, so its model prestate uses `[true]`.
Each response prepends the actual ExecStatus (length-prefixed UTF-8), and includes
the architectural poststate even for a halt/exception. This allows inspecting
BRK and the syscall boundary without the standard server's SVC short circuit.
Framing, input decoding, and poststate serialization are reused unchanged.
-/
def nativeServe : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  while true do
    let some hdr ← readExact stdin 4 | break
    let some payload ← readExact stdin (readU32LE hdr 0).toNat | break
    if payload.isEmpty || payload[0]! == 0 then break
    if payload[0]! != 6 || payload.size < 5 then
      throw (IO.userError "expected native batch command 6")
    let count := (readU32LE payload 1).toNat
    let mut off := 5
    let mut out := pushU32LE ByteArray.empty count.toUInt32
    for _ in [0:count] do
      let fail := payload[off]! != 0
      off := off + 1
      let some (sess, nextOff) := decodeTestInput payload off
        | throw (IO.userError "truncated native TestInput")
      off := nextOff
      let st := { sess.state with exclFails := [fail] }
      let word := st.mem.read32 st.pc
      match decode word with
      | none =>
        out := pushU32LE out 0
        out := pushOutcome out (.unmodeled st.pc.toNat.toUInt64 word.toNat.toUInt32)
      | some inst =>
        let sf := Arm64.execInst inst st
        let status := (repr sf.status).pretty.toUTF8
        out := pushU32LE out status.size.toUInt32 ++ status
        out := pushOutcome out (.ok sf sess.fpcr sf.fpsr.toNat.toUInt64 sess.watch 1)
    unless off == payload.size do
      throw (IO.userError "trailing native TestInput bytes")
    writeFrame stdout out
  return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--serve"] => serveLoop
  | ["--native-serve"] => nativeServe
  | ["--census", path] =>
    let bytes ← IO.FS.readBinFile path
    for i in [0:bytes.size / 4] do
      let w := BitVec.ofNat 32 (readU32LE bytes (i * 4)).toNat
      let decoded := (repr (decode w)).pretty.replace "\n" " "
      IO.println s!"{w.toNat}\t{decoded}"
    return 0
  | _ =>
    IO.eprintln "usage: alloy_native_isa --serve | --native-serve | --census WORDS.bin"
    return 1
