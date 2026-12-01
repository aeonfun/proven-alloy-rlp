module

/- Kernel recheck of the complete vector compositions with proved tight
allocation leaves. Only terminal growth indices lose alignment slack; normal
mapped-delta accounting is unchanged. addDecl checks every translated type
and proof term. The good trace is later transported to the standard handler. -/
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedCalls
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendExecution
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendExecution

import all Arm64.Trusted.ISA.Syntax
import all Arm64.Trusted.ISA.Decode
import all Arm64.Trusted.ISA.Memory
import all Arm64.Trusted.ISA.State
import all Arm64.Trusted.ISA.Float
import all Arm64.Trusted.ISA.Eval
import all Arm64.Trusted.Syscalls.Include.Errno
import all Arm64.Trusted.Syscalls.Include.Uapi
import all Arm64.Trusted.Syscalls.Common
import all Arm64.Trusted.Syscalls.Fs.ReadWrite
import all Arm64.Trusted.Syscalls.Fs.ReadWritev
import all Arm64.Trusted.Syscalls.Kernel.Exit
import all Arm64.Trusted.Syscalls.Stdio
import all Arm64.Trusted.Syscalls.Fs.Open
import all Arm64.Trusted.Syscalls.Fs.Stat
import all Arm64.Trusted.Syscalls.Fs.Fcntl
import all Arm64.Trusted.Syscalls.Fs.Ioctl
import all Arm64.Trusted.Syscalls.FileIo
import all Arm64.Trusted.Syscalls.Fs.Select
import all Arm64.Trusted.Syscalls.Poll
import all Arm64.Trusted.Syscalls.Mm.Mmap
import all Arm64.Trusted.Syscalls.Mm.Mprotect
import all Arm64.Trusted.Syscalls.Mm.Mremap
import all Arm64.Trusted.Syscalls.Mm.Madvise
import all Arm64.Trusted.Syscalls.Alloc
import all Arm64.Trusted.Syscalls.Kernel.Signal
import all Arm64.Trusted.Syscalls.Signals
import all Arm64.Trusted.Syscalls.Kernel.Time
import all Arm64.Trusted.Syscalls.Time
import all Arm64.Trusted.Syscalls.Drivers.Random
import all Arm64.Trusted.Syscalls.Random
import all Arm64.Trusted.Syscalls.Kernel.Sys
import all Arm64.Trusted.Syscalls.Misc
import all Arm64.Trusted.Syscalls
import all Arm64.Trusted.ISA.Semantics
import all Arm64.Trusted.Object.Reloc
import all Arm64.Trusted.Object.Placed
import all Arm64.Trusted.Object.Labels
import all Arm64.Trusted.Spec.AsciiNum
import all Arm64.Trusted.Spec.SepLogic
import all Arm64.Trusted.Spec.RustAbi
import all Arm64.Trusted.Spec.RustRuntime
import all Arm64.Trusted.Spec.Hoare
import all Arm64.Trusted.Spec.Placed
import all Arm64.Trusted.Surface.Abi
import all Arm64.Trusted.Surface.CType
import all Arm64.Trusted.Surface.HexCode
import all Arm64.Trusted.Surface.Ascii
import all Arm64.Trusted
import all Arm64.Trusted.Surface.IncludeBytes
import all CaseStudies.AlloyRlp.Generated.AlloyRlpHeaderPlacedObj
import all CaseStudies.AlloyRlp.Spec.Top
import all CaseStudies.AlloyRlp.Spec.Decode
import all CaseStudies.AlloyRlp.Spec.Encode
import all CaseStudies.AlloyRlp.Generated.AlloyRlpPlacedObj
import all CaseStudies.AlloyRlp.Spec.Contracts
import all CaseStudies.AlloyRlp.Spec.Heap
import all CaseStudies.AlloyRlp.Generated.AlloyRlpHeapPlacedObj
import all VerifiedLibraries.Mallocng.Spec.PlacedLib
import all VerifiedLibraries.Mallocng.Spec.Top
import all CaseStudies.AlloyRlp.Spec.HeapContracts
import all Arm64.Trusted.Spec.SepLogicModel
import all ProofLib.SepLogic.Defs
import all ProofLib.SepLogic.Model
import all ProofLib.Hoare.Model
import all ProofLib.Hoare.SubroutineOk
import all ProofLib.SimpAttrs
import all Arm64.Trusted.Process.Types
import all Arm64.Trusted.Process.Assumptions
import all Arm64.Trusted.Process.Loader
import all Arm64.Trusted.Process.Semantics
import all Arm64.Trusted.Surface.FileBytes
import all Arm64.Trusted.Process
import all ProofLib.Exec
import all ProofLib.BV.ArithLemmas
import all ProofLib.BV.ArithAttr
import all ProofLib.BV.ArithCore
import all ProofLib.BV.ArithClassify
import all ProofLib.BV.ArithTranslate
import all ProofLib.BV.Attr
import all ProofLib.BV.Linear
import all ProofLib.BV.BitsAttr
import all ProofLib.BV.Bits
import all ProofLib.BV.Arith
import all ProofLib.ReadWritevFrame
import all ProofLib.Invariant
import all ProofLib.CoreLemmas
import all ProofLib.PrologueFrame
import all ProofLib.ProgramReflection
import all ProofLib.Meta.ToExpr
import all ProofLib.LiteralFetchLint
import all ProofLib.MaxRecDepthDiag
import all ProofLib.SyscallModels
import all ProofLib.Lemmas
import all ProofLib.SepLogic.WP.Defs
import all ProofLib.SepLogic.Frame
import all ProofLib.Simulation
import all ProofLib.Abi.Aapcs
import all ProofLib.Hoare.Loop
import all ProofLib.SepLogic
import all ProofLib.SepLogic.OmegaBounded
import all ProofLib.SepLogic.Solver
import all Arm64.Legacy.Object.LinkedImage
import all Arm64.Legacy.Object.Loader
import all Arm64.Legacy.Spec.Library
import all Arm64.Trusted.Spec.RustHeap
import all Arm64.Trusted.Spec.GlobalAlloc
import all Arm64.Legacy.Spec.Helpers
import all Arm64.Legacy
import all ProofLib.ObjectLoad
import all ProofLib.SepLogic.CondClassify
import all ProofLib.Library
import all ProofLib.Library.Calls
import all ProofLib.BV.ReflectROBDD
import all ProofLib.SepLogic.CodeLookup
import all ProofLib.ProgramReflection.IdxTree
import all ProofLib.RelocDecode
import all ProofLib.VCGen
import all ProofLib.GenDecodes
import all Arm64.Trusted.Process.Placed
import all ProofLib.Placed.Fetch
import all ProofLib.SepLogic.Exists
import all ProofLib.SepLogic.Region
import all ProofLib.SepLogic.Stack
import all ProofLib.SepLogic.Fresh
import all ProofLib.SepLogic.Bytes
import all ProofLib.Hoare.Safety
import all ProofLib.LitNorm
import all ProofLib.BV.WidthNormAttr
import all ProofLib.BV.AddrNormAttr
import all ProofLib.BV.WidthNorm
import all ProofLib.Library.CallInv
import all ProofLib.SepLogic.WP.StateNorm
import all ProofLib.SepLogic.ByteSliceAttr
import all ProofLib.SepLogic.SliceArray
import all ProofLib.SepLogic.ByteRegion
import all ProofLib.SepLogic.WP.Access
import all ProofLib.SepLogic.WP.StepsCore
import all ProofLib.SepLogic.WP.Structural
import all ProofLib.SepLogic.WP.Syscalls
import all ProofLib.SepLogic.WP.StepsSimd
import all ProofLib.SepLogic.WP.StepsSubword
import all ProofLib.SepLogic.WP.ProjGuardAttr
import all ProofLib.SepLogic.WP.TacticCore
import all ProofLib.SepLogic.WP.PairStep
import all ProofLib.SepLogic.WP.StepTactic
import all ProofLib.SepLogic.WP.FrameTransportAttr
import all ProofLib.SepLogic.WP.StateTransport
import all ProofLib.SpecShape
import all ProofLib.SepLogic.FrameInfer
import all ProofLib.SepLogic.WP.ControlTactics
import all ProofLib.SepLogic.WP.FrameAuto
import all ProofLib.Hoare.FnPtr
import all ProofLib.SepLogic.WP
import all ProofLib.Placed.Pair
import all ProofLib.Placed.Interned
import all ProofLib.Placed.CheckText
import all ProofLib.Placed.Check
import all ProofLib.GenPlacedFetches
import all ProofLib.Process.Assumptions
import all ProofLib.Process.ByteArray
import all ProofLib.Process.Core
import all ProofLib.Process.NonFs
import all ProofLib.Process.PureMem
import all ProofLib.Process.FastParse
import all ProofLib.Process.OracleEq
import all ProofLib.Process
import all ProofLib.Placed.Transfer
import all ProofLib.Placed.AdrpLdst
import all ProofLib.SepLogic.WPFrozen
import all ProofLib.Placed.Multi
import all ProofLib.SepLogic.CFG
import all ProofLib.Hoare.Hooks
import all ProofLib.SepLogic.WPp
import all ProofLib.SepLogic.Entry
import all ProofLib.OpcodeExclusion
import all ProofLib.FsTrace
import all ProofLib.SepLogic.WP.StepsProcessLse
import all ProofLib.SepLogic.WP.StepsProcessLlsc
import all ProofLib.SepLogic.WP.StepsProcessSyscalls
import all ProofLib.SepLogic.WP.StepsProcess
import all CaseStudies.AlloyRlp.Proofs.HeapPlaced
import all Arm64.Trusted.Process.Overrides
import all ProofLib.Process.Overrides
import all Arm64.Trusted.Process.OverrideWellBehaved
import all ProofLib.Process.OverrideWellBehaved
import all ProofLib.Abi.Rust
import all ProofLib.Abi
import all ProofLib.SepLogic.Basic
import all ProofLib.Hoare.SafeReaches
import all ProofLib.Hoare.SubroutineHook
import all ProofLib.LibcHooks
import all ProofLib.CType.Attr
import all ProofLib.CType
import all ProofLib.Hoare.LibcHooks
import all ProofLib.Hoare.HookMap
import all ProofLib.Hoare.TraceEq
import all ProofLib.Hoare.WithPure
import all ProofLib.Hoare
import all ProofLib.SepLogic.LoopTactics
import all ProofLib.BV.PolyMul
import all ProofLib.SepLogic.SymWP.InsnSteps
import all ProofLib.SepLogic.SymWP
import all ProofLib.SepLogic.SafeSepWP
import all ProofLib.SpecAudit
import all ProofLib.NonVacuity
import all ProofLib.Disproof.Basic
import all ProofLib.Disproof.StrictHook
import all ProofLib.Disproof.FaultWP
import all ProofLib.Disproof.ModelBuilder
import all ProofLib.Disproof
import all ProofLib.Legacy.CType
import all ProofLib.BV.MaskLemmas
import all ProofLib.BV
import all ProofLib.TrustedClosure
import all ProofLib.Placed.LabelsCheck
import all ProofLib.Placed.LabelsInterned
import all ProofLib.Placed.LabelsCoverage
import all ProofLib.Placed.SharedCode
import all ProofLib.Placed
import all ProofLib.MallocngIface
import all ProofLib.StdStartup.NonVmSteps
import all ProofLib.MallocngBridge
import all CaseStudies.AlloyRlp.Proofs.HeapResources
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all VerifiedLibraries.Mallocng.Proofs.SizeClasses
import all VerifiedLibraries.Mallocng.Spec.Cost
import all VerifiedLibraries.Mallocng.Spec
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all VerifiedLibraries.Mallocng.Proofs.Cost.GroupTable
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.AccountingHelpers
import all VerifiedLibraries.Mallocng.Proofs.Accounting
import all VerifiedLibraries.Mallocng.Proofs.Internal
import all CaseStudies.AlloyRlp.Proofs.HeapPhysical
import all CaseStudies.AlloyRlp.Proofs.HeapExecution
import all VerifiedLibraries.Mallocng.Proofs.PlacedCode
import all VerifiedLibraries.Mallocng.Proofs.MemcpySym
import all VerifiedLibraries.Mallocng.Proofs.MemsetSym
import all VerifiedLibraries.Mallocng.Proofs.PlacedLeavesRuntimeProof
import all ProofLib.SepLogic.WP.SyscallsMmap
import all VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof
import all ProofLib.GenPlacedOddSites
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorMprotect
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorSyscallRet
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorMremap
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorLock
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorShims
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorFreeShim
import all CaseStudies.AlloyRlp.Spec.AllocatorLoading
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorPlacement
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorCode
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorSparse
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorBridgeClosed
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorEntryClosure
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading
import all CaseStudies.AlloyRlp.Spec.AllocatorContract
import all CaseStudies.AlloyRlp.Spec.TierCHeap
import all CaseStudies.AlloyRlp.Generated.AlloyRlpTierCHeapPlacedObj
import all CaseStudies.AlloyRlp.Spec.TierCHeapContracts
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorPlacement
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced
import all CaseStudies.AlloyRlp.Proofs.Placed
import all CaseStudies.AlloyRlp.Proofs.Code
import all CaseStudies.AlloyRlp.Proofs.Empty
import all CaseStudies.AlloyRlp.Proofs.Model
import all CaseStudies.AlloyRlp.Proofs.PayloadModel
import all CaseStudies.AlloyRlp.Proofs.Payload
import all CaseStudies.AlloyRlp.Proofs.PayloadContract
import all CaseStudies.AlloyRlp.Proofs.HeapModel
import all CaseStudies.AlloyRlp.Proofs.ScalarPlaced
import all CaseStudies.AlloyRlp.Proofs.ScalarModel
import all CaseStudies.AlloyRlp.Proofs.U8Slow
import all CaseStudies.AlloyRlp.Proofs.HeapU8Slow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Long
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongFields
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Items
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8SuccessPost
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Grow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8FinishGrow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocShims
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocRequests
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8FinishResume
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Item
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Loop
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Canonical
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Return
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8FreeToLibc
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorCalleeShapes
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorCalls
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendModel
import all CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel
import all CaseStudies.AlloyRlp.Proofs.ArrayModel
import all CaseStudies.AlloyRlp.Proofs.Bool
import all CaseStudies.AlloyRlp.Proofs.U8Model
import all CaseStudies.AlloyRlp.Proofs.U16Model
import all CaseStudies.AlloyRlp.Proofs.U32Model
import all CaseStudies.AlloyRlp.Proofs.U64Model
import all CaseStudies.AlloyRlp.Proofs.U128Model
import all CaseStudies.AlloyRlp.Proofs.Array20Model
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapper
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrow
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorInvoke
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFinishGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowPure
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocPrefix
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFinishReturn
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorResume
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorResume
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorTerminalOom
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendOom
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorFinish
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendDispatch
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendListModel
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendItem
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendBigEndian
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendInteger
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastPrefix
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendIntegerDecode
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastDecode
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendPush
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAdvancePush
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastItem
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildModel
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildShape
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendReturn
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastError
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendErrorShape
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeader
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildPure
import all CaseStudies.AlloyRlp.Proofs.U8Placed
import all CaseStudies.AlloyRlp.Proofs.U16Placed
import all CaseStudies.AlloyRlp.Proofs.U32Placed
import all CaseStudies.AlloyRlp.Proofs.U64Placed
import all CaseStudies.AlloyRlp.Proofs.U64Slow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendSlow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendSlowProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendSlowCall
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildError
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildSuccess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnership
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnedChild
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowCall
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorOwnership
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendTypedGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowPush
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowChild
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnedGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingChild
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowthModel
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildStep
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowthResources
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendChildErrors
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrowCall
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8FallbackItem
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Entry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderShape
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8PurePaths
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCleanup
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8PendingPush
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPush
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorItem
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatedStep
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingLoop
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendContract
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingBudget
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendPayloadLoop
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendEntry
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeader
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongFieldProof
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong2
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong3
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong4
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong5
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong6
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong7
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong8
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongFields
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntryProof
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry1
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry2
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry3
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry4
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry5
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry6
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry7
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry8
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderEntry
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderPureEntry
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendReturnSuccess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreNoAlloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendReturnPayload
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreGrowing
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperPure
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperSegments
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperGrowing
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingPost
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreNoAllocSpec
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderWrapper
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendListWrapper
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendListProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendNoAllocPost
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderContract
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendListContract
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderModel
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongAll
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeaderPure
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendNoAlloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongNoAlloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongCases
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongSix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongSeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongAll
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderOnly
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderErrors
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendEmptyList
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendEmptySuccess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendNoAllocAll
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendExecution


public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableCaller
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableCaller
public import CaseStudies.AlloyRlp.Proofs.TierBMallocOom
import all CaseStudies.AlloyRlp.Proofs.TierBMallocOom
public import CaseStudies.AlloyRlp.Proofs.HeapBytesSparse
import all CaseStudies.AlloyRlp.Proofs.HeapBytesSparse
public import CaseStudies.AlloyRlp.Proofs.HeapStringConcrete
import all CaseStudies.AlloyRlp.Proofs.HeapStringConcrete
public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeContract
import all CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeContract
public import CaseStudies.AlloyRlp.Proofs.HeapEncodeU64
import all CaseStudies.AlloyRlp.Proofs.HeapEncodeU64

import all CaseStudies.AlloyRlp.Proofs.HeapVecU64
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocRequests
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatedStep
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorCleanup
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorFinish
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorGrow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorGrowCall
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorPrefix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorPush
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorResume
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Cleanup
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Concrete
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Entry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FallbackItem
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishResume
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FirstError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullByte
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullItems
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullOne
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullPure
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullSeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullSix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullThree
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullTwo
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Grow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowItem
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowPush
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingLoop
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingReturn
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingSuccess
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowthPure
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderOnly
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderPure
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderSuccess
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64InitialError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64InitialLoop
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64InitialStep
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Inline
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Item
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64ItemError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Items
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Long
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongAll
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntrySeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntrySix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryThree
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryTwo
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongFields
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongSeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongSix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Loop
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LoopCleanup
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LoopReturn
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64OneItem
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadOne
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadSeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadSix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadThree
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadTwo
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PendingPush
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Placed
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Push
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Return
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64ScalarErrors
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64ScalarModel
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Sparse
public import CaseStudies.AlloyRlp.Proofs.TierBVectorCalls
public import CaseStudies.AlloyRlp.Proofs.TierBVectorFree
import all CaseStudies.AlloyRlp.Proofs.TierBVectorCalls
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

public meta section
namespace CaseStudies.AlloyRlp.Proofs.TierBVectorRecheck
open Lean Meta

structure PortState where
  source : Environment
  needed : Std.HashMap Name Bool := {}
  done : Std.HashMap Name Name := {}

abbrev PortM := StateT PortState MetaM

def sourceInfo (n : Name) : PortM ConstantInfo := do
  match (← get).source.find? n with
  | some ci => return ci
  | none => throwError "missing source declaration {n}"

def targetName (n : Name) : Name := `CaseStudies.AlloyRlp.Proofs.TierBVectorRechecked ++ n

def direct (n : Name) : Option Name :=
  if n == ``Arm64.Syscall.standard then some ``appendWritableSvc
  else if n == ``Arm64.execSyscall then some ``appendWritableSvc
  else if n == ``Arm64.evalSvc_standard then some ``appendWritableSvc_eval
  else if n == ``ProofLib.allocMallocng then some ``appendWritableSvc
  else if n == ``ProofLib.evalSvc_allocMallocng then some ``appendWritableSvc_eval
  else if n == ``ProofLib.physPlusRw_alloc then some ``appendWritableSvc_phys
  else if n == ``append_alloc_eq_standard_of_good then some ``appendWritableSvc_standard
  else if n.toString.endsWith ".Arm64.sysc_standard_oracle" then some ``tierBWritableSvc_oracle
  else if n == ``ProofLib.steps_lift_noSyscalls then some ``tierB_steps_lift_noSyscalls
  else if n == ``Arm64.svcKeepsFrozen_standard then some ``appendWritableSvc_keepsFrozen
  else if n == ``CaseStudies.AlloyRlp.AllocatorContract then some ``TierBProvedAllocator
  else if n == ``CaseStudies.AlloyRlp.HeapAllocatorTerminalOom then some ``TierBVectorOom
  else if n == ``HeapU8GrowthOom then some ``TierBVectorGrowthOom
  else if n == ``heapU8GrowthOom_export_exact then some ``tierBVectorGrowthOom_export
  else if n == ``heapAllocatorTerminalOom_prefix then some ``tierBVectorOom_prefix
  else if n == ``heapU8GrowthOom_export_realloc then some ``tierBVectorGrowthOom_export
  else if n == ``heapU8GrowthOom_prefix then some ``tierBVectorGrowthOom_prefix
  else if n == ``heapVecU8_free_cross then some ``tierBVector_free_cross
  else if n == ``heapVecU8_finish_malloc then some ``TierBVectorCalls.heapVecU8_finish_malloc
  else if n == ``heapVecU8_finish_realloc then some ``TierBVectorCalls.heapVecU8_finish_realloc
  else if n == ``heapVecU64_finish_malloc then some ``TierBVectorCalls.heapVecU64_finish_malloc
  else if n == ``heapVecU64_finish_realloc then some ``TierBVectorCalls.heapVecU64_finish_realloc
  else none

def trueRequest (e : Expr) : Expr := Id.run do
  if e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 5 == mkConst ``VerifiedLibraries.Mallocng.MaxAlignedAllocAlign then
    return e.getArg! 4
  if e.isAppOfArity ``Nat.add 2 && e.getArg! 1 == mkConst ``VerifiedLibraries.Mallocng.MaxAlignedAllocAlign then
    return e.getArg! 0
  return e

partial def translate (names : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun e =>
    if e.isAppOfArity ``HeapU8GrowthOom 10 then
      let args := e.getAppArgs
      let args := args.set! 5 (trueRequest args[5]!)
      some (mkAppN (mkConst ``TierBVectorGrowthOom) (args.map (translate names)))
    else if e.isAppOf ``heapU8GrowthOom_prefix && e.getAppNumArgs ≥ 6 then
      let args := e.getAppArgs
      let args := args.set! 5 (trueRequest args[5]!)
      some (mkAppN (mkConst ``tierBVectorGrowthOom_prefix) (args.map (translate names)))
    else match e with
    | .const n us =>
      if let some t := direct n then some (.const t us)
      else if let some t := names[n]? then some (.const t us)
      else none
    | .proj n i v =>
      if let some t := direct n then some (.proj t i (translate names v))
      else if let some t := names[n]? then some (.proj t i (translate names v))
      else none
    | _ => none

partial def needed (n : Name) : PortM Bool := do
  if (direct n).isSome then return true
  let ns := n.toString
  if !(ns.startsWith "CaseStudies." || ns.startsWith "ProofLib." ||
      ns.startsWith "Arm64." || ns.startsWith "_private.CaseStudies." ||
      ns.startsWith "_private.ProofLib.") then return false
  if !(← getEnv).contains n then return true
  if let some yes := (← get).needed[n]? then return yes
  modify fun st => {st with needed := st.needed.insert n false}
  let ci ← sourceInfo n
  if n.toString.startsWith "Arm64." || n.toString.startsWith "_private.ProofLib.Invariant." then
    match ci with
    | .thmInfo _ => pure ()
    | _ => return false
  let deps := match ci with
    | .thmInfo _ => ci.type.getUsedConstants
    | _ => ci.type.getUsedConstants ++ (ci.value?.getD (.sort .zero)).getUsedConstants
  for d in deps do
    if ← needed d then
      modify fun st => {st with needed := st.needed.insert n true}
      return true
  return false

partial def ensure (n : Name) : PortM Name := do
  if let some target := direct n then return target
  if let some target := (← get).done[n]? then return target
  let isNeeded ← needed n
  if !isNeeded then return n
  let ci ← sourceInfo n
  match ci with
  | .ctorInfo v =>
    let _ ← ensure v.induct
    return targetName n
  | .recInfo v =>
    let _ ← ensure (v.all.head!)
    return targetName n
  | .inductInfo v =>
    for ind in v.all do
      modify fun st => {st with done := st.done.insert ind (targetName ind)}
      let .inductInfo iv ← sourceInfo ind | throwError "expected inductive"
      for ctor in iv.ctors do
        modify fun st => {st with done := st.done.insert ctor (targetName ctor)}
    let mut types := []
    for ind in v.all do
      let .inductInfo iv ← sourceInfo ind | throwError "expected inductive"
      for d in iv.type.getUsedConstants do
        let _ ← ensure d
      let mut ctors := []
      for ctor in iv.ctors do
        let .ctorInfo cv ← sourceInfo ctor | throwError "expected constructor"
        for d in cv.type.getUsedConstants do
          let _ ← ensure d
        ctors := ctors ++ [{name := targetName ctor, type := translate (← get).done cv.type}]
      types := types ++ [{name := targetName ind, type := translate (← get).done iv.type, ctors}]
    addDecl (.inductDecl v.levelParams v.numParams types v.isUnsafe)
    return targetName n
  | _ => pure ()
  let target := targetName n
  modify fun st => {st with done := st.done.insert n target}
  let value := (ci.value? true).getD (.sort .zero)
  for d in ci.type.getUsedConstants ++ value.getUsedConstants do
    let _ ← ensure d
  let names := (← get).done
  try
    match ci with
    | .thmInfo v => addDecl (.thmDecl { v with name := target, type := translate names v.type, value := translate names v.value })
    | .defnInfo v => addDecl (.defnDecl { v with name := target, type := translate names v.type, value := translate names v.value })
    | .opaqueInfo v => addDecl (.opaqueDecl { v with name := target, type := translate names v.type, value := translate names v.value })
    | _ => throwError "unsupported changed declaration {n}"
  catch ex =>
    throwError "kernel recheck failed for {n}: {ex.toMessageData}"
  return target

end CaseStudies.AlloyRlp.Proofs.TierBVectorRecheck

open Lean Meta Elab Command in
run_cmd do
  let source ← liftIO <| importModules
    #[{module := `CaseStudies.AlloyRlp.Proofs.HeapVecU64Concrete, importAll := true},
      {module := `CaseStudies.AlloyRlp.Proofs.HeapVecU8Concrete, importAll := true}]
    (← getOptions) (trustLevel := 0) (leakEnv := true)
  liftTermElabM <| withoutExporting do
    let (_, st) ← (do
      for root in [`CaseStudies.AlloyRlp.Proofs.heapVecU8_concrete_placed,
          `CaseStudies.AlloyRlp.Proofs.heapVecU64_concrete_placed,
          `CaseStudies.AlloyRlp.Proofs.heapCallSpec_sparse_concrete_eq] do
        let target ← CaseStudies.AlloyRlp.Proofs.TierBVectorRecheck.ensure root
        logInfo m!"Kernel rechecked vector root {target}").run {source}
    logInfo m!"Kernel rechecked {st.done.size} vector caller declarations"
