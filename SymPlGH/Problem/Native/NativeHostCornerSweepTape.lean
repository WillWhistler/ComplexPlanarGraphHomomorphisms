module

public import SymPlGH.Problem.Native.NativeCurriedHostCornerSweep
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Write the original fringe visits of a trailing corner

The directed corner visits the first arc from its second end.
Only a leaf of opposite shore inserts a physical inverse
passage. The original named paid cut fixes that passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry
open scoped Matrix

abbrev N_nativeHostCornerSweepTape := natBitEncoding
abbrev B_nativeHostCornerSweepTape := boolBitEncoding
abbrev Entry_nativeHostCornerSweepTape := archivedHostLeafPathBits
abbrev Row_nativeHostCornerSweepTape := listBitEncoding Entry_nativeHostCornerSweepTape
abbrev NativeHostCornerSweepTape.Token := FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit
open NativeHostCornerSweepTape
abbrev NativeHostCornerSweepTape.Tokens := listBitEncoding (layeredHostInstructionBits archivedHostFringeBits)
abbrev Input_nativeHostCornerSweepTape := prodBitEncoding B_nativeHostCornerSweepTape Entry_nativeHostCornerSweepTape

def oppositeCornerPortProgram : Program (Bool × ArchivedHostLeafPath) (List ArchivedHostLeafPath) Input_nativeHostCornerSweepTape Row_nativeHostCornerSweepTape := by
  let corner := projectFirst B_nativeHostCornerSweepTape Entry_nativeHostCornerSweepTape
  let path := projectSecond B_nativeHostCornerSweepTape Entry_nativeHostCornerSweepTape
  let fringe := (projectFirst archivedHostFringeBits (listBitEncoding N_nativeHostCornerSweepTape)).comp path
  let kind := (projectSecond N_nativeHostCornerSweepTape (prodBitEncoding B_nativeHostCornerSweepTape N_nativeHostCornerSweepTape)).comp fringe
  let shore := (projectFirst B_nativeHostCornerSweepTape N_nativeHostCornerSweepTape).comp kind
  let not := (selectByBool B_nativeHostCornerSweepTape).comp (shore.fanout ((constant Input_nativeHostCornerSweepTape B_nativeHostCornerSweepTape false).fanout (constant Input_nativeHostCornerSweepTape B_nativeHostCornerSweepTape true)))
  let opposite := (selectByBool B_nativeHostCornerSweepTape).comp (corner.fanout (not.fanout shore))
  exact (selectByBool Row_nativeHostCornerSweepTape).comp (opposite.fanout
    (((singletonFramedList Entry_nativeHostCornerSweepTape).comp path).fanout (constant Input_nativeHostCornerSweepTape Row_nativeHostCornerSweepTape [])))

/-- Read the actual opposite-shore visits in the order a
trailing corner meets them. Each retained row keeps every
saved strip address along that literal fringe path. -/
def cornerSweepTapeProgram : Program (Bool × List Token) (List ArchivedHostLeafPath)
    (prodBitEncoding B_nativeHostCornerSweepTape Tokens) Row_nativeHostCornerSweepTape := by
  let contour := archivedHostFringePathsProgram.comp (projectSecond B_nativeHostCornerSweepTape Tokens)
  let reader := (retainedWordRow oppositeCornerPortProgram).comp ((projectFirst B_nativeHostCornerSweepTape Tokens).fanout contour)
  exact (reverseFramedList Entry_nativeHostCornerSweepTape).comp ((flattenFramedList Entry_nativeHostCornerSweepTape).comp reader)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

namespace NativeHostFringeAt

variable {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}

end NativeHostFringeAt

end SymPlGH.Record
