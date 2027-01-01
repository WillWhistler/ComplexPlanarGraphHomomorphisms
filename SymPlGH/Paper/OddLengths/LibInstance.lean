module

public import SymPlGH.Paper.OddLengths.SheetSupply

/-!
# The chain over the lengths at the library's lengths

At the lengths of the library (`libLengths`: `loopLen`, `ruleLen`, `ruleCL`, `inStrLen`, `inCL`) the integers of
the chain over the lengths that do not involve the realized sizes are the library's integers (`lib_oddWL`,
`lib_oddD0L`, `lib_detE0L`, `lib_oddCSizeL`, …). The realized sizes of the chain are those printed in Table
45.bounds, which are sharper than the library's; the library's Theorem 44.4 is `sortedOdd_soundComplete_lib`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Loops.Cut

theorem lib_wrapLenL : Loops.Cut.wrapLenL libLengths = Loops.Cut.wrapLen := by
  delta Loops.Cut.wrapLenL Loops.Cut.wrapLen
  rfl

theorem lib_oddWoL : Loops.Cut.oddWoL libLengths = Loops.Cut.oddWo := by
  delta Loops.Cut.oddWoL Loops.Cut.oddWo
  rfl

theorem lib_oddWL : Loops.Cut.oddWL libLengths = Loops.Cut.oddW := by
  delta Loops.Cut.oddWL Loops.Cut.oddW
  rfl

theorem lib_ansD0L : Loops.Cut.ansD0L libLengths = Loops.Cut.ansD0 := by
  delta Loops.Cut.ansD0L Loops.Cut.ansD0
  rfl

theorem lib_oddD0L : Loops.Cut.oddD0L libLengths = Loops.Cut.oddD0 := by
  delta Loops.Cut.oddD0L Loops.Cut.oddD0
  rfl

theorem lib_oddD0WL : OddCol.oddD0WL libLengths = OddCol.oddD0W := by
  delta OddCol.oddD0WL OddCol.oddD0W
  rfl

theorem lib_detDFL : OddCol.detDFL libLengths = OddCol.detDF := by
  delta OddCol.detDFL OddCol.detDF
  rfl

theorem lib_detML : OddCol.detML libLengths = OddCol.detM := by
  delta OddCol.detML OddCol.detM
  rfl

theorem lib_detMgL : OddCol.detMgL libLengths = OddCol.detMg := by
  delta OddCol.detMgL OddCol.detMg
  rfl

theorem lib_detD0L : OddCol.detD0L libLengths = OddCol.detD0 := by
  delta OddCol.detD0L OddCol.detD0
  rfl

theorem lib_detE0AtL : OddCol.detE0AtL libLengths = OddCol.detE0At := by
  delta OddCol.detE0AtL OddCol.detE0At
  rfl

theorem lib_detE0L : OddCol.detE0L libLengths = OddCol.detE0 := by
  delta OddCol.detE0L OddCol.detE0
  rfl

theorem lib_detGsNL : OddCol.detGsNL libLengths = OddCol.detGsN := by
  delta OddCol.detGsNL OddCol.detGsN
  rfl

theorem lib_oWL : OddCol.oWL libLengths = OddCol.oW := by
  delta OddCol.oWL OddCol.oW
  rfl

theorem lib_oSL : OddCol.oSL libLengths = OddCol.oS := by
  delta OddCol.oSL OddCol.oS
  rfl

theorem lib_oddQLen₀L : oddQLen₀L libLengths = oddQLen₀ := by
  delta oddQLen₀L oddQLen₀
  rfl

theorem lib_oddQLenL : oddQLenL libLengths = oddQLen := by
  delta oddQLenL oddQLen
  rfl

theorem lib_oddParamsL : oddParamsL libLengths = oddParams := by
  delta oddParamsL oddParams
  rfl

theorem lib_oddSizeL : oddSizeL libLengths = oddSize := by
  delta oddSizeL oddSize
  rfl

theorem lib_oddCntXL : OddCol.oddCntXL libLengths = OddCol.oddCntX := by
  delta OddCol.oddCntXL OddCol.oddCntX
  rfl

theorem lib_oddCntNL : OddCol.oddCntNL libLengths = OddCol.oddCntN := by
  delta OddCol.oddCntNL OddCol.oddCntN
  rfl

theorem lib_oddCSizeL : Graded.oddCSizeL libLengths = Graded.oddCSize := by
  delta Graded.oddCSizeL Graded.oddCSize
  rfl

/-- **The library's Theorem 44.4** (`sortedOdd_soundComplete`): the bounded specification of the sorted odd branch
at the library's integers `oddInts` and bound `oddGB` is sound and complete. The chain over the lengths at
`libLengths` has the sharper sizes of Table 45.bounds, so the library's integers are not its instance. -/
theorem sortedOdd_soundComplete_lib :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => Graded.oddGSpec Graded.oddMoreW Graded.oddMoreW_computable
        (Graded.oddCSize OddCol.oddInts (fun c => OddCol.reqLenLib (OddCol.oddInts c))
          fun c => OddCol.oddGB (OddCol.oddInts c))
        (Graded.oddCSize_computable OddCol.oddInts_computable (OddCol.reqLenLib_computable.comp OddCol.oddInts_computable)
          OddCol.oddGB_oddInts_computable))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => Graded.oddGSpec Graded.oddMoreW Graded.oddMoreW_computable
        (Graded.oddCSize OddCol.oddInts (fun c => OddCol.reqLenLib (OddCol.oddInts c))
          fun c => OddCol.oddGB (OddCol.oddInts c))
        (Graded.oddCSize_computable OddCol.oddInts_computable (OddCol.reqLenLib_computable.comp OddCol.oddInts_computable)
          OddCol.oddGB_oddInts_computable))
      .sortedOdd :=
  SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete

end SymPlGH.Decision.Compile.Bal
