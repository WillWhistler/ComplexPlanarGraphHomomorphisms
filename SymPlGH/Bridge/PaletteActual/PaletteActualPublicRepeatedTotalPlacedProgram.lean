module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalTerminalTable
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPlacedProgram
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total source-paid actual placement for a repeated CSP scope

The same public seed and shrinking fold run in both branches. A
source-paid Boolean chooses the fold output at zero distinct width or
the actual terminal route at positive width. The final fixed inverse
placement is common. Both branches retain exact equality with their
earlier checked physical printers.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- One total physical narrow compiler. Both candidate calculations
are standard TM2 programs; the unused positive terminal candidate
sees the certified one-wire dummy table at zero width. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalNarrowProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedScopeInput L)
      (ActualPaletteAnyWidthOperator P.palette)
      (publicRepeatedScopeInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding) := by
  let A := actualPaletteAnyWidthOperatorBitEncoding P.palette
    signatureEncoding
  let seedRoute := publicRepeatedSeedRouteProgram P.palette L
    signatureEncoding R.seed
  let folded := (R.routedAutoCappedFoldProgram
    signatureEncoding).comp seedRoute
  let current := (projectSecond unaryNatBitEncoding A).comp folded
  let terminal := (R.routedTerminalTableProgram
    signatureEncoding).comp
      (current.fanout
        (publicRepeatedTerminalOrDummyTableProgram L))
  let zero := publicRepeatedZeroWidthProgram L
  exact (selectByBool A).comp
    (zero.fanout (current.fanout terminal))

/-- Keep the two routed intermediate runs opaque while selecting the
correct physical output. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalNarrowProgram_run_stage
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L) :
    (R.publicRepeatedTotalNarrowProgram P
      signatureEncoding).run input =
      if (publicRepeatedZeroWidthProgram L).run input then
        ((R.routedAutoCappedFoldProgram signatureEncoding).run
          ((publicRepeatedSeedRouteProgram P.palette L
            signatureEncoding R.seed).run input)).2
      else (R.routedTerminalTableProgram signatureEncoding).run
        (((R.routedAutoCappedFoldProgram signatureEncoding).run
          ((publicRepeatedSeedRouteProgram P.palette L
            signatureEncoding R.seed).run input)).2,
          (publicRepeatedTerminalOrDummyTableProgram L).run input) := by
  rfl

/-- A positive-width total route is exactly the original positive
terminal printer on the same public bytes. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalNarrowProgram_run_positive
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L)
    (hpositive : 0 < input.val.val.1.firstScope.length) :
    (R.publicRepeatedTotalNarrowProgram P
      signatureEncoding).run input =
      (R.publicRepeatedPositiveNarrowProgram P
        signatureEncoding).run ⟨input, hpositive⟩ := by
  have hzero : input.val.val.1.firstScope.length ≠ 0 :=
    Nat.ne_of_gt hpositive
  rw [R.publicRepeatedTotalNarrowProgram_run_stage]
  rw [publicRepeatedZeroWidthProgram_run,
    show decide (input.val.val.1.firstScope.length = 0) = false
      from decide_eq_false hzero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [publicRepeatedTerminalOrDummyTableProgram_run_positive
    L input hpositive]
  rw [← R.routedAutoCappedTerminalProgram_run_stage]
  rfl

/-- At zero first-scope width the total route returns the exact
shrinking-fold output and never uses its dummy terminal candidate. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalNarrowProgram_run_zero
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L)
    (hzero : input.val.val.1.firstScope.length = 0) :
    (R.publicRepeatedTotalNarrowProgram P
      signatureEncoding).run input =
      (R.publicRepeatedZeroNarrowProgram P
        signatureEncoding).run ⟨input, hzero⟩ := by
  rw [R.publicRepeatedTotalNarrowProgram_run_stage]
  rw [publicRepeatedZeroWidthProgram_run, hzero]
  rfl

/-- Place the selected narrow physical code on the public global
cable using the fixed reciprocal crossing resource. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalPlacedProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedScopeInput L)
      (ActualPaletteAnyWidthOperator P.palette)
      (publicRepeatedScopeInputBitEncoding L)
      (actualPaletteAnyWidthOperatorBitEncoding P.palette
        signatureEncoding) :=
  (publicFixedInversePlacementWriter P.palette signatureEncoding
    R.crossing R.inverseCrossing
    R.crossing.val.itemCount R.inverseCrossing.val.itemCount).comp
      ((publicRepeatedRouteInputProgram L).fanout
        (R.publicRepeatedTotalNarrowProgram P signatureEncoding))

/-- At positive distinct width, the total placement program prints the positive-width placement. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlacedProgram_run_positive
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L)
    (hpositive : 0 < input.val.val.1.firstScope.length) :
    (R.publicRepeatedTotalPlacedProgram P
      signatureEncoding).run input =
      (R.publicRepeatedPositivePlacedProgram P
        signatureEncoding).run ⟨input, hpositive⟩ := by
  change (publicFixedInversePlacementWriter P.palette
    signatureEncoding R.crossing R.inverseCrossing
    R.crossing.val.itemCount R.inverseCrossing.val.itemCount).run
      (input.val, (R.publicRepeatedTotalNarrowProgram P
        signatureEncoding).run input) = _
  rw [R.publicRepeatedTotalNarrowProgram_run_positive
    P signatureEncoding input hpositive]
  rfl

/-- At zero distinct width, the total placement program prints the zero-width placement. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlacedProgram_run_zero
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L)
    (hzero : input.val.val.1.firstScope.length = 0) :
    (R.publicRepeatedTotalPlacedProgram P
      signatureEncoding).run input =
      (R.publicRepeatedZeroPlacedProgram P
        signatureEncoding).run ⟨input, hzero⟩ := by
  change (publicFixedInversePlacementWriter P.palette
    signatureEncoding R.crossing R.inverseCrossing
    R.crossing.val.itemCount R.inverseCrossing.val.itemCount).run
      (input.val, (R.publicRepeatedTotalNarrowProgram P
        signatureEncoding).run input) = _
  rw [R.publicRepeatedTotalNarrowProgram_run_zero
    P signatureEncoding input hzero]
  rfl

end SymPlGH.Bridge
