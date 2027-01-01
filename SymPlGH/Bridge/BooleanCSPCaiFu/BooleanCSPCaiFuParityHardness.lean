module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenFourthRootDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma43AffinePhaseMerge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46QuaternaryHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma45ChartReselection
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDouble

/-!
# Parity hardness in Cai–Fu Theorem 4.9

The induction reduces the remaining fourth-root charts by an adjacent
dependent parity merge. At the minimum arity, the paid ternary and
quaternary terminals handle the full even support.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsCFGWBinaryAffine binaryWordBits)

/-- An even-support chart with a positive number of ports has at least one dependent port. -/
theorem caiFuActualEvenChart_dimension_lt_arity (P : Presentation 2) (m : ℕ) (positive : 0 < m)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0) :
    chart.dimension < m := by
  classical
  have le : chart.dimension ≤ m := by
    have cardinal : Fintype.card (Fin chart.dimension) ≤ Fintype.card (Fin m) :=
      Fintype.card_le_of_injective chart.ports chart.ports.injective
    simpa only [Fintype.card_fin] using cardinal
  by_contra! same
  have width := le_antisymm le same
  have injective : Function.Injective chart.lift := by
    intro x y equal
    funext i
    have atPort := congrFun equal (chart.ports i)
    rwa [chart.selected, chart.selected] at atPort
  have surjective : Function.Surjective chart.lift :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective, by
      change Fintype.card (Fin chart.dimension → ZMod 2) = Fintype.card (Fin m → ZMod 2)
      rw [width]⟩).2
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let oddWord : Fin (k + 1) → Fin 2 := Fin.cons 1 (fun _ : Fin k => 0)
  have odd : booleanHammingWeight oddWord % 2 ≠ 0 := by
    simp [booleanHammingWeight, oddWord, Fin.sum_univ_succ]
  have supported := (chart.support_iff oddWord).mpr (surjective (binaryWordBits oddWord))
  exact ((map_ne_zero (presentationComplexEmbedding P)).mp supported) (even oddWord odd)

/-- A chart with extra ports admits an adjacent pair of dependent ports
in a reselected chart. The cut maps the pair to positions zero and one. -/
theorem CaiFuSmallFourthRootSource.exists_compressionCut
    {P : Presentation 2} (input : CaiFuSmallFourthRootSource P)
    (larger : input.chart.dimension + 1 < input.n + 2) :
    ∃ (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P input.table))
      (cut : Fin (input.n + 2)),
      ∀ i, finCycle cut (chart.ports i) ≠ 0 ∧ finCycle cut (chart.ports i) ≠ 1 := by
  let f := caiFuComplexBoundarySignature P input.table
  let emb := presentationComplexEmbedding P
  let _ : NeZero f.arity := ⟨by change input.n + 2 ≠ 0; omega⟩
  have nonconstant (slot : Fin f.arity) :
      ∃ x y, f.table x ≠ 0 ∧ f.table y ≠ 0 ∧ x slot ≠ y slot := by
    obtain ⟨word, nonzero, one⟩ := input.nonconstant slot
    refine ⟨(fun _ => 0), word, (map_ne_zero emb).mpr input.vacuum, (map_ne_zero emb).mpr nonzero, ?_⟩
    change (0 : Fin 2) ≠ word slot
    rw [one]
    decide
  have cutChart :
      ∃ (chart : BinaryAffineCoordinateChart f) (cut : Fin f.arity),
        ∀ i, finCycle cut (chart.ports i) ≠ 0 ∧ finCycle cut (chart.ports i) ≠ 1 := by
    rcases input.dimension with two | three
    · have width : 4 ≤ f.arity := by change 4 ≤ input.n + 2; omega
      obtain ⟨chart, _, cut, survives⟩ := input.chart.exists_adjacentPairCut two width nonconstant
      exact ⟨chart, cut, survives⟩
    · have width : 5 ≤ f.arity := by change 5 ≤ input.n + 2; omega
      obtain ⟨chart, _, cut, survives⟩ := input.chart.exists_rankThreeCut three width nonconstant
      exact ⟨chart, cut, survives⟩
  exact cutChart

private theorem caiFuSmallFourthRootSource.reduce
    (P : Presentation 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue ![bit] = if bit = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (input : CaiFuSmallFourthRootSource P) :
    CaiFuStructuredPlanarHard P ∨
      ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (input.n + 1) => false),
        (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) ∧
        ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child) := by
  have dimensionBelow := caiFuActualEvenChart_dimension_lt_arity P (input.n + 2) (by omega)
    input.table input.chart input.even
  by_cases larger : input.chart.dimension + 1 < input.n + 2
  · obtain ⟨chart, cut, survives⟩ := input.exists_compressionCut larger
    have child := caiFuActualAdjacentDependentMerge_nonaffineEven P input.n input.positive cut
      input.table eqFour wire parity copyValue wireValue parityValue input.affineSupport chart
      survives input.nonaffine input.even
    exact Or.inr ⟨_, child.2, child.1⟩
  · left
    rcases input with ⟨n, positive, source, vacuum, roots, even, outside,
      affineSupport, chart, dimension, nonconstant, sections⟩
    change chart.dimension < n + 2 at dimensionBelow
    change ¬ chart.dimension + 1 < n + 2 at larger
    rcases dimension with two | three
    · have arity : n = 1 := by omega
      subst n
      exact caiFuEvenTernary_structuredHard_of_twoFree P source chart two roots even outside
        eqFour wire pin parity copyValue wireValue pinValue parityValue
    · have arity : n = 2 := by omega
      subst n
      exact caiFuEvenQuaternary_structuredHard_of_threeFree P source chart three roots even sections outside
        eqFour wire pin parity copyValue wireValue pinValue parityValue

/-- Original-field structured hardness from any actual nonaffine even
signature and the stated unit copy and parity gates. -/
theorem caiFuEven_structuredHard (P : Presentation 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue ![bit] = if bit = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    CaiFuStructuredPlanarHard P := by
  let Q := caiFuLowParityPresentation P
  let eqQ := eqFour.toCaiFuLowParity P
  let wireQ := wire.toCaiFuLowParity P
  let pinQ := pin.toCaiFuLowParity P
  let parityQ := parity.toCaiFuLowParity P
  let resources := caiFuActualLowParityResources eqFour wire pin parity copyValue wireValue pinValue parityValue
  have hard : CaiFuStructuredPlanarHard Q := caiFuEven_structuredHard_of_smallFourthRootReduction Q
    (caiFuLowParityZeroPin P) (caiFuLowParityBinaryGate P) (caiFuLowParityTernaryGate P)
    eqQ wireQ pinQ parityQ copyValue wireValue pinValue parityValue
    (caiFuSmallFourthRootSource.reduce Q eqQ wireQ pinQ parityQ copyValue wireValue pinValue parityValue)
    m (source.toCaiFuLowParity P) even nonaffine
  exact hard.of_finite_query (caiFuActualLowParityStructuredFiniteQuery P resources)


/-- The hard direction of Cai–Fu Theorem 4.9 for a supplied actual
nonaffine signature of either parity, with the actual copy and
parity resources in the original palette. -/
theorem caiFuParity_structuredHard (P : Presentation 2)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ bit : Fin 2, pin.sourceValue ![bit] = if bit = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (nonaffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    CaiFuStructuredPlanarHard P := by
  obtain ⟨child, evenChild, outsideChild⟩ :=
    caiFuActualParityDouble_nonaffineEven P m source parityClass supported nonaffine
  exact caiFuEven_structuredHard P eqFour wire pin parity copyValue wireValue pinValue parityValue
    (m + m) child evenChild outsideChild

end SymPlGH.Bridge
