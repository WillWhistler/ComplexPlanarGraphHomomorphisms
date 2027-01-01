module

public import SymPlGH.Decision.Primary.CyclicTransfer
public import SymPlGH.Decision.Primary.EasyOdd
public import SymPlGH.Problem.NormalizeNativeBoundary
public import SymPlGH.Decision.Primary.Datum
public import SymPlGH.FiniteType.SortedExactPowers
public import SymPlGH.FiniteType.SheetCriterion

/-!
# The primary bridge: flat neutral tables of the cyclic datum give flat exact tables of the sheet

Theorem 11.1 and Lemma 11.2, read at two distinct row marks (by the open
reductions in both directions this is equivalent to physical finite raw type). A connected
sheet gadget with two row marks of degree divisible by the tag period is, up to a nonzero scalar and
the terminal phases, the product of the odd tensor (torsion ratios by the quadratic check of
Theorem 11.1 and Lemma 11.3) and the tensor of the same graph in the induced palette, which is a neutral table of the
cyclic datum up to a nonzero scalar and a root-of-unity diagonal.

* `primaryBridge`: for any lift with unit gauges numbered by the split and any cyclic presentation
  over any frame of the one-table product palette of its induced palette, flat neutral tables give
  `SortedExactFlat` of the sheet at every degree.
* `primaryBridge_exactFlat`: the form `Sh.ExactFlat (Sh.sheetPeriod sheet)` taken by the even branch.
* `primaryBridge_primaryCyclic`: the instance at the named datum `primaryCyclic`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Primary

open SymPlGH SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.FiniteType
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open scoped Classical

/-- The boundary phase gauge has finite order. -/
theorem isOfFinOrder_boundaryPhaseGauge {F : ExactFieldPresentation} {l r c d n : ℕ}
    (D : TwinPhaseCompletionData F l r c d) (residue : Fin n → Fin D.period)
    (colour : Fin n → Fin l ⊕ Fin r) : IsOfFinOrder (D.boundaryPhaseGauge residue colour) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨D.period, D.period_pos, ?_⟩
  unfold TwinPhaseCompletionData.boundaryPhaseGauge
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  rw [← pow_mul, mul_comm, pow_mul, D.physicalPhase_pow, one_pow]

section Bridge

variable {F : ExactFieldPresentation} {l r q m n : ℕ} {B : Fin l → Fin r → F.K}
  (D : TwinPhaseCompletionData F l r q q) {κ : F.K}
  (factor : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y))
  {A : Matrix (Fin m) (Fin m) F.K} {C : Matrix (Fin n) (Fin n) F.K}
  {row column : Fin q ≃ Fin m × Fin n} {G₀ : Type} [CommGroup G₀] [Fintype G₀]
  {oddRows : Fin m ≃ G₀} {oddColumns : Fin m ≃ (G₀ →* ℂˣ)} {oddPeriod t : ℕ}
  (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
  (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
  (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
    D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
  (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
  (quadraticLeft : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive G₀ =>
    F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t)))
  (quadraticRight : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive (G₀ →* ℂˣ) =>
    F.complexEmbedding (D.normalizedMomentAt true d (column.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t)))
  (L : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation D.normalizedCompletedPalette)
  (number : ∀ side, (L.powered.onShore side).rowNumber = if side then column else row)
  (gauge : ∀ side i, L.gauge side i = 1)
  (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
  (projected : L.projectedBlock = C)
  (H : ProductRootResources L.inducedPalette)
  {frame : FramedProductData (productOneTablePresentation L.inducedPalette L.inducedGrading H)
    (productOneTableResiduePalette L.inducedPalette L.inducedGrading H)}
  {entryPeriod : ℕ} (cyclic : FramedCyclicPresentation frame entryPeriod)
include factor tensor read roots laws quadraticLeft quadraticRight number gauge two oddEq projected

set_option backward.isDefEq.respectTransparency false in
/-- **One sheet table**: a connected sorted two-mark gadget with alternating sorts and port degrees
divisible by the tag period has a table with torsion ratios, when the neutral tables of the cyclic
datum are flat. -/
theorem sheetTable_hasTorsionRatios
    (flat : ∀ f ∈ cyclic.leftNeutralTables, SymPlGH.HasTorsionRatios f)
    {V E : Type} [Fintype V] [Fintype E] (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
    (Dr : OrderedBoundaryDrawing Gr) (conn : GraphConnected Gr) (sort : V → Fin 2)
    (proper : ∀ e, markedSort sort (Gr.src e) ≠ markedSort sort (Gr.dst e))
    (deg : ∀ i, cyclic.tagPeriod ∣ Gr.degree (Sum.inl i)) :
    SymPlGH.HasTorsionRatios (fun p : Fin l × Fin l =>
      typedBoundaryGraphValue Gr (fun _ => doubleTable (Matrix.of B)) shoreOf
        (Sum.elim (fun _ => 0) sort) ![Sum.inl p.1, Sum.inl p.2]) := by
  let _ : Fintype (G₀ →* ℂˣ) := Fintype.ofEquiv (Fin m) oddColumns
  let Hb := markedBareGadget Gr sort proper D Dr
  let Cm := D.degreeMomentBoundary Hb
  let N := D.normalizeBoundary Cm
  let I := inducedGadget D L N
  let colour (p : Fin l × Fin l) : Fin 2 → Fin l ⊕ Fin r := ![Sum.inl p.1, Sum.inl p.2]
  have bareCm : Cm.UnmarkedTerminals := by
    constructor
    · intro v h
      change (if Sum.inl v ∈ Set.range Hb.ports then [] else _) = []
      split
      · rfl
      · exact absurd h ‹_›
    · intro v h
      change (if Sum.inr v ∈ Set.range Hb.ports then [] else _) = []
      split
      · rfl
      · exact absurd h ‹_›
  have bareN := D.normalizeBoundary_unmarked Cm bareCm
  have bareI : I.UnmarkedTerminals := by
    constructor
    · intro v h
      change (N.input.leftMarks v).map _ = []
      rw [bareN.1 v h, List.map_nil]
    · intro v h
      change (N.input.rightMarks v).map _ = []
      rw [bareN.2 v h, List.map_nil]
  have connI : PortsConnected I := markedBareGadget_connected Gr sort proper D Dr conn
  have degI : ∀ i, cyclic.tagPeriod ∣
      TwinPhaseCompletionData.boundaryVertexDegree I.input.graph.val (I.ports i) := fun i => by
    change cyclic.tagPeriod ∣ TwinPhaseCompletionData.boundaryVertexDegree Hb.input.graph.val (Hb.ports i)
    rw [markedBareGadget_degree]
    exact deg i
  have indFlat := hasTorsionRatios_of_neutralTables H cyclic I bareI connI degI flat
  have oddFlat := oddValue_hasTorsionRatios A two oddEq laws quadraticLeft quadraticRight read N
    (fun p : Fin l × Fin l => oddColour row column (D.boundaryClass ∘ colour p))
    (fun p j => by fin_cases j <;> rfl)
  -- the factorization of one entry
  have entry (p : Fin l × Fin l) :
      typedBoundaryGraphValue Gr (fun _ => doubleTable (Matrix.of B)) shoreOf
          (Sum.elim (fun _ => 0) sort) (colour p) =
        κ ^ Fintype.card E * (D.boundaryPhaseGauge (D.fullBoundaryResidues Hb) (colour p) *
          (D.boundaryNormalizationFactor N *
            Mul.mul (α := F.K)
              (oddValue D L A row column oddPeriod t N (oddColour row column (D.boundaryClass ∘ colour p)))
              (I.tensor ![Sum.inl (row (D.leftClass p.1)).2, Sum.inl (row (D.leftClass p.2)).2]))) := by
    have c1 : colour p = finSumFinEquiv.symm ∘
        ![finSumFinEquiv (Sum.inl p.1 : Fin l ⊕ Fin r), finSumFinEquiv (Sum.inl p.2 : Fin l ⊕ Fin r)] := by
      funext j
      fin_cases j <;> simp [colour]
    have t1 := D.typed_doubleTable_eq κ factor Gr (markedSort sort)
      ![finSumFinEquiv (Sum.inl p.1 : Fin l ⊕ Fin r), finSumFinEquiv (Sum.inl p.2 : Fin l ⊕ Fin r)]
    rw [← c1] at t1
    refine t1.trans ?_
    rw [← markedBareGadget_tensor Gr sort proper D Dr p.1 p.2]
    congr 1
    change Hb.tensor (colour p) = _
    rw [D.tensor_eq_normalizedDegreeBoundary Hb (colour p)]
    congr 2
    rw [tensor_eq_oddValue_mul_core number gauge two oddEq roots laws tensor projected N]
    show Mul.mul (α := F.K) _ _ = Mul.mul (α := F.K) _ _
    congr 2
    funext j
    fin_cases j <;> rfl
  have ind' := HasTorsionRatios.comp indFlat (fun p : Fin l × Fin l => ((row (D.leftClass p.1)).2, (row (D.leftClass p.2)).2))
  have prod := HasTorsionRatios.mul oddFlat ind'
  have withFactor := HasTorsionRatios.const_mul prod (D.boundaryNormalizationFactor N)
  have withGauge := HasTorsionRatios.mul_torsion withFactor
    (u := fun p => D.boundaryPhaseGauge (D.fullBoundaryResidues Hb) (colour p))
    (fun p => isOfFinOrder_boundaryPhaseGauge D _ _)
  have withScalar := HasTorsionRatios.const_mul withGauge (κ ^ Fintype.card E)
  have eqfun : (fun p : Fin l × Fin l => typedBoundaryGraphValue Gr (fun _ => doubleTable (Matrix.of B))
      shoreOf (Sum.elim (fun _ => 0) sort) ![Sum.inl p.1, Sum.inl p.2]) = _ := funext entry
  rw [eqfun]
  exact withScalar

set_option backward.isDefEq.respectTransparency false in
/-- **The primary bridge** (Theorem 11.1, at two row marks): if the neutral
tables of a cyclic presentation over a frame of the one-table product palette of the lift are flat,
the sheet's exact tables are flat at every degree. -/
theorem primaryBridge (flat : ∀ f ∈ cyclic.leftNeutralTables, SymPlGH.HasTorsionRatios f)
    (h : ℕ) : SortedExactFlat (Matrix.of B) h := by
  have tagPos := cyclic.tag_period_positive
  have tagEq : cyclic.tagPeriod - 1 + 1 = cyclic.tagPeriod := Nat.sub_add_cancel tagPos
  apply SortedExactFlat.of_mul (cyclic.tagPeriod - 1)
  intro tbl mem
  obtain ⟨V, E, _, _, Gr, ⟨Dr⟩, conn, deg, sort, rfl⟩ := mem
  by_cases proper : ∀ e, markedSort sort (Gr.src e) ≠ markedSort sort (Gr.dst e)
  · have := sheetTable_hasTorsionRatios D factor tensor read roots laws quadraticLeft quadraticRight
      L number gauge two oddEq projected H cyclic flat Gr Dr conn sort proper (fun i => by
        rw [deg i, tagEq]
        exact dvd_mul_right _ _)
    exact this
  · push Not at proper
    obtain ⟨e, he⟩ := proper
    intro p p' hp _
    exfalso
    apply hp
    exact typed_eq_zero_of_improper (Matrix.of B) Gr _ e he _

/-- The bridge in the form taken by the even branch. -/
theorem primaryBridge_exactFlat (sheet : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet)
    (flat : ∀ f ∈ cyclic.leftNeutralTables, SymPlGH.HasTorsionRatios f) :
    (SymPlGH.Assembly.EdgeProblem.sorted F B).ExactFlat
      ((SymPlGH.Assembly.EdgeProblem.sorted F B).sheetPeriod sheet) :=
  primaryBridge D factor tensor read roots laws quadraticLeft quadraticRight L number gauge two
    oddEq projected H cyclic flat _

end Bridge

/-- **The bridge at the named datum of Theorem 11.1**: flat neutral tables of `primaryCyclic` give
flat exact tables of the sheet at its period. -/
theorem primaryBridge_primaryCyclic {F : ExactFieldPresentation} {l r q m n : ℕ}
    {B : Fin l → Fin r → F.K} (D : TwinPhaseCompletionData F l r q q) {κ : F.K}
    (factor : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y))
    (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
    (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (quadraticLeft : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive G =>
      F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t)))
    (quadraticRight : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
      F.complexEmbedding (D.normalizedMomentAt true d
        (column.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t)))
    (sheet : (SymPlGH.Assembly.EdgeProblem.sorted F B).IsSheet)
    (flat : ∀ f ∈ (primaryCyclic D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws).leftNeutralTables, SymPlGH.HasTorsionRatios f) :
    (SymPlGH.Assembly.EdgeProblem.sorted F B).ExactFlat
      ((SymPlGH.Assembly.EdgeProblem.sorted F B).sheetPeriod sheet) :=
  have spec := primaryLift_spec D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
  primaryBridge_exactFlat D factor tensor read roots laws quadraticLeft quadraticRight
    (primaryLift D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws) (primaryLift_number D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws) (primaryLift_gauge D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws)
    spec.1 spec.2.1 spec.2.2.1 (primaryProductRoots D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws) (primaryCyclic D A C row column positive oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws) sheet flat

end SymPlGH.Decision.Primary
