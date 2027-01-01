module

public import SymPlGH.Paper.Section42ExactNativeRealisable
public import SymPlGH.Paper.Section42ExactReplica
public import SymPlGH.Paper.Section42ExactWitness
public import SymPlGH.Decision.Even.Exist.ReplicaHeadTailFrt
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Paper.Section42ExactNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gadget tables at the marks lie in the span of the powers (Section 42, the exactness of Theorem 42.2)

The tensors that the certificate of Theorem 42.2 tests are linear combinations of the tables of gadgets of the replica
at its two marks on the neutral channel word of the left shore (`Section42ExactNativeRealisable`). Read at the replica
colours, such a table is the power `pw(f)` of the value `f` of the origin of the gadget, a gadget of `𝒲` with the same
graph and terminals (Section 42.1, `twoPort_origin_tuples`). The currents of the two terminals of a placed map are
neutral, and so are those of its origin (`origin_portCurrent_fst_eq_zero_iff`).

`NeutralLines Cy e` says that the value of a gadget of `𝒲` with two left terminals of neutral currents is zero or lies
on the line of a neutral table of the cyclic datum (Section 42.2, "may be made connected without leaving the line of its
value"). Under it every gadget table of the replica at two left terminals of neutral currents, read at the replica
colours, lies in the span `powerSpan Cy e` of the powers of the neutral tables (`twoPortRead_mem_powerSpan`), in either
order of its terminals (exchanged by rotating the boundary). Hence:

* `markLegSpan_le_powerSpan`: the tables of the gadgets from one mark to one mark;
* `twoMarksInSpan_le_powerSpan`: the tables of the gadgets from two marks to the empty cut;
* `twoMarksInSpan_transpose_le_powerSpan`: the same tables with the two marks exchanged.

`NeutralLines Cy e` holds for every complex reading `e` of the field of the cyclic datum that extends the reading of
the datum (`neutralLines_of_embed`, from `exists_neutral_line`: the terminals moved off, the gadget made connected,
and its value read as a neutral table), in particular for the complex reading of that field (`neutralLines`); then
`markTables_le_powerSpan` collects the three inclusions.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open SymPlGH.Decision.ReplicaDatum SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica SymPlGH.Decision.Even
open SymPlGH.Decision.Even.Cert
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators

/-! ### The currents of the origin -/

section Currents

variable {q₀ d : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {P₀ : Presentation (q₀ ^ d) (q₀ ^ d)}
  {R₀ : ResiduePalette P₀} {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀}
  {lam : Fin d → ℕ} (rep : MixedReplicaOver D₀ D lam rfl)

/-- The first component of a current vanishes exactly when the degree and the total grade agree modulo the order. -/
theorem currentAt_fst_eq_zero_iff {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) (degree : ℕ)
    (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length)) :
    (R.currentAt degree left right).1 = 0 ↔ degree ≡ (left.map R.left_grade).sum [MOD R.leftOrder] := by
  unfold ResiduePalette.currentAt
  rw [sub_eq_zero]
  exact ZMod.natCast_eq_natCast_iff _ _ _

/-- **The origin has the left currents of the gadget**: a terminal has a neutral left current in the origin exactly
when it has one in the gadget. -/
theorem origin_portCurrent_fst_eq_zero_iff {n : ℕ} {word : Fin n → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) (i : Fin n) :
    ((rep.origin H).portCurrent i).1 = 0 ↔ (H.portCurrent i).1 = 0 := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent
  rw [currentAt_fst_eq_zero_iff, currentAt_fst_eq_zero_iff, ← rep.orderL]
  have e : (Sum.elim (rep.origin H).input.leftMarks (fun _ => []) ((rep.origin H).ports i)).map
      D₀.residuePalette.left_grade =
      (Sum.elim H.input.leftMarks (fun _ => []) (H.ports i)).map D.residuePalette.left_grade := by
    change (Sum.elim (fun v => (H.input.leftMarks v).map rep.σL) (fun _ => []) (H.ports i)).map
      D₀.residuePalette.left_grade = _
    rcases H.ports i with v | v
    · simp only [Sum.elim_inl, List.map_map, Function.comp_def, rep.gradeL]
    · rfl
  rw [e]
  rfl

end Currents

/-! ### The powers of the gadget tables -/

section Powers

variable {q₀ period : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {D₀ : FramedProductData Po Ro}
  (Cy : FramedCyclicPresentation D₀ period) (e : Cy.field.K →+* ℂ)

/-- **Gadgets with two left terminals of neutral currents lie on the lines of the neutral tables** (Section 42.2):
the value of a gadget of `𝒲` with two terminals on the left shore whose left currents vanish, read in `ℚ(ζ_N)` by a
table `g`, is zero or a nonzero multiple of the reading by `e` of a neutral table of the cyclic datum. -/
def NeutralLines : Prop :=
  ∀ (w : Fin 2 → Bool) (G : ResidueBoundaryGadget D₀.residuePalette w), (∀ i, w i = false) →
    (∀ i, (G.portCurrent i).1 = 0) → ∀ g : Fin q₀ × Fin q₀ → cycField Cy.tagPeriod,
      (∀ a b, (g (a, b) : ℂ) = D₀.presentation.field.complexEmbedding (G.tensor ![.inl a, .inl b])) →
        g = 0 ∨ ∃ f ∈ Cy.leftNeutralTables, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ z, e (f z) = κ * (g z : ℂ)

variable (hpos : ∀ i, sortedLam i ≠ 0) (hcop : ∀ i, (sortedLam i).Coprime Cy.tagPeriod)

local notation "Drep" => D₀.replicaBy (Cy.rootDigits sortedLam hpos)

/-- The read of a two-port tensor of the replica at the replica colours `m, m'` of its two terminals. -/
def twoPortRead {w : Fin 2 → Bool} (H : ResidueBoundaryGadget (Drep).residuePalette w) :
    Matrix (Fin 4 → Fin q₀) (Fin 4 → Fin q₀) ℂ :=
  Matrix.of fun m m' => (Drep).presentation.field.complexEmbedding
    (H.tensor ![.inl (finFunctionFinEquiv m), .inl (finFunctionFinEquiv m')])

include hcop in
/-- **A two-port table of the replica at two left terminals of neutral currents lies in the span of the powers.** -/
theorem twoPortRead_mem_powerSpan (hNL : NeutralLines Cy e) {w : Fin 2 → Bool} (hw : ∀ i, w i = false)
    (H : ResidueBoundaryGadget (Drep).residuePalette w) (hH : ∀ i, (H.portCurrent i).1 = 0) :
    twoPortRead Cy hpos H ∈ powerSpan Cy e := by
  set rep := Cy.rootReplicaOver sortedLam hpos
  set g := rep.originTable Cy.rootsAt H
  have hz : zipL 4 (twoPortRead Cy hpos H) = mixedReplica Cy.tagPeriod sortedLam g := by
    funext z
    exact rep.twoPort_origin_tuples Cy.rootsAt hcop (fun i => Nat.pos_of_ne_zero (hpos i)) (by norm_num) H
      (fun i => (z i).1) (fun i => (z i).2)
  rcases hNL w (rep.origin H) hw (fun i => (origin_portCurrent_fst_eq_zero_iff rep H i).2 (hH i)) g
      (fun a b => rep.coe_originTable Cy.rootsAt H a b) with h0 | ⟨f, hf, κ, hκ, hfg⟩
  · have : twoPortRead Cy hpos H = 0 := by
      apply zipL_injective (K := ℂ) 4
      rw [hz, map_zero, h0, mixedReplica_zero (by norm_num)]
    rw [this]
    exact zero_mem _
  · exact Submodule.subset_span ⟨f, hf, g, κ, hκ, hfg, hz⟩

include hcop in
/-- **The exchanged read**: a two-port table of the replica at two left terminals of neutral currents, read with its
terminals exchanged, lies in the span of the powers (the boundary rotated by one terminal). -/
theorem twoPortRead_transpose_mem_powerSpan (hNL : NeutralLines Cy e) {w : Fin (1 + 1) → Bool}
    (hw : ∀ i, w i = false) (H : ResidueBoundaryGadget (Drep).residuePalette w)
    (hH : ∀ i, (H.portCurrent i).1 = 0) : (twoPortRead Cy hpos H)ᵀ ∈ powerSpan Cy e := by
  have hrot : ∀ i, ((ResidueBoundaryGadget.rotateMarkedBoundary (a := 1) (b := 1) H).portCurrent i).1 = 0 :=
    fun i => by rw [ResidueBoundaryGadget.rotateMarkedBoundary_current]; exact hH _
  have h := twoPortRead_mem_powerSpan Cy e hpos hcop hNL (fun i => hw _)
    (ResidueBoundaryGadget.rotateMarkedBoundary (a := 1) (b := 1) H) hrot
  have e' : twoPortRead Cy hpos (ResidueBoundaryGadget.rotateMarkedBoundary (a := 1) (b := 1) H) =
      (twoPortRead Cy hpos H)ᵀ := by
    ext m m'
    simp only [twoPortRead, Matrix.of_apply, Matrix.transpose_apply,
      ResidueBoundaryGadget.rotateMarkedBoundary_tensor]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [← e']
  exact h

/-! ### The tables of the gadgets at the marks -/

/-- The neutral currents of the terminals of a placed map from one left mark to one left mark. -/
theorem markLeg_currents (H : MarkedRectangularOperator (Drep).residuePalette (fun _ : Fin 1 => false)
    (fun _ : Fin 1 => false) 0 0) (i : Fin (1 + 1)) : (H.gadget.portCurrent i).1 = 0 := by
  fin_cases i
  · have h := H.entry 0
    simpa [ResiduePalette.CurrentNeutral] using h
  · have h := H.exit 0
    simpa [ResiduePalette.CurrentNeutral] using h

/-- The neutral currents of the terminals of a placed map from two left marks to the empty cut. -/
theorem twoMarksIn_currents (H : MarkedRectangularOperator (Drep).residuePalette (neutralChannelWord false)
    (Fin.elim0 : Fin 0 → Bool) 0 0) (i : Fin (2 + 0)) : (H.gadget.portCurrent i).1 = 0 := by
  fin_cases i
  · have h := H.entry 1
    rw [ResiduePalette.CurrentNeutral, ite_cond_eq_false _ _ (eq_false (by decide))] at h
    simpa using h
  · have h := H.entry 0
    rw [ResiduePalette.CurrentNeutral, ite_cond_eq_false _ _ (eq_false (by decide))] at h
    simpa using h

theorem markLeg_word (i : Fin (1 + 1)) :
    operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) i = false := by
  fin_cases i <;> rfl

theorem twoMarksIn_word (i : Fin (2 + 0)) :
    operatorContour (neutralChannelWord false) (Fin.elim0 : Fin 0 → Bool) i = false := by
  fin_cases i <;> rfl

include hcop in
/-- **The tables of the gadgets from one mark to one mark lie in the span of the powers.** -/
theorem markLegSpan_le_powerSpan (hNL : NeutralLines Cy e) :
    Submodule.span ℂ (Set.range (markLegTable Drep (replicaColour rfl))) ≤ powerSpan Cy e := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨H, rfl⟩
  have h := twoPortRead_mem_powerSpan Cy e hpos hcop hNL markLeg_word H.gadget (markLeg_currents Cy hpos H)
  have e' : markLegTable Drep (replicaColour rfl) H = twoPortRead Cy hpos H.gadget := by
    ext m m'
    simp only [markLegTable, twoPortRead, Matrix.of_apply, MarkedRectangularOperator.table,
      operatorContour_one_one]
    rfl
  rw [e']
  exact h

/-- The read of a gadget from two marks to the empty cut is the exchanged two-port read. -/
theorem twoMarksInTable_eq (H : MarkedRectangularOperator (Drep).residuePalette (neutralChannelWord false)
    (Fin.elim0 : Fin 0 → Bool) 0 0) :
    twoMarksInTable Drep (replicaColour rfl) H = (twoPortRead Cy hpos H.gadget)ᵀ := by
  ext m m'
  simp only [twoMarksInTable, twoPortRead, Matrix.of_apply, Matrix.transpose_apply,
    MarkedRectangularOperator.table]
  exact congrArg _ (congrArg H.gadget.tensor (operatorContour_two_zero _ _))

include hcop in
/-- **The tables of the gadgets from two marks to the empty cut lie in the span of the powers.** -/
theorem twoMarksInSpan_le_powerSpan (hNL : NeutralLines Cy e) :
    Submodule.span ℂ (Set.range (twoMarksInTable Drep (replicaColour rfl))) ≤ powerSpan Cy e := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨H, rfl⟩
  rw [twoMarksInTable_eq Cy hpos H]
  exact twoPortRead_transpose_mem_powerSpan Cy e hpos hcop hNL twoMarksIn_word H.gadget
    (twoMarksIn_currents Cy hpos H)

include hcop in
/-- **The tables of the gadgets from two marks to the empty cut, with the marks exchanged, lie in the span of the
powers.** -/
theorem twoMarksInSpan_transpose_le_powerSpan (hNL : NeutralLines Cy e) :
    Submodule.span ℂ (Set.range fun H => (twoMarksInTable Drep (replicaColour rfl) H)ᵀ) ≤ powerSpan Cy e := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨H, rfl⟩
  dsimp only
  rw [twoMarksInTable_eq Cy hpos H, Matrix.transpose_transpose]
  exact twoPortRead_mem_powerSpan Cy e hpos hcop hNL twoMarksIn_word H.gadget (twoMarksIn_currents Cy hpos H)

/-! ### The lines of the neutral tables -/

/-- The complex reading of the field of the cyclic datum extends that of the datum. -/
theorem complexEmbedding_embed (z : D₀.presentation.field.K) :
    Cy.field.complexEmbedding (Cy.embed z) = D₀.presentation.field.complexEmbedding z := by
  simp only [PlanarCounting.Statement.ExactFieldPresentation.complexEmbedding, RingHom.comp_apply]
  rw [Cy.preserve]
  rfl

/-- **Gadgets with two left terminals of neutral currents lie on the lines of the neutral tables** (Section 42.2),
for a complex reading `e` of the field of the cyclic datum extending that of the datum. -/
theorem neutralLines_of_embed (he : ∀ z, e (Cy.embed z) = D₀.presentation.field.complexEmbedding z) :
    NeutralLines Cy e := by
  intro w G hw hcur g hg
  obtain rfl : w = fun _ => false := funext hw
  obtain ⟨f, hf, κ, hκf⟩ := SymPlGH.Paper.Section42.exists_neutral_line Cy G hcur
  have hread : ∀ z, (g z : ℂ) = e κ * e (f z) := fun z => by
    rw [hg z.1 z.2, ← he, hκf, map_mul]
  by_cases h0 : e κ = 0
  · left
    funext z
    apply Subtype.ext
    rw [hread z, h0, zero_mul]
    rfl
  · right
    refine ⟨f, hf, (e κ)⁻¹, inv_ne_zero h0, fun z => ?_⟩
    rw [hread z, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- `NeutralLines` at the complex reading of the field of the cyclic datum. -/
theorem neutralLines : NeutralLines Cy Cy.field.complexEmbedding :=
  neutralLines_of_embed Cy _ (complexEmbedding_embed Cy)

include hcop in
/-- **The gadget tables at the marks lie in the span of the powers** (Section 42.2), for a complex reading `e` of the
field of the cyclic datum extending that of the datum: the tables from one mark to one mark, from two marks to the
empty cut, and the latter with the marks exchanged. -/
theorem markTables_le_powerSpan (he : ∀ z, e (Cy.embed z) = D₀.presentation.field.complexEmbedding z) :
    Submodule.span ℂ (Set.range (markLegTable Drep (replicaColour rfl))) ≤ powerSpan Cy e ∧
      Submodule.span ℂ (Set.range (twoMarksInTable Drep (replicaColour rfl))) ≤ powerSpan Cy e ∧
      Submodule.span ℂ (Set.range fun H => (twoMarksInTable Drep (replicaColour rfl) H)ᵀ) ≤ powerSpan Cy e :=
  ⟨markLegSpan_le_powerSpan Cy e hpos hcop (neutralLines_of_embed Cy e he),
    twoMarksInSpan_le_powerSpan Cy e hpos hcop (neutralLines_of_embed Cy e he),
    twoMarksInSpan_transpose_le_powerSpan Cy e hpos hcop (neutralLines_of_embed Cy e he)⟩

end Powers

end SymPlGH.Decision.Even.Exist
