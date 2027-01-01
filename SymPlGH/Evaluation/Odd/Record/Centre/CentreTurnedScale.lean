module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The scale of the turned action of the centre is in the field (Section 15)

Lemma 15.17 (the special rescaling of the code), Lemma 15.23 (the scales of the codes are
values of the field of the presentation).

The turned action of the centre is read with the scale `κ = a / s`: `a` the scale of the product of the code of the
centre (a value of the field, `CellWordCode`), `s = h_R^(-1/2) · q^(-1/2) h_L^(-1/2) q` the scale of `W.dualEnd`
(`h_R = q / |S_R|`, `h_L = q / |S_L|`). The square roots of the integers up to `q` are values of the field at the
cell (`RNatCell.roots`), so `κ = a √h_R √q √h_L / q` is the value of a nonzero element of the field
(`centreTurnScale_field`): the premise of `centreHeadAct_hA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY

include Y in
/-- A square root of a positive integer at most `q` is the value of a nonzero element of the field. -/
theorem cell_sqrt_field {n : ℕ} (hn : n ≤ q) (hpos : 0 < n) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = ((Real.sqrt n : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ := Y.roots n hn
  have hs : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    exact_mod_cast this.ne'
  exact ⟨t, fun h0 => hs (show balancedCopyScale n = 0 from ht.symm.trans (by rw [h0, map_zero])), ht⟩

/-- **The scale of the turned action of the centre is in the field** (Section 15): `κ = a / s`, `a` the
scale of the product of a code of the cell on a word and `s` the scale of `W.dualEnd`, is the value of a nonzero element
of the field of the presentation. -/
theorem cellWordCode_turnScale_field {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) : ∃ t : D.presentation.field.K, t ≠ 0 ∧
    D.presentation.field.complexEmbedding t = K.a /
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        chartUnitScale (Fin q) pair.leftSupport) := by
  obtain ⟨ta, hta, ra⟩ := K.a_field
  have hq := Y.positive
  have hSR : pair.rightSupport.card ≤ q := by
    have h := Finset.card_le_univ pair.rightSupport
    rwa [Fintype.card_fin] at h
  have hSL : pair.leftSupport.card ≤ q := by
    have h := Finset.card_le_univ pair.leftSupport
    rwa [Fintype.card_fin] at h
  have pR : 0 < pair.rightSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have pL : 0 < pair.leftSupport.card := Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  obtain ⟨r1, h1, e1⟩ := cell_sqrt_field Y (Nat.div_le_self q pair.rightSupport.card) (Nat.div_pos hSR pR)
  obtain ⟨r2, h2, e2⟩ := cell_sqrt_field Y le_rfl hq
  obtain ⟨r3, h3, e3⟩ := cell_sqrt_field Y (Nat.div_le_self q pair.leftSupport.card) (Nat.div_pos hSL pL)
  have hqK : (q : D.presentation.field.K) ≠ 0 := by
    intro h0
    have h := congrArg D.presentation.field.complexEmbedding h0
    rw [map_natCast, map_zero] at h
    exact (Nat.cast_ne_zero.mpr hq.ne') h
  have n1 : ((Real.sqrt (q / pair.rightSupport.card : ℕ) : ℝ) : ℂ) ≠ 0 := by
    rw [← e1]; exact (map_ne_zero _).mpr h1
  have n2 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    rw [← e2]; exact (map_ne_zero _).mpr h2
  have n3 : ((Real.sqrt (q / pair.leftSupport.card : ℕ) : ℝ) : ℂ) ≠ 0 := by
    rw [← e3]; exact (map_ne_zero _).mpr h3
  have nq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨ta * (r1 * r2 * r3) * (q : D.presentation.field.K)⁻¹,
    mul_ne_zero (mul_ne_zero hta (mul_ne_zero (mul_ne_zero h1 h2) h3)) (inv_ne_zero hqK), ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, map_inv₀, map_natCast, ra, e1, e2, e3]
  simp only [chartUnitScale, hadamardClassScale, Fintype.card_fin, Complex.ofReal_inv]
  field_simp

/-- **The scale of the turned action of the centre is in the field** (Section 15): `κ = a / s` for `a` the
scale of the product of the code of the centre (`zWordCode`); the premise of `centreHeadAct_hA`. -/
theorem centreTurnScale_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧
    D.presentation.field.complexEmbedding t = (zWordCode Y).a /
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        chartUnitScale (Fin q) pair.leftSupport) :=
  cellWordCode_turnScale_field Y (zWordCode Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
