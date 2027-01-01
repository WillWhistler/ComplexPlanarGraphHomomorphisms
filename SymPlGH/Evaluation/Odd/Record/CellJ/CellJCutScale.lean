module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJScaleReal
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightMatrices

/-!
# The scale of the action of the comparison code on the cut range (Lemma 15.17)

Lemma 15.17 (the special-product scale of the action of `J` by the two legs, kept in the
action), Lemma 15.23 (the scales are values of the field).

The product of the comparison code on the cut range carries the scale `jScale n` and the two legs of the chart of the
host letters the chart scale `c_S` each, so the action of the code is by `jScale n · c_S⁻²` times the legs
(`RNatCell.jCutScale`). This scale is real (`RNatCell.jCutScale_star`) and the value of a nonzero element of the field
(`RNatCell.jCutScale_field`): `jScale n` is by the laws of the code, and `c_S⁻² = (q/|R|)(q/|L|)/q` is rational
(`chartScale_sq_inv_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure

/-- **The inverse square of the chart scale is rational**: for nonempty `A, B ⊆ I`,
`(h_(I/|A|) · c_(I,B))⁻² = (|I|/|A|)(|I|/|B|)/|I|`, `h_m = m^(-1/2)` and `c_(I,B) = h_|I| h_(|I|/|B|) |I|`. -/
theorem chartScale_sq_inv_eq {I : Type} [Fintype I] (A B : Finset I) (hA : A.Nonempty) (hB : B.Nonempty) :
    ((hadamardClassScale (Fin (Fintype.card I / A.card)) * chartUnitScale I B) ^ 2)⁻¹ =
      (((Fintype.card I / A.card : ℕ) : ℂ) * ((Fintype.card I / B.card : ℕ) : ℂ)) / (Fintype.card I : ℂ) := by
  have hI : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨hA.choose⟩).ne'
  have hmA : ((Fintype.card I / A.card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Finset.card_le_univ A) (Finset.card_pos.mpr hA)).ne'
  have hmB : ((Fintype.card I / B.card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Finset.card_le_univ B) (Finset.card_pos.mpr hB)).ne'
  have e : (hadamardClassScale (Fin (Fintype.card I / A.card)) * chartUnitScale I B) ^ 2 =
      (hadamardClassScale (Fin (Fintype.card I / A.card)) * hadamardClassScale (Fin (Fintype.card I / A.card))) *
        ((hadamardClassScale I * hadamardClassScale I) *
          (hadamardClassScale (Fin (Fintype.card I / B.card)) * hadamardClassScale (Fin (Fintype.card I / B.card))) *
          ((Fintype.card I : ℂ) * (Fintype.card I : ℂ))) := by
    unfold chartUnitScale
    ring
  rw [e, hadamardClassScale_mul_self, hadamardClassScale_mul_self, hadamardClassScale_mul_self, Fintype.card_fin,
    Fintype.card_fin]
  field_simp

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

/-- **The scale of the action of the comparison code on the cut range by the legs of the chart of the host letters**
(Lemma 15.17): `jScale n · c_S⁻²`, `n` the number of grades of the choice of the laws and `c_S` the chart scale. -/
def jCutScale (J : Y.JCutCompData) : ℂ :=
  Y.jScale J.n * ((hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
    chartUnitScale (Fin q) pair.leftSupport) ^ 2)⁻¹

/-- **The scale of the action of the comparison code on the cut range is real.** -/
theorem jCutScale_star (J : Y.JCutCompData) : star (jCutScale J) = jCutScale J := by
  unfold jCutScale
  rw [star_mul', star_inv₀, star_pow, star_mul', hadamardClassScale_adjoint, chartUnitScale_star, Y.jScale_star]

/-- **The scale of the action of the comparison code on the cut range is the value of a nonzero element of the
field** (Section 15): `jScale n` by the laws of the code and the rational `c_S⁻²`. -/
theorem jCutScale_field (J : Y.JCutCompData) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = jCutScale J := by
  obtain ⟨t, ht, hte⟩ := J.hs
  have hR : pair.rightSupport.Nonempty := Finset.nonempty_coe_sort.mp ‹_›
  have hL : pair.leftSupport.Nonempty := Finset.nonempty_coe_sort.mp ‹_›
  have e := chartScale_sq_inv_eq pair.rightSupport pair.leftSupport hR hL
  set r : D.presentation.field.K :=
    (((Fintype.card (Fin q) / pair.rightSupport.card : ℕ) : D.presentation.field.K) *
      ((Fintype.card (Fin q) / pair.leftSupport.card : ℕ) : D.presentation.field.K)) /
      (Fintype.card (Fin q) : D.presentation.field.K) with hr
  have her : D.presentation.field.complexEmbedding r =
      ((hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        chartUnitScale (Fin q) pair.leftSupport) ^ 2)⁻¹ := by
    rw [e, hr, map_div₀, map_mul, map_natCast, map_natCast, map_natCast]
  have hne : jCutScale J ≠ 0 := by
    unfold jCutScale
    refine mul_ne_zero (Y.jScale_ne J.h.1) ?_
    rw [e]
    exact div_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.div_pos (Finset.card_le_univ _) (Finset.card_pos.mpr hR)).ne')
      (Nat.cast_ne_zero.mpr (Nat.div_pos (Finset.card_le_univ _) (Finset.card_pos.mpr hL)).ne'))
      (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨hR.choose⟩).ne')
  refine ⟨t * r, fun h0 => hne ?_, ?_⟩
  · have := congrArg D.presentation.field.complexEmbedding h0
    rw [map_mul, map_zero, hte, her] at this
    unfold jCutScale
    exact this
  · rw [map_mul, hte, her]
    rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
