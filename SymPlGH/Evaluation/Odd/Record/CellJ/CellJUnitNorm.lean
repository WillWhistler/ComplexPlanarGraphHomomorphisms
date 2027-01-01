module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPinPoints
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The squared norm of the unit of the comparison code (Lemma 15.17)

Lemma 15.17 (the unit `n^(1/2) ι ⊗ ι / d_B`, the squared norm of the whole unit is the
dimension), Lemma 15.17 (the Gram of the unit of a code of the cell), Section 15.

* `CellWordCode.codeR_unit_norm_of_gram`: a code of the cell whose unit has the scalar Gram `z` has, compressed to its
  range, a unit of squared norm `|b|² z` times the number of opened points of the empty word;
* `RNatCell.jUnit₀_gram_eq`: the unit `ι ⊗ ι` of the comparison code has the Gram `(|T| |S|)²`;
* `RNatCell.jWordCode_unit_norm`, `RNatCell.jWordCode_unit_norm_eq`: **the squared norm of the unit of the comparison
  code on its range** is `|jScale n|⁻² (|T| |S|)² = n (|T| |S|)² / (d_B² (s_T s_F)²)` times the number of opened points
  of the empty word (`normSq_inv_jScaleForm`, `jScale_inv_normSq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

/-- **The squared modulus of the inverse of a scale `n^(-1/2) d k²`** with `k = s^(1/2) t^(1/2)`: `n / (d² (s t)²)`. -/
theorem normSq_inv_jScaleForm {n s t : ℕ} (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (d : ℝ) :
    star ((((Real.sqrt n : ℝ) : ℂ))⁻¹ * (((d : ℝ) : ℂ) *
        ((((Real.sqrt ((s : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((t : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)) ^ 2))⁻¹ *
      ((((Real.sqrt n : ℝ) : ℂ))⁻¹ * (((d : ℝ) : ℂ) *
        ((((Real.sqrt ((s : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((t : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)) ^ 2))⁻¹ =
      (n : ℂ) / ((d : ℂ) ^ 2 * ((s : ℂ) * t) ^ 2) := by
  by_cases hd : d = 0
  · subst hd
    simp
  set y : ℝ := (Real.sqrt n)⁻¹ * (d * ((Real.sqrt ((s : ℝ)⁻¹))⁻¹ * (Real.sqrt ((t : ℝ)⁻¹))⁻¹) ^ 2) with hy
  have hx : (((Real.sqrt n : ℝ) : ℂ))⁻¹ * (((d : ℝ) : ℂ) *
      ((((Real.sqrt ((s : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((t : ℝ)⁻¹))⁻¹ : ℝ) : ℂ)) ^ 2) = ((y : ℝ) : ℂ) := by
    rw [hy]; push_cast; ring
  rw [hx, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e1 : ((Real.sqrt ((s : ℝ)⁻¹))⁻¹) ^ 2 = s := by
    rw [inv_pow, Real.sq_sqrt (inv_nonneg.2 hs'.le), inv_inv]
  have e2 : ((Real.sqrt ((t : ℝ)⁻¹))⁻¹) ^ 2 = t := by
    rw [inv_pow, Real.sq_sqrt (inv_nonneg.2 ht'.le), inv_inv]
  have e3 : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt hn'.le
  have hyv : y = (Real.sqrt n)⁻¹ * (d * (s * t)) := by rw [hy, mul_pow, e1, e2]
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hr : y⁻¹ * y⁻¹ = (n : ℝ) / (d ^ 2 * ((s : ℝ) * t) ^ 2) := by
    have h4 : y⁻¹ * y⁻¹ = (Real.sqrt n) ^ 2 / (d ^ 2 * ((s : ℝ) * t) ^ 2) := by
      rw [hyv]
      field_simp
    rw [h4, e3]
  rw [← Complex.ofReal_mul, hr]
  push_cast
  ring

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.etaY Notation.UGY
  SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.AWY

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

end CellWordCode

/-- **The squared modulus of the inverse of the scale of the product of the comparison code**: `n / (d_B² (s_T s_F)²)`,
`s_T`, `s_F` the scales of the vacua of the two probes. -/
theorem jScale_inv_normSq {n : ℕ} (hn : 0 < n) :
    star (Y.jScale n)⁻¹ * (Y.jScale n)⁻¹ =
      (n : ℂ) / ((dBY : ℂ) ^ 2 * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ)) ^ 2) :=
  normSq_inv_jScaleForm hn (cellVacScale_pos Y.M Y.d true) (cellVacScale_pos Y.M Y.d false) dBY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
