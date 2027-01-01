module

public import SymPlGH.Evaluation.Odd.Fine.RegularCutAlgebra
public import SymPlGH.Evaluation.Odd.Fine.CopyCentreUnits
public import SymPlGH.Evaluation.Odd.Selection.SuperBlockCount

/-!
# The block dimension of the vacuum from its centre column, read flat (Lemma 15.17)

See Lemma 15.17.

For a graded standard Frobenius algebra `F` (the flat host), let `v_a` be central idempotent units of the vacuum
(`L_(v_a)` self-adjoint orthogonal idempotents, `v_a` of grade `0` commuting with the vacuum), `Z = Σ_a u_a u_aᴴ`
with `u_a = v_a / ‖v_a‖`, and let the vacuum product `μ = k P_0 m (P_0 ⊗ P_0)` (`k² = |G|`) have the centre column
`μ (1 ⊗ Z) μᴴ = d⁻¹ P_0`. Then:

* `vacColumn_apply`: on a vector `y` of grade `0`, `μ (1 ⊗ Z) μᴴ y = |G| Σ_a ‖v_a‖⁻² y v_a`, since
  `m (1 ⊗ u uᴴ) mᴴ = R_u R_(u♯)` (`mul_kron_mul_eq_sum_frobRight`, `frobRight_conjTranspose`) and the grades of the
  two legs of `mᴴ y` add to `0`;
* `colNormSq_unit_eq`: `‖v_a‖² = |G| d` for every unit;
* `finrank_centralPart_unit`: **the part `L_(v_a) C_0` has dimension `d`**: it is `σ Tr L_(v_a) = σ ‖v_a‖²` with
  `σ |G| = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

theorem split_theta_smul (g : A.G) (c : ℂ) (b : Matrix A.ι A.ι ℂ) :
    (A.split g).theta (c • b) = c • (A.split g).theta b := by
  simp only [Grading.Split.theta, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem split_theta_sum (g : A.G) {κ : Type} (s : Finset κ) (b : κ → Matrix A.ι A.ι ℂ) :
    (A.split g).theta (∑ i ∈ s, b i) = ∑ i ∈ s, (A.split g).theta (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Grading.Split.theta, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Grading.Split.theta_add, ih]

end MatchingCutAlgebra

namespace CentralBlocks

/-- **Block units from orthogonal central projections whose span the moves keep** (Lemma 15.17). -/
def ofUnits (A : MatchingCutAlgebra) {n : ℕ} (p : Fin n → Matrix A.ι A.ι ℂ) (hc : ∀ a, A.grading.Central (p a))
    (herm : ∀ a, (p a)ᴴ = p a) (mul : ∀ a b, p a * p b = if a = b then p a else 0) (ne : ∀ a, p a ≠ 0)
    (sum : ∑ a, p a = 1) (hθ : ∀ g a, ∃ t : Fin n → ℂ, (A.split g).theta (p a) = ∑ b, t b • p b) :
    CentralBlocks A where
  S := {x | ∃ t : Fin n → ℂ, x = ∑ a, t a • p a}
  S_central := by
    rintro _ ⟨t, rfl⟩
    refine ⟨sum_mem fun a _ => (A.part 0).smul_mem _ (hc a).1, fun c hc' => ?_⟩
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.smul_mul, Matrix.mul_smul, (hc a).2 c hc']
  theta_mem := by
    rintro g _ ⟨t, rfl⟩
    rw [A.split_theta_sum]
    choose t' ht' using hθ g
    refine ⟨fun b => ∑ a, t a * t' a b, ?_⟩
    rw [Finset.sum_congr rfl fun a _ => by rw [A.split_theta_smul, ht', Finset.smul_sum]]
    simp only [smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  r := n
  p := p
  p_mem a := ⟨fun b => if b = a then 1 else 0, by simp⟩
  herm := herm
  mul := mul
  ne_zero := ne
  sum := sum
  span := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, rfl⟩

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

namespace GradedFrobenius

variable {X G : Type} [Fintype X] [DecidableEq X] [AddCommGroup G] [Fintype G] [DecidableEq G]
  (F : GradedFrobenius X G)

/-- The adjoint of the fusion rule: `(P_g ⊗ P_h) mᴴ P_(g+h) = (P_g ⊗ P_h) mᴴ`. -/
theorem fusion_adjoint (g h : G) :
    (F.P g ⊗ₖ F.P h) * F.mᴴ * F.P (g + h) = (F.P g ⊗ₖ F.P h) * F.mᴴ := by
  have e := congrArg conjTranspose (F.fusion g h)
  simp only [conjTranspose_mul, conjTranspose_kronecker, F.P_herm] at e
  simpa only [Matrix.mul_assoc] using e

/-- On a vector of grade `0` the legs of `mᴴ y` have opposite grades: `(P_g ⊗ P_0) mᴴ y = 0` for `g ≠ 0`. -/
theorem kron_P_zero_mul_adjoint {g : G} (hg : g ≠ 0) {y : Matrix X Unit ℂ} (hy : F.P 0 * y = y) :
    (F.P g ⊗ₖ F.P 0) * F.mᴴ * y = 0 := by
  have e := F.fusion_adjoint g 0
  rw [add_zero] at e
  calc (F.P g ⊗ₖ F.P 0) * F.mᴴ * y = (F.P g ⊗ₖ F.P 0) * F.mᴴ * F.P g * (F.P 0 * y) := by rw [e, hy]
    _ = (F.P g ⊗ₖ F.P 0) * F.mᴴ * (F.P g * F.P 0) * y := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [F.P_orth hg, Matrix.mul_zero, Matrix.zero_mul]

theorem sigma_mul_card [Nonempty X] : (F.σ : ℂ) * (Fintype.card G : ℂ) = 1 := by
  have hsum : ∑ g, F.m * ((1 : Matrix X X ℂ) ⊗ₖ F.P g) * F.mᴴ = 1 := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have e : ∑ g, (1 : Matrix X X ℂ) ⊗ₖ F.P g = (1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix X X ℂ) := by
      rw [← F.P_sum]
      ext p q
      simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
    rw [e, one_kronecker_one, Matrix.mul_one]
    exact F.laws.special
  simp only [F.column, Finset.sum_const, Finset.card_univ] at hsum
  obtain ⟨i⟩ := ‹Nonempty X›
  have h2 := congrFun (congrFun hsum i) i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, nsmul_eq_mul] at h2
  rw [mul_comm]
  exact h2

section Units

variable {n : ℕ} (v : Fin n → Matrix X Unit ℂ)
  (hv0 : ∀ a, F.P 0 * v a = v a)
  (hvL : ∀ a b, frobeniusLeftAction F.m (v a) * frobeniusLeftAction F.m (v b) =
    if a = b then frobeniusLeftAction F.m (v a) else 0)
  (hvsa : ∀ a, (frobeniusLeftAction F.m (v a))ᴴ = frobeniusLeftAction F.m (v a))
  (hvc : ∀ a (y : Matrix X Unit ℂ), F.P 0 * y = y → frobeniusLeftAction F.m (v a) * y = frobeniusLeftAction F.m y * v a)

include hvL in
theorem unit_mul_unit (a b : Fin n) :
    frobeniusLeftAction F.m (v a) * v b = if a = b then v a else 0 := by
  rw [← leftAction_unit F.laws (v b), ← Matrix.mul_assoc, hvL]
  split_ifs with h
  · subst h; exact leftAction_unit F.laws (v a)
  · exact Matrix.zero_mul _

include hvL in
theorem unit_mul_self (a : Fin n) : frobeniusLeftAction F.m (v a) * v a = v a := by
  have h := F.unit_mul_unit v hvL a a
  simpa using h

include hvL in
theorem leftAction_unit_idem (a : Fin n) :
    frobeniusLeftAction F.m (v a) * frobeniusLeftAction F.m (v a) = frobeniusLeftAction F.m (v a) := by
  have h := hvL a a
  simpa using h

include hvsa in
theorem pointAdjoint_unit (a : Fin n) : frobeniusPointAdjoint F.m F.η (v a) = v a := by
  unfold frobeniusPointAdjoint
  rw [hvsa, leftAction_unit F.laws]

include hvL hvsa in
/-- **The norm of a unit is its value at the unit**: `‖v‖² = ηᴴ v`. -/
theorem colNormSq_unit (a : Fin n) : (colNormSq (v a) : ℂ) = (F.ηᴴ * v a) () () := by
  rw [← colNormSq_eq]
  have e : (v a)ᴴ = F.ηᴴ * frobeniusLeftAction F.m (v a) := by
    conv_lhs => rw [← F.pointAdjoint_unit v hvsa a]
    unfold frobeniusPointAdjoint
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, Matrix.mul_assoc, F.unit_mul_self v hvL a]

include hvL hvsa in
/-- `R_u R_uᴴ y = ‖v‖⁻² y v` for `u = v / ‖v‖`. -/
theorem frobRight_colUnit_apply (a : Fin n) (y : Matrix X Unit ℂ) :
    frobRight F.m (colUnit (v a)) * (frobRight F.m (colUnit (v a)))ᴴ * y =
      ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m y * v a) := by
  set c : ℂ := ((Real.sqrt (colNormSq (v a)) : ℂ))⁻¹ with hc
  have hu : colUnit (v a) = c • v a := rfl
  have hcc : star c = c := by rw [hc, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hc2 : c * c = ((colNormSq (v a) : ℂ))⁻¹ := by
    rw [hc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (colNormSq_nonneg _)]
  rw [frobRight_conjTranspose F.laws F.std, Matrix.mul_assoc,
    frobRight_mul_eq (frobeniusPointAdjoint F.m F.η (colUnit (v a))) y, frobRight_mul_eq, hu]
  have hpa : frobeniusPointAdjoint F.m F.η (c • v a) = c • v a := by
    unfold frobeniusPointAdjoint
    rw [leftAction_smul, conjTranspose_smul, hcc, Matrix.smul_mul, hvsa, leftAction_unit F.laws]
  rw [hpa]
  simp only [Matrix.mul_smul, Matrix.smul_mul, leftAction_smul, smul_smul]
  rw [leftAction_leftAction F.laws, Matrix.mul_assoc, F.unit_mul_self v hvL a, hc2]

include hv0 hvL hvsa in
/-- **The centre column on a vector of the vacuum**: `μ (1 ⊗ Z) μᴴ y = |k|² Σ_a ‖v_a‖⁻² y v_a`. -/
theorem vacColumn_apply (k : ℂ) (Zf : Matrix X X ℂ)
    (hZ : Zf = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ) {y : Matrix X Unit ℂ} (hy : F.P 0 * y = y) :
    (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0))) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) *
        (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0)))ᴴ * y =
      (k * star k) • ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m y * v a) := by
  have hu0 : ∀ a, F.P 0 * colUnit (v a) = colUnit (v a) := fun a => by
    unfold colUnit; rw [Matrix.mul_smul, hv0]
  have hZ0 : F.P 0 * Zf = Zf := by
    rw [hZ, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← Matrix.mul_assoc, hu0]
  have hZ0' : Zf * F.P 0 = Zf := by
    have e := congrArg conjTranspose hZ0
    have hZh : Zfᴴ = Zf := by
      rw [hZ, conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [conjTranspose_mul, hZh, F.P_herm] at e
    exact e
  -- the middle: (P0 ⊗ P0)(1 ⊗ Z)(P0 ⊗ P0) = P0 ⊗ Z
  have hmid : (F.P 0 ⊗ₖ F.P 0) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) * (F.P 0 ⊗ₖ F.P 0) = F.P 0 ⊗ₖ Zf := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, F.P_idem, hZ0, hZ0']
  -- P0 ⊗ Z agrees with 1 ⊗ Z on mᴴ y
  have hkill : (F.P 0 ⊗ₖ Zf) * F.mᴴ * y = ((1 : Matrix X X ℂ) ⊗ₖ Zf) * F.mᴴ * y := by
    have hsplit : ((1 : Matrix X X ℂ) ⊗ₖ Zf) = ∑ g, F.P g ⊗ₖ Zf := by
      rw [← F.P_sum]
      ext p q
      simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    have hz : ∀ g, g ≠ 0 → (F.P g ⊗ₖ Zf) * F.mᴴ * y = 0 := fun g hg => by
      have e : F.P g ⊗ₖ Zf = (F.P g ⊗ₖ Zf) * (F.P g ⊗ₖ F.P 0) := by
        rw [← mul_kronecker_mul, F.P_idem, hZ0']
      rw [e]
      calc (F.P g ⊗ₖ Zf) * (F.P g ⊗ₖ F.P 0) * F.mᴴ * y = (F.P g ⊗ₖ Zf) * ((F.P g ⊗ₖ F.P 0) * F.mᴴ * y) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [F.kron_P_zero_mul_adjoint hg hy, Matrix.mul_zero]
    rw [hsplit, Matrix.sum_mul, Matrix.sum_mul, Finset.sum_eq_single (0 : G)]
    · intro g _ hg; exact hz g hg
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP0m : F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0) = F.m * (F.P 0 ⊗ₖ F.P 0) := by
    have e := F.fusion 0 0
    rw [add_zero] at e
    exact e
  have hsum := mul_kron_mul_eq_sum_frobRight (m := F.m) Zf (fun a => colUnit (v a)) hZ.symm
  -- the column on y
  have hval : F.m * ((1 : Matrix X X ℂ) ⊗ₖ Zf) * F.mᴴ * y =
      ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m y * v a) := by
    rw [hsum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => F.frobRight_colUnit_apply v hvL hvsa a y
  have hgrade : F.P 0 * (∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m y * v a)) =
      ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m y * v a) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul]
    congr 1
    have h := (F.mem_grade).mp (F.grade_mul ((F.mem_grade).mpr hy) ((F.mem_grade).mpr (hv0 a)))
    rw [add_zero] at h
    exact h
  have hM : (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0)) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) *
      (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0))ᴴ * y =
      ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m y * v a) := by
    rw [hP0m, conjTranspose_mul, conjTranspose_kronecker, F.P_herm]
    calc F.m * (F.P 0 ⊗ₖ F.P 0) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) * ((F.P 0 ⊗ₖ F.P 0) * F.mᴴ) * y
        = F.m * ((F.P 0 ⊗ₖ F.P 0) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) * (F.P 0 ⊗ₖ F.P 0)) * F.mᴴ * y := by
          simp only [Matrix.mul_assoc]
      _ = F.m * ((F.P 0 ⊗ₖ Zf) * F.mᴴ * y) := by rw [hmid]; simp only [Matrix.mul_assoc]
      _ = F.m * ((1 : Matrix X X ℂ) ⊗ₖ Zf) * F.mᴴ * y := by rw [hkill]; simp only [Matrix.mul_assoc]
      _ = _ := hval
  rw [conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hM, mul_comm (star k) k]

include hv0 hvL hvsa in
/-- **The squared norm of a unit is `|G| d`** when the centre column of the vacuum is `d⁻¹ P_0` and `|k|² = |G|`. -/
theorem colNormSq_unit_eq (k : ℂ) (hk : k * star k = (Fintype.card G : ℂ)) (Zf : Matrix X X ℂ)
    (hZ : Zf = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ) (d : ℝ) (hd : d ≠ 0)
    (hcol : (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0))) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) *
        (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0)))ᴴ = ((d : ℂ))⁻¹ • F.P 0)
    (hvne : ∀ a, v a ≠ 0) (b : Fin n) :
    (colNormSq (v b) : ℂ) = (Fintype.card G : ℂ) * (d : ℂ) := by
  have h1 := F.vacColumn_apply v hv0 hvL hvsa k Zf hZ (hv0 b)
  rw [hcol, Matrix.smul_mul, hv0, hk] at h1
  have h2 : ∑ a, ((colNormSq (v a) : ℂ))⁻¹ • (frobeniusLeftAction F.m (v b) * v a) =
      ((colNormSq (v b) : ℂ))⁻¹ • v b := by
    rw [Finset.sum_eq_single b]
    · rw [F.unit_mul_self v hvL b]
    · intro a _ hab
      rw [F.unit_mul_unit v hvL b a, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hab)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2, smul_smul] at h1
  have hn : (colNormSq (v b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (colNormSq_pos (hvne b)).ne'
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have h3 : (((d : ℂ))⁻¹ - (Fintype.card G : ℂ) * ((colNormSq (v b) : ℂ))⁻¹) • v b = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : ((d : ℂ))⁻¹ = (Fintype.card G : ℂ) * ((colNormSq (v b) : ℂ))⁻¹ := sub_eq_zero.mp h4
    have h7 : (d : ℂ) * (Fintype.card G : ℂ) * ((colNormSq (v b) : ℂ))⁻¹ = 1 := by
      rw [mul_assoc, ← h5, mul_inv_cancel₀ hd']
    rw [← (mul_inv_eq_one₀ hn).mp h7, mul_comm]
  · exact absurd h4 (hvne b)

include hv0 hvL hvsa hvc in
/-- **The part of a unit has dimension `d`** (Lemma 15.17): `dim (L_(v_a) C_0) = d`. -/
theorem finrank_centralPart_unit [Nonempty X] (k : ℂ) (hk : k * star k = (Fintype.card G : ℂ))
    (Zf : Matrix X X ℂ) (hZ : Zf = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ) (d : ℝ) (hd : d ≠ 0)
    (hcol : (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0))) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) *
        (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0)))ᴴ = ((d : ℂ))⁻¹ • F.P 0)
    (hvne : ∀ a, v a ≠ 0) (b : Fin n) :
    (Module.finrank ℂ (F.toMatchingCutAlgebra.centralPart (frobeniusLeftAction F.m (v b))) : ℂ) = d := by
  have hmem : frobeniusLeftAction F.m (v b) ∈ F.toMatchingCutAlgebra.part 0 :=
    F.leftAction_mem_part ((F.mem_grade).mpr (hv0 b))
  have hcen : F.toMatchingCutAlgebra.grading.Central (frobeniusLeftAction F.m (v b)) := by
    refine ⟨hmem, fun c hc => ?_⟩
    obtain ⟨y, hy, rfl⟩ := F.mem_part.mp hc
    have hy0 : F.P 0 * y = y := (F.mem_grade).mp hy
    change frobeniusLeftAction F.m (v b) * frobeniusLeftAction F.m y =
      frobeniusLeftAction F.m y * frobeniusLeftAction F.m (v b)
    rw [← leftAction_leftAction F.laws, ← leftAction_leftAction F.laws, hvc b y hy0]
  have hidem := F.leftAction_unit_idem v hvL b
  have h1 := F.toMatchingCutAlgebra.finrank_centralPart_eq_trace hcen hidem
  rw [h1]
  change (F.σ : ℂ) * (frobeniusLeftAction F.m (v b)).trace = d
  rw [← F.std, ← F.colNormSq_unit v hvL hvsa b, F.colNormSq_unit_eq v hv0 hvL hvsa k hk Zf hZ d hd hcol hvne b,
    ← mul_assoc, F.sigma_mul_card, one_mul]

end Units

section Blocks

variable {n : ℕ} (v : Fin n → Matrix X Unit ℂ)
  (hv0 : ∀ a, F.P 0 * v a = v a)
  (hvL : ∀ a b, frobeniusLeftAction F.m (v a) * frobeniusLeftAction F.m (v b) =
    if a = b then frobeniusLeftAction F.m (v a) else 0)
  (hvsa : ∀ a, (frobeniusLeftAction F.m (v a))ᴴ = frobeniusLeftAction F.m (v a))
  (hvc : ∀ a (y : Matrix X Unit ℂ), F.P 0 * y = y →
    frobeniusLeftAction F.m (v a) * y = frobeniusLeftAction F.m y * v a)
  (hvne : ∀ a, v a ≠ 0) (hsum : ∑ a, v a = F.η)

include hv0 hvc in
theorem unit_central (a : Fin n) : F.toMatchingCutAlgebra.grading.Central (frobeniusLeftAction F.m (v a)) := by
  refine ⟨F.leftAction_mem_part ((F.mem_grade).mpr (hv0 a)), fun c hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := F.mem_part.mp hc
  change frobeniusLeftAction F.m (v a) * frobeniusLeftAction F.m y =
    frobeniusLeftAction F.m y * frobeniusLeftAction F.m (v a)
  rw [← leftAction_leftAction F.laws, ← leftAction_leftAction F.laws, hvc a y ((F.mem_grade).mp hy)]

include hv0 hvL hvsa hvc hvne hsum in
/-- **Block units of the vacuum with parts of the block dimension** (Lemma 15.17): units with the centre column
`d⁻¹ P_0`, whose left multiplications span a set kept by the moves, are block units of the matching cut whose parts
all have dimension `d`. -/
theorem exists_blocks_of_column [Nonempty X]
    (hθ : ∀ g a, ∃ t : Fin n → ℂ, (F.toMatchingCutAlgebra.split g).theta (frobeniusLeftAction F.m (v a)) =
      ∑ b, t b • frobeniusLeftAction F.m (v b))
    (k : ℂ) (hk : k * star k = (Fintype.card G : ℂ))
    (Zf : Matrix X X ℂ) (hZ : Zf = ∑ a, colUnit (v a) * (colUnit (v a))ᴴ) (d : ℝ) (hd : d ≠ 0)
    (hcol : (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0))) * ((1 : Matrix X X ℂ) ⊗ₖ Zf) *
        (k • (F.P 0 * F.m * (F.P 0 ⊗ₖ F.P 0)))ᴴ = ((d : ℂ))⁻¹ • F.P 0) :
    ∃ Z₀ : CentralBlocks F.toMatchingCutAlgebra, Z₀.r = n ∧
      ∀ a, (Module.finrank ℂ (F.toMatchingCutAlgebra.centralPart (Z₀.p a)) : ℝ) = d := by
  have hne : ∀ a, frobeniusLeftAction F.m (v a) ≠ 0 := fun a h =>
    hvne a (by rw [← leftAction_unit F.laws (v a), h, Matrix.zero_mul])
  have hs : ∑ a, frobeniusLeftAction F.m (v a) = 1 := by
    rw [← leftAction_sum, hsum, leftAction_unit_one F.laws]
  refine ⟨CentralBlocks.ofUnits F.toMatchingCutAlgebra (fun a => frobeniusLeftAction F.m (v a))
    (F.unit_central v hv0 hvc) hvsa hvL hne hs hθ, rfl, fun a => ?_⟩
  have h := F.finrank_centralPart_unit v hv0 hvL hvsa hvc k hk Zf hZ d hd hcol hvne a
  exact_mod_cast h

end Blocks

end GradedFrobenius

end SymPlGH.Evaluation.Odd.Fine
