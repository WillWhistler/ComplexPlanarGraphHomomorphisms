module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtCalc

/-!
# Coordinates of the range of an even projection

For signed coordinates read through an isometry (the generation isometries of the proof of Lemma 15.72, *the calculus
of the lifts*), the coordinates of an object are those of the range of an even projection in the coordinates of a
word of the generating wire.

* `exists_range_isometry`: a self-adjoint idempotent `Q` is `V V^*` for an isometry `V` from `ℂ^r`;
* `exists_even_range`: an even projection is `V V^*` for an isometry `V` from a super space `ℂ^{p|q}`, carrying
  the parity of the super space to the parity of the coordinates.

Paper: Theorem 13.32(a) (ranges go to ranges); the proof of Lemma 15.72 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix
open scoped Matrix Kronecker ComplexOrder

section Range

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A projection is `V V^*` for an isometry `V`** from the coordinates of its range. -/
theorem exists_range_isometry {Q : Matrix n n ℂ} (hh : Qᴴ = Q) (hi : Q * Q = Q) :
    ∃ (r : ℕ) (V : Matrix n (Fin r) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = Q := by
  have hH : Q.IsHermitian := hh
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hUu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUu' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hsp : star U * Q * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [hU, Unitary.coe_star, star_star] using this
  have hQ : Q = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    rw [← hsp]
    calc Q = (U * star U) * Q * (U * star U) := by rw [hUu', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hsq : diagonal (RCLike.ofReal ∘ hH.eigenvalues) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues : n → ℂ) := by
    rw [← hsp]
    calc star U * Q * U * (star U * Q * U) = star U * (Q * (U * star U) * Q) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUu', Matrix.mul_one, hi]
  have hev : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
    have := congrFun (congrFun hsq i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply] at this
    have h2 : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast this
    have h3 : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let s := {i // hH.eigenvalues i = 1}
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, Matrix.of fun i j => U i (e.symm j).1, ?_, ?_⟩
  · ext j j'
    have h := congrFun (congrFun hUu (e.symm j).1) (e.symm j').1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [h]
    by_cases hjj : j = j'
    · subst hjj; simp
    · have : (e.symm j).1 ≠ (e.symm j').1 := fun h' => hjj (e.symm.injective (Subtype.ext h'))
      simp [hjj, this]
  · ext i i'
    refine Eq.trans ?_ (congrFun (congrFun hQ i) i').symm
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.star_apply,
      Matrix.diagonal_apply, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [show (∑ j, U i (e.symm j).1 * star (U i' (e.symm j).1)) = ∑ a : s, U i a.1 * star (U i' a.1) from
      e.symm.sum_comp (fun a : s => U i a.1 * star (U i' a.1))]
    rw [← Finset.sum_subtype (Finset.univ.filter fun a => hH.eigenvalues a = 1) (p := fun a => hH.eigenvalues a = 1)
      (fun a => by simp) (fun a => U i a * star (U i' a)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases hev a with h | h <;> simp [h]

/-- The parity of a super space `ℂ^{p|q}`. -/
def sumPar (rp rn : ℕ) : Fin rp ⊕ Fin rn → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)

theorem parityOpS_sumPar (rp rn : ℕ) :
    parityOpS (sumPar rp rn) = Matrix.fromBlocks 1 0 0 (-1) := by
  ext (i | i) (j | j) <;> simp [parityOpS, sumPar, Matrix.diagonal_apply, Matrix.one_apply, zmod2_val_one] <;>
    split_ifs <;> simp

/-- **An even projection is `V V^*` for an isometry `V` from a super space** `ℂ^{p|q}`, carrying the parity of the
super space to the parity of the coordinates. -/
theorem exists_even_range (par : n → ZMod 2) {Q : Matrix n n ℂ} (hh : Qᴴ = Q) (hi : Q * Q = Q)
    (he : Q * parityOpS par = parityOpS par * Q) :
    ∃ (rp rn : ℕ) (V : Matrix n (Fin rp ⊕ Fin rn) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = Q ∧
      parityOpS par * V = V * parityOpS (sumPar rp rn) := by
  set D := parityOpS par with hD
  let Dp : Matrix n n ℂ := diagonal fun i => if par i = 0 then 1 else 0
  have hDp : Dp = (1 / 2 : ℂ) • (1 + D) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases scZmod2_cases (par i) with h | h <;> simp [Dp, hD, parityOpS, h, zmod2_val_one] <;> norm_num
    · simp [Dp, hD, parityOpS, Matrix.diagonal_apply, Matrix.one_apply, hij]
  have hDpH : Dpᴴ = Dp := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; by_cases h : par i = 0 <;> simp [h]
  have hDpI : Dp * Dp = Dp := by
    simp only [Dp, Matrix.diagonal_mul_diagonal]; congr 1; funext i; by_cases h : par i = 0 <;> simp [h]
  have hDDp : D * Dp = Dp := by
    ext i j
    simp only [hD, parityOpS, Dp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h1 h2 <;> simp_all
  have hQDp : Q * Dp = Dp * Q := by
    rw [hDp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, he]
  have hQDm : Q * (1 - Dp) = (1 - Dp) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQDp]
  have hDmH : (1 - Dp)ᴴ = 1 - Dp := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDpH]
  have hDmI : (1 - Dp) * (1 - Dp) = 1 - Dp := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hDpI]; abel
  have hDDm : D * (1 - Dp) = -(1 - Dp) := by
    have hD2 : D = (2 : ℂ) • Dp - 1 := by
      rw [hDp, smul_smul]; norm_num
    rw [hD2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hDpI]
    rw [two_smul]; abel
  -- the two parts
  have hQpH : (Q * Dp)ᴴ = Q * Dp := by rw [Matrix.conjTranspose_mul, hDpH, hh, hQDp]
  have hQpI : Q * Dp * (Q * Dp) = Q * Dp := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dp, ← hQDp, Matrix.mul_assoc, hDpI, ← Matrix.mul_assoc, hi]
  have hQmH : (Q * (1 - Dp))ᴴ = Q * (1 - Dp) := by rw [Matrix.conjTranspose_mul, hDmH, hh, hQDm]
  have hQmI : Q * (1 - Dp) * (Q * (1 - Dp)) = Q * (1 - Dp) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Dp), ← hQDm, Matrix.mul_assoc, hDmI, ← Matrix.mul_assoc, hi]
  obtain ⟨rp, Vp, hVp1, hVp2⟩ := exists_range_isometry hQpH hQpI
  obtain ⟨rm, Vm, hVm1, hVm2⟩ := exists_range_isometry hQmH hQmI
  have hVpQ : Q * Dp * Vp = Vp := by rw [← hVp2, Matrix.mul_assoc, hVp1, Matrix.mul_one]
  have hVmQ : Q * (1 - Dp) * Vm = Vm := by rw [← hVm2, Matrix.mul_assoc, hVm1, Matrix.mul_one]
  have hPM : Q * Dp * (Q * (1 - Dp)) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dp, ← hQDp, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hDpI,
      sub_self, Matrix.mul_zero, Matrix.mul_zero]
  have hcross : Vpᴴ * Vm = 0 := by
    rw [← hVpQ, ← hVmQ, Matrix.conjTranspose_mul, hQpH]
    calc Vpᴴ * (Q * Dp) * (Q * (1 - Dp) * Vm) = Vpᴴ * (Q * Dp * (Q * (1 - Dp))) * Vm := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPM, Matrix.mul_zero, Matrix.zero_mul]
  have hcross' : Vmᴴ * Vp = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose Vp, ← Matrix.conjTranspose_mul, hcross, Matrix.conjTranspose_zero]
  refine ⟨rp, rm, Matrix.fromCols Vp Vm, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols, hVp1, hVm1, hcross,
      hcross', Matrix.fromBlocks_one]
  · rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows, hVp2, hVm2,
      ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  · rw [Matrix.mul_fromCols, parityOpS_sumPar, Matrix.fromCols_mul_fromBlocks]
    have h1 : D * Vp = Vp := by
      rw [← hVpQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc Q, hDDp]
    have h2 : D * Vm = -Vm := by
      rw [← hVmQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc Q, hDDm, Matrix.mul_neg,
        Matrix.neg_mul]
    rw [h1, h2]
    simp

end Range

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
