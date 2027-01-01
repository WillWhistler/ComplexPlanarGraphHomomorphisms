module

public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# The passing components of the reference (Section 15)

Lemma 15.16 (`F(P_0)(1)` is the sum over `k` of `z_k δ_k` with `z_k`
central projections of sum one, which pass every word; the unit is split by minimal nonzero central
projections passing every strand. These exist and sum to one by splitting in the finite-dimensional
centre) and Section 44 (one corner per component).

A central self-adjoint idempotent `z` of the reference passing a family of carriers
(`PassingProj`: its right action on every opening is its left action) is a passing projection. The
identity passes (`passingProj_one`) and passing projections are closed under products
(`PassingProj.mul`). A nonzero passing projection of least rank is a **passing component**: every
passing projection `q` has `q z = z` or `q z = 0` (`exists_passingComponent`), because `q z` is a
passing projection below `z`, and a projection below `z` of the same rank is `z`
(`proj_eq_of_le_of_rank`). Its orthonormal coordinates `V` give a corner
(`exists_cornerData`). A passing projection passes the carrier literally on the vector `z η`
(`passingProj_seed`): the passage sends `zη ⊗ y` to `y ⊗ zη` whenever it sends `η ⊗ y` to `y ⊗ η`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Rank

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **A projection below another of the same rank is equal to it.** -/
theorem proj_eq_of_le_of_rank {w z : Matrix X X ℂ} (hw : w * w = w) (hwa : wᴴ = w) (hza : zᴴ = z)
    (le : z * w = w) (rk : w.rank = z.rank) : w = z := by
  have hle : LinearMap.range w.mulVecLin ≤ LinearMap.range z.mulVecLin := by
    rw [← le, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]; exact rk)
  have fix : w * z = z := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have hm : z *ᵥ Pi.single j 1 ∈ LinearMap.range w.mulVecLin := by
      rw [heq]; exact ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := hm
    change w *ᵥ u = _ at hu
    rw [← Matrix.mulVec_mulVec, ← hu, Matrix.mulVec_mulVec, hw]
  have wz : w * z = w := by
    have e := congrArg conjTranspose le
    rwa [conjTranspose_mul, hwa, hza] at e
  rw [← wz, fix]

end Rank

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {J : Type} {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
  (c : ∀ j, Matrix (Y j × X) (X × Y j) ℂ)

variable (m η) in
/-- **A passing projection**: a central self-adjoint idempotent of the reference whose right action
on the opening of every carrier is its left action. -/
structure PassingProj (z : Matrix X X ℂ) : Prop where
  mem : z ∈ regularAlg m laws
  idem : z * z = z
  adj : zᴴ = z
  central : ∀ T ∈ regularAlg m laws, z * T = T * z
  pass : ∀ j, PassesCarrier m η (c j) z

variable {laws c}

include laws in
/-- If every passage `c j` is an isometry, the identity is a passing projection. -/
theorem passingProj_one (cu : ∀ j, (c j)ᴴ * c j = 1) : PassingProj m η laws c 1 :=
  ⟨one_mem _, Matrix.mul_one 1, conjTranspose_one, fun T _ => by rw [Matrix.one_mul, Matrix.mul_one],
    fun j => by
      unfold PassesCarrier
      rw [openedRight_one laws (cu j), one_kronecker_one]⟩

/-- Products of passing projections are passing. -/
theorem PassingProj.mul (cu' : ∀ j, c j * (c j)ᴴ = 1) {q z : Matrix X X ℂ}
    (hq : PassingProj m η laws c q) (hz : PassingProj m η laws c z) :
    PassingProj m η laws c (q * z) where
  mem := mul_mem hq.mem hz.mem
  idem := by
    calc q * z * (q * z) = q * (z * q) * z := by simp only [Matrix.mul_assoc]
      _ = q * (q * z) * z := by rw [hz.central q hq.mem]
      _ = q * q * (z * z) := by simp only [Matrix.mul_assoc]
      _ = q * z := by rw [hq.idem, hz.idem]
  adj := by rw [conjTranspose_mul, hq.adj, hz.adj, hz.central q hq.mem]
  central T hT := by
    rw [Matrix.mul_assoc, hz.central T hT, ← Matrix.mul_assoc, hq.central T hT, Matrix.mul_assoc]
  pass j := by
    unfold PassesCarrier
    rw [openedRight_mul laws (cu' j) hq.mem, hz.pass j, hq.pass j, ← mul_kronecker_mul,
      Matrix.mul_one, hz.central q hq.mem]

include laws in
/-- **A passing component**: a nonzero passing projection below which every passing projection is
`0` or the whole component. -/
theorem exists_passingComponent [Nonempty X] (cu : ∀ j, (c j)ᴴ * c j = 1)
    (cu' : ∀ j, c j * (c j)ᴴ = 1) :
    ∃ z, PassingProj m η laws c z ∧ z ≠ 0 ∧
      ∀ q, PassingProj m η laws c q → q * z = z ∨ q * z = 0 := by
  classical
  have ex : ∃ n, ∃ z, PassingProj m η laws c z ∧ z ≠ 0 ∧ z.rank = n :=
    ⟨_, 1, passingProj_one cu, one_ne_zero, rfl⟩
  obtain ⟨z, hz, hz0, hzr⟩ := Nat.find_spec ex
  refine ⟨z, hz, hz0, fun q hq => ?_⟩
  by_cases h0 : q * z = 0
  · exact Or.inr h0
  left
  have hw := hq.mul cu' hz
  have le : z * (q * z) = q * z := by
    calc z * (q * z) = z * q * z := (Matrix.mul_assoc _ _ _).symm
      _ = q * z * z := by rw [hz.central q hq.mem]
      _ = q * z := by rw [Matrix.mul_assoc, hz.idem]
  have r1 : (q * z).rank ≤ z.rank := Matrix.rank_mul_le_right _ _
  have r2 : Nat.find ex ≤ (q * z).rank := Nat.find_min' ex ⟨q * z, hw, h0, rfl⟩
  exact proj_eq_of_le_of_rank hw.idem hw.adj hz.adj le (by omega)

include laws in
/-- **A passing projection passes the carrier literally on `z η`**, when the carrier passes the unit
`η` literally. -/
theorem passingProj_seed {Y' : Type} [Fintype Y'] [DecidableEq Y'] {c' : Matrix (Y' × X) (X × Y') ℂ}
    (cu' : c' * c'ᴴ = 1) {z : Matrix X X ℂ} (pass : PassesCarrier m η c' z)
    (unit : MatrixPassNatural unitCarrierPassage c' η) :
    MatrixPassNatural unitCarrierPassage c' (z * η) := by
  have e : ((1 : Matrix Y' Y' ℂ) ⊗ₖ frobRight m (z * η)) * c' = c' * (z ⊗ₖ (1 : Matrix Y' Y' ℂ)) := by
    unfold PassesCarrier openedRight at pass
    rw [← pass, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cu', Matrix.one_mul]
  have Rs : frobRight m (z * η) * η = z * η := by
    rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction m η = 1 from laws.leftUnit,
      Matrix.one_mul]
  unfold MatrixPassNatural at unit ⊢
  calc c' * ((z * η) ⊗ₖ (1 : Matrix Y' Y' ℂ))
      = c' * (z ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (η ⊗ₖ (1 : Matrix Y' Y' ℂ)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
    _ = ((1 : Matrix Y' Y' ℂ) ⊗ₖ frobRight m (z * η)) * (c' * (η ⊗ₖ (1 : Matrix Y' Y' ℂ))) := by
        rw [← e, Matrix.mul_assoc]
    _ = ((1 : Matrix Y' Y' ℂ) ⊗ₖ (z * η)) * unitCarrierPassage := by
        rw [unit, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Rs]
        rfl

end SymPlGH.Evaluation.Odd.Fine
