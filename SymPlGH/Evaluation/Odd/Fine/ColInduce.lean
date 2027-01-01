module

public import SymPlGH.Evaluation.Odd.Fine.ChainReference

/-!
# Inducing maps of openings along a column map of references (Lemma 15.17)

Lemma 15.17, Lemma 13.19 (the opening `K ⊗ Y`).

Let `(m, η)` and `(m', η')` be special dagger Frobenius algebras and `K` a column map that is
multiplicative, unital and compatible with the point adjoints (the data of `colStarAlgHom`). A map
`f : K ⊗ Y → K ⊗ Z` commuting with the left multiplications (`LeftLin`) is the sum of right
multiplications by its values at the unit, `f = ∑ R_(f(η ⊗ y))_z ⊗ E_zy` (`eq_sum_frobRight`). Its
induced map is `indMat K f = ∑ R'_(K f(η ⊗ y)_z) ⊗ E_zy`:

* `indMat_wire`: `indMat K f (K ⊗ 1) = (K ⊗ 1) f`;
* `leftLin_indMat`: it commutes with the left multiplications of the bigger algebra;
* `eq_zero_of_leftLin_wire`: a left-linear map vanishing on the range of `K ⊗ 1` is zero (the range
  contains `η' ⊗ Y` since `K η = η'`); hence `indMat_mul`, `indMat_one`, `indMat_conjTranspose`;
* `indMat_injective`: when `Kᴴ K = c · 1` with `c ≠ 0`, induction is injective.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Rep

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **Commuting with the left multiplications.** -/
def LeftLin (m : Matrix X (X × X) ℂ) (f : Matrix (X × Z) (X × Y) ℂ) : Prop :=
  ∀ a : Matrix X Unit ℂ, f * (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Y Y ℂ)) =
    (frobeniusLeftAction m a ⊗ₖ (1 : Matrix Z Z ℂ)) * f

/-- The block of `f` at the carrier labels `z, y`. -/
def blockAt (f : Matrix (X × Z) (X × Y) ℂ) (z : Z) (y : Y) : Matrix X X ℂ :=
  Matrix.of fun x x' => f (x, z) (x', y)

/-- The value of `f` at `η ⊗ e_y`, its `z` component. -/
def fcol (η : Matrix X Unit ℂ) (f : Matrix (X × Z) (X × Y) ℂ) (z : Z) (y : Y) : Matrix X Unit ℂ :=
  blockAt f z y * η

/-- A matrix on `X × Z` by `X × Y` is the sum of its blocks tensored with matrix units. -/
theorem eq_sum_blockAt (f : Matrix (X × Z) (X × Y) ℂ) :
    f = ∑ y, ∑ z, blockAt f z y ⊗ₖ Matrix.single z y (1 : ℂ) := by
  ext ⟨x, z⟩ ⟨x', y⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, blockAt, of_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun z' _ => by simp [hb]) (by simp),
    Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The blocks of a left-linear matrix commute with the Frobenius left actions. -/
theorem blockAt_comm {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) (z : Z) (y : Y) (a : Matrix X Unit ℂ) :
    blockAt f z y * frobeniusLeftAction m a = frobeniusLeftAction m a * blockAt f z y := by
  ext x x'
  have := congrFun (congrFun (hf a) (x, z)) (x', y)
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  simpa [blockAt, Matrix.mul_apply] using this

include laws in
/-- **A left-linear map is the sum of right multiplications by its values at the unit.** -/
theorem eq_sum_frobRight {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) :
    f = ∑ y, ∑ z, frobRight m (fcol η f z y) ⊗ₖ Matrix.single z y (1 : ℂ) := by
  conv_lhs => rw [eq_sum_blockAt f]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [fcol, ← eq_frobRight_of_comm laws _ (blockAt_comm hf z y)]

include laws in
/-- A right Frobenius multiplication tensored with a matrix unit is left-linear. -/
theorem leftLin_frobRight_kron (b : Matrix X Unit ℂ) (z : Z) (y : Y) :
    LeftLin m (frobRight m b ⊗ₖ Matrix.single z y (1 : ℂ)) := by
  intro a
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    leftAction_mul_frobRight laws]

/-- Left-linear matrices are closed under finite sums. -/
theorem leftLin_sum {ι : Type} (s : Finset ι) (g : ι → Matrix (X × Z) (X × Y) ℂ) (h : ∀ i ∈ s, LeftLin m (g i)) :
    LeftLin m (∑ i ∈ s, g i) := by
  intro a
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi a

end Rep

section Induce

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ} {m' : Matrix X' (X' × X') ℂ} {η' : Matrix X' Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) (laws' : SpecialDaggerFrobeniusMatrix m' η' 1)
  (K : Matrix X' X ℂ)
  (hmul : ∀ a b : Matrix X Unit ℂ, K * (frobeniusLeftAction m a * b) = frobeniusLeftAction m' (K * a) * (K * b))
  (hunit : K * η = η')
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- **The induced map.** -/
def indMat (m' : Matrix X' (X' × X') ℂ) (η : Matrix X Unit ℂ) (K : Matrix X' X ℂ) (f : Matrix (X × Z) (X × Y) ℂ) :
    Matrix (X' × Z) (X' × Y) ℂ :=
  ∑ y, ∑ z, frobRight m' (K * fcol η f z y) ⊗ₖ Matrix.single z y (1 : ℂ)

include hmul in
/-- `R'_(K a) K = K R_a`. -/
theorem frobRight_col (a : Matrix X Unit ℂ) : frobRight m' (K * a) * K = K * frobRight m a := by
  apply matrix_ext_cols'
  intro b
  rw [Matrix.mul_assoc, ← leftAction_mul_eq_frobRight_mul, ← hmul, Matrix.mul_assoc,
    ← leftAction_mul_eq_frobRight_mul]
where
  matrix_ext_cols' {A B : Matrix X' X ℂ} (h : ∀ b : Matrix X Unit ℂ, A * b = B * b) : A = B := by
    ext i j
    have := congrFun (congrFun (h (Matrix.of fun i' _ => if i' = j then 1 else 0)) i) ()
    simpa [Matrix.mul_apply] using this

include laws hmul in
/-- **`indMat K f (K ⊗ 1) = (K ⊗ 1) f`.** -/
theorem indMat_wire {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) :
    indMat m' η K f * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = (K ⊗ₖ (1 : Matrix Z Z ℂ)) * f := by
  conv_rhs => rw [eq_sum_frobRight laws hf]
  unfold indMat
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, frobRight_col K hmul]

include laws' in
/-- The induced matrix is left-linear over the target reference. -/
theorem leftLin_indMat (f : Matrix (X × Z) (X × Y) ℂ) : LeftLin m' (indMat m' η K f) :=
  leftLin_sum _ _ fun y _ => leftLin_sum _ _ fun z _ => leftLin_frobRight_kron laws' _ z y

/-- The basis column at `x`. -/
def basisCol (x : X') : Matrix X' Unit ℂ := Matrix.of fun i _ => if i = x then 1 else 0

include laws' hunit in
/-- **A left-linear map vanishing on the range of `K ⊗ 1` is zero.** -/
theorem eq_zero_of_leftLin_wire {G : Matrix (X' × Z) (X' × Y) ℂ} (hG : LeftLin m' G)
    (h0 : G * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = 0) : G = 0 := by
  ext ⟨x, z⟩ ⟨x', y⟩
  have hcol : ∀ v : Matrix Y Unit ℂ, G * (η' ⊗ₖ v) = 0 := by
    intro v
    rw [← hunit, show (K * η) ⊗ₖ v = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * (η ⊗ₖ v) by
      rw [← mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  set ey : Matrix Y Unit ℂ := Matrix.of fun i _ => if i = y then 1 else 0
  have hb : basisCol x' ⊗ₖ ey = (frobeniusLeftAction m' (basisCol x') ⊗ₖ (1 : Matrix Y Y ℂ)) * (η' ⊗ₖ ey) := by
    rw [← mul_kronecker_mul, leftAction_unit laws', Matrix.one_mul]
  have := congrFun (congrFun (show G * (basisCol x' ⊗ₖ ey) = 0 by
    rw [hb, ← Matrix.mul_assoc, hG, Matrix.mul_assoc, hcol, Matrix.mul_zero]) (x, z)) ((), ())
  simpa [Matrix.mul_apply, basisCol, ey, kroneckerMap_apply, Fintype.sum_prod_type] using this

/-- Left-linear matrices are closed under products. -/
theorem leftLin_mul {f : Matrix (X × Z) (X × Y) ℂ} {g : Matrix (X × W) (X × Z) ℂ} (hf : LeftLin m f)
    (hg : LeftLin m g) : LeftLin m (g * f) := by
  intro a
  rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]

/-- The identity is left-linear. -/
theorem leftLin_one : LeftLin m (1 : Matrix (X × Y) (X × Y) ℂ) := by
  intro a; rw [Matrix.one_mul, Matrix.mul_one]

/-- Left-linear matrices are closed under differences. -/
theorem leftLin_sub {f g : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) (hg : LeftLin m g) : LeftLin m (f - g) := by
  intro a; rw [Matrix.sub_mul, Matrix.mul_sub, hf, hg]

include laws laws' hmul hunit in
/-- **Induction is multiplicative.** -/
theorem indMat_mul {f : Matrix (X × Z) (X × Y) ℂ} {g : Matrix (X × W) (X × Z) ℂ} (hf : LeftLin m f)
    (hg : LeftLin m g) : indMat m' η K (g * f) = indMat m' η K g * indMat m' η K f := by
  have h := eq_zero_of_leftLin_wire laws' K hunit
    (leftLin_sub (leftLin_indMat laws' K (η := η) (g * f))
      (leftLin_mul (leftLin_indMat laws' K (η := η) f) (leftLin_indMat laws' K (η := η) g)))
    (by rw [Matrix.sub_mul, indMat_wire laws K hmul (leftLin_mul hf hg), Matrix.mul_assoc (indMat m' η K g),
      indMat_wire laws K hmul hf, ← Matrix.mul_assoc (indMat m' η K g), indMat_wire laws K hmul hg,
      Matrix.mul_assoc, sub_self])
  exact sub_eq_zero.mp h

include laws laws' hmul hunit in
/-- **Induction is unital.** -/
theorem indMat_one : indMat m' η K (1 : Matrix (X × Y) (X × Y) ℂ) = 1 := by
  have h := eq_zero_of_leftLin_wire laws' K hunit
    (leftLin_sub (leftLin_indMat laws' K (η := η) (1 : Matrix (X × Y) (X × Y) ℂ)) (leftLin_one (Y := Y)))
    (by rw [Matrix.sub_mul, indMat_wire laws K hmul (leftLin_one (Y := Y)), Matrix.one_mul, Matrix.mul_one,
      sub_self])
  exact sub_eq_zero.mp h

/-- For a special dagger Frobenius reference, adjoints of left-linear matrices are left-linear. -/
theorem leftLin_conjTranspose_of (laws₀ : SpecialDaggerFrobeniusMatrix m η 1) {f : Matrix (X × Z) (X × Y) ℂ}
    (hf : LeftLin m f) : LeftLin m fᴴ := by
  intro a
  have h := congrArg conjTranspose (hf (frobeniusPointAdjoint m η a))
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    leftAction_conjTranspose laws₀, pointAdjoint_double laws₀] at h
  exact h.symm

variable (std : ∀ a : Matrix X Unit ℂ, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace)
  (std' : ∀ a : Matrix X' Unit ℂ, (η'ᴴ * a) () () = (frobeniusLeftAction m' a).trace)
  (hstar : ∀ a : Matrix X Unit ℂ,
    K * ((frobeniusLeftAction m a)ᴴ * η) = (frobeniusLeftAction m' (K * a))ᴴ * η')

include laws laws' hmul hunit std std' hstar in
/-- **Induction preserves adjoints.** -/
theorem indMat_conjTranspose {f : Matrix (X × Z) (X × Y) ℂ} (hf : LeftLin m f) :
    indMat m' η K fᴴ = (indMat m' η K f)ᴴ := by
  have hfa := leftLin_conjTranspose_of laws hf
  have hia := leftLin_conjTranspose_of laws' (leftLin_indMat laws' K (η := η) f)
  have hwire : (indMat m' η K f)ᴴ * (K ⊗ₖ (1 : Matrix Z Z ℂ)) = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * fᴴ := by
    conv_rhs => rw [eq_sum_frobRight laws hf]
    unfold indMat
    simp only [conjTranspose_sum, conjTranspose_kronecker, Matrix.conjTranspose_single, star_one,
      Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      frobRight_conjTranspose laws' std', frobRight_conjTranspose laws std, frobeniusPointAdjoint,
      frobeniusPointAdjoint, ← hstar, frobRight_col K hmul]
  have h := eq_zero_of_leftLin_wire laws' K hunit (leftLin_sub (leftLin_indMat laws' K (η := η) fᴴ) hia)
    (by rw [Matrix.sub_mul, indMat_wire laws K hmul hfa, hwire, sub_self])
  exact sub_eq_zero.mp h

include laws hmul in
/-- **Induction is injective** when `Kᴴ K` is a nonzero multiple of the identity. -/
theorem indMat_injective (c : ℂ) (hc : c ≠ 0) (hK : Kᴴ * K = c • 1) {f g : Matrix (X × Z) (X × Y) ℂ}
    (hf : LeftLin m f) (hg : LeftLin m g) (h : indMat m' η K f = indMat m' η K g) : f = g := by
  have hw : (K ⊗ₖ (1 : Matrix Z Z ℂ)) * f = (K ⊗ₖ (1 : Matrix Z Z ℂ)) * g := by
    rw [← indMat_wire laws K hmul hf, ← indMat_wire laws K hmul hg, h]
  have hKK : (K ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (K ⊗ₖ (1 : Matrix Z Z ℂ)) = c • 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hK, smul_kronecker,
      one_kronecker_one]
  have := congrArg (fun M => (K ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * M) hw
  simp only [← Matrix.mul_assoc, hKK, Matrix.smul_mul, Matrix.one_mul] at this
  exact smul_right_injective _ hc this

end Induce

end SymPlGH.Evaluation.Odd.Fine
