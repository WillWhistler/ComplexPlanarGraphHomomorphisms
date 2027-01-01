module

public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.BimDual

/-!
# Central elements of the reference as endomorphisms of the unit (Lemma 15.16)

See Lemmas 15.16 and 13.25 (left and right multiplication by a point).

For a central element `z` of the reference, `BimCat.centralUnit z` is the endomorphism of the unit
`K` given by multiplication by `z`. On every bimodule `X`:

* `mat_unitLeft`: its left action `z X` is the left action `l_X(z)`;
* `mat_unitRight`: its right action `X z` is the right action `r_X(z)`;
* `unitCommutes_iff`: `z X = X z` exactly when `l_X(z) = r_X(z)`;
* `centralUnit_comp`, `centralUnit_one`, `centralUnit_sum`: `z ↦ centralUnit z` is multiplicative,
  unital and additive, so complete families of orthogonal central projections of `K` give the
  idempotent, orthogonality and sum laws of the positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- Left multiplication by a central element is right multiplication by it. -/
theorem leftMat_eq_rightMat {z : K} (hz : ∀ a, z * a = a * z) : F.leftMat z = F.rightMat (op z) := by
  ext i j
  change F.τ (F.b i * (z * F.b j)) = F.τ (F.b i * (F.b j * unop (op z)))
  rw [unop_op, hz]

/-- **A central element of the reference as an endomorphism of the unit.** -/
def centralUnit (z : K) (hz : ∀ a, z * a = a * z) : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F) :=
  ofMat (M := unitObj F) (N := unitObj F) (F.leftMat z)
    (fun a => by
      change F.leftMat z * F.leftMat a = F.leftMat a * F.leftMat z
      rw [← map_mul, ← map_mul, hz])
    (fun b => by
      change F.leftMat z * F.rightMat b = F.rightMat b * F.leftMat z
      exact F.regular.commute z (unop b))

/-- The matrix of the unit endomorphism given by a central element `z` is the left multiplication
    matrix of `z`. -/
@[simp] theorem mat_centralUnit (z : K) (hz : ∀ a, z * a = a * z) :
    mat (centralUnit (F := F) z hz) = F.leftMat z := rfl

/-- **The left action of a central element** on a bimodule. -/
theorem mat_unitLeft (z : K) (hz : ∀ a, z * a = a * z) (X : BimCat F) :
    mat (unitLeft (centralUnit (F := F) z hz) X) = X.bim.left z := by
  unfold unitLeft
  simp only [mat_comp]
  change actL X * (bc (unitObj F) X).E *
      ((bc (unitObj F) X).Eᴴ * (F.regular.left z ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
        (bc (unitObj F) X).E) * (actL X * (bc (unitObj F) X).E)ᴴ = _
  have hr := (bc (unitObj F) X).range
  calc actL X * (bc (unitObj F) X).E *
        ((bc (unitObj F) X).Eᴴ * (F.regular.left z ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
          (bc (unitObj F) X).E) * (actL X * (bc (unitObj F) X).E)ᴴ
      = actL X * ((bc (unitObj F) X).E * (bc (unitObj F) X).Eᴴ) *
          (F.regular.left z ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
          ((bc (unitObj F) X).E * (bc (unitObj F) X).Eᴴ) * (actL X)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = X.bim.left z := by
        rw [hr]
        change actL X * F.regular.balancing X.bim F.toSeparability *
          (F.regular.left z ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) *
          F.regular.balancing X.bim F.toSeparability * (actL X)ᴴ = _
        rw [actL_bal, actL_left, Matrix.mul_assoc (X.bim.left z) (actL X), actL_bal,
          Matrix.mul_assoc, actL_mul_adj, Matrix.mul_one]

/-- **The right action of a central element** on a bimodule. -/
theorem mat_unitRight (z : K) (hz : ∀ a, z * a = a * z) (X : BimCat F) :
    mat (unitRight (centralUnit (F := F) z hz) X) = X.bim.right (op z) := by
  unfold unitRight
  simp only [mat_comp]
  change actR X * (bc X (unitObj F)).E *
      ((bc X (unitObj F)).Eᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ F.regular.left z) *
        (bc X (unitObj F)).E) * (actR X * (bc X (unitObj F)).E)ᴴ = _
  have hr := (bc X (unitObj F)).range
  have hl : F.regular.left z = F.regular.right (op z) := leftMat_eq_rightMat hz
  calc actR X * (bc X (unitObj F)).E *
        ((bc X (unitObj F)).Eᴴ * ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ F.regular.left z) *
          (bc X (unitObj F)).E) * (actR X * (bc X (unitObj F)).E)ᴴ
      = actR X * ((bc X (unitObj F)).E * (bc X (unitObj F)).Eᴴ) *
          ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ F.regular.left z) *
          ((bc X (unitObj F)).E * (bc X (unitObj F)).Eᴴ) * (actR X)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = X.bim.right (op z) := by
        rw [hr, hl]
        change actR X * X.bim.balancing F.regular F.toSeparability *
          ((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ F.regular.right (op z)) *
          X.bim.balancing F.regular F.toSeparability * (actR X)ᴴ = _
        rw [actR_bal, actR_right, Matrix.mul_assoc (X.bim.right (op z)) (actR X), actR_bal,
          Matrix.mul_assoc, actR_mul_adj, Matrix.mul_one]

/-- **A central element commutes with a bimodule** exactly when its two actions agree. -/
theorem unitCommutes_iff (z : K) (hz : ∀ a, z * a = a * z) (X : BimCat F) :
    UnitCommutes (centralUnit (F := F) z hz) X ↔ X.bim.left z = X.bim.right (op z) := by
  constructor
  · intro h
    have e := congrArg mat h
    change mat (unitLeft (centralUnit (F := F) z hz) X) =
      mat (unitRight (centralUnit (F := F) z hz) X) at e
    rwa [mat_unitLeft, mat_unitRight] at e
  · intro h
    apply mat_injective
    change mat (unitLeft (centralUnit (F := F) z hz) X) =
      mat (unitRight (centralUnit (F := F) z hz) X)
    rw [mat_unitLeft, mat_unitRight, h]

/-- The unit endomorphism of a product of central elements is the composite. -/
theorem centralUnit_comp (z w : K) (hz : ∀ a, z * a = a * z) (hw : ∀ a, w * a = a * w) :
    centralUnit (F := F) z hz ≫ centralUnit w hw =
      centralUnit (w * z) (fun a => by rw [mul_assoc, hz, ← mul_assoc, hw, mul_assoc]) := by
  apply mat_injective
  simp only [mat_comp, mat_centralUnit, map_mul]

/-- The unit endomorphism of `1` is the identity. -/
theorem centralUnit_one : centralUnit (F := F) 1 (fun a => by rw [one_mul, mul_one]) = 𝟙 _ := by
  apply mat_injective
  simp only [mat_centralUnit, map_one, mat_id]

/-- The unit endomorphism of a finite sum of central elements is the sum. -/
theorem centralUnit_sum {ι : Type} (s : Finset ι) (z : ι → K) (hz : ∀ i a, z i * a = a * z i) :
    ∑ i ∈ s, centralUnit (F := F) (z i) (hz i) =
      centralUnit (∑ i ∈ s, z i) (fun a => by rw [Finset.sum_mul, Finset.mul_sum]; simp only [hz]) := by
  apply mat_injective
  change matLinear _ _ (∑ i ∈ s, centralUnit (F := F) (z i) (hz i)) = _
  rw [map_sum]
  simp only [mat_centralUnit, map_sum]
  rfl

/-- The unit endomorphism of `0` is zero. -/
theorem centralUnit_zero : centralUnit (F := F) 0 (fun a => by rw [zero_mul, mul_zero]) = 0 := by
  apply mat_injective
  simp only [mat_centralUnit, map_zero, mat_zero]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
