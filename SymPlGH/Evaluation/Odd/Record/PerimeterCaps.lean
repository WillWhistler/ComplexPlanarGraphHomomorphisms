module

public import SymPlGH.Evaluation.Odd.Record.ChainGrow
public import SymPlGH.Evaluation.Odd.States.MidOperator

/-!
# A cap on the perimeter state is tested by a reduced operator

See Section 15. In the calculus of values at the unit the cap layer
`1_l ⊗ κ ⊗ 1_r` acts as the loop `c_l^{-1}(I_l ⊗ κ)c_l` on `F(l u)`, extended by the identity on `r`
(`growOp`). The passage `c_l` is invertible, so the layer kills a state exactly when `I_l ⊗ κ` kills
the state passed through `l` (`loopMap_mulVec_eq_zero_iff`), slice by slice in `r`
(`extendRight_mulVec_eq_zero_iff`). Read in `ℂ` this is the vanishing of `(1 ⊗ κ ⊗ 1)` on the
passed state, so a trace test against its reduced operator on `R × Y_κ`
(`onSecond_slices_eq_zero_iff`, with `midApply_eq_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)
variable {Y W W' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype W'] [DecidableEq W'] [Fintype Z] [DecidableEq Z]

/-- **The loop kills a state exactly when `I_Y ⊗ X` kills the passed state.** -/
theorem loopMap_mulVec_eq_zero_iff (P : RefPassage R.Reg Y L.K)
    (X : Matrix (R.Reg × W') (R.Reg × W) L.K) (x : R.Reg × (Y × W) → L.K) :
    R.loopMap P X *ᵥ x = 0 ↔ onSecond Y X *ᵥ (passFirst P W *ᵥ x) = 0 := by
  have cancel : ∀ v, passFirst P W' *ᵥ (passFirstInv P W' *ᵥ v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, passFirst_mul_inv, Matrix.one_mulVec]
  rw [loopMap, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    rw [← cancel (onSecond Y X *ᵥ (passFirst P W *ᵥ x)), h, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- **`X ⊗ I_Z` kills a state exactly when `X` kills every slice.** -/
theorem extendRight_mulVec_eq_zero_iff {V U : Type} [Fintype U] [DecidableEq U]
    (X : Matrix (R.Reg × V) (R.Reg × U) L.K) (x : R.Reg × (U × Z) → L.K) :
    R.extendRight X Z *ᵥ x = 0 ↔ ∀ z, X *ᵥ (fun q => x (q.1, (q.2, z))) = 0 := by
  have key : ∀ p : R.Reg × (V × Z),
      (R.extendRight X Z *ᵥ x) p = (X *ᵥ (fun q => x (q.1, (q.2, p.2.2)))) (p.1, p.2.1) := by
    intro p
    simp only [extendRight, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  constructor
  · intro h z
    funext q
    have := congrFun h (q.1, (q.2, z))
    rw [key] at this
    simpa using this
  · intro h
    funext p
    rw [key, h p.2.2]
    rfl

omit [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype Z] [DecidableEq Z] in
/-- **The slices of `I_Y ⊗ X` vanish exactly when `(1 ⊗ X ⊗ 1)` vanishes on the state read in `ℂ`.** -/
theorem onSecond_slices_eq_zero_iff (X : Matrix (R.Reg × W') (R.Reg × W) L.K)
    (y : Z → Y × (R.Reg × W) → L.K) :
    (∀ z, onSecond Y X *ᵥ y z = 0) ↔
      midApply (X.map L.complexEmbedding)
        (fun p : Y × (R.Reg × W) × Z => L.complexEmbedding (y p.2.2 (p.1, p.2.1))) = 0 := by
  have key : ∀ z (a : Y) (b' : R.Reg × W'),
      L.complexEmbedding ((onSecond Y X *ᵥ y z) (a, b')) =
        midApply (X.map L.complexEmbedding)
          (fun p : Y × (R.Reg × W) × Z => L.complexEmbedding (y p.2.2 (p.1, p.2.1))) (a, b', z) := by
    intro z a b'
    have h1 : (onSecond Y X *ᵥ y z) (a, b') = ∑ b, X b' b * y z (a, b) := by
      simp only [onSecond, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
        ite_mul, zero_mul]
      simp [Finset.sum_ite_irrel]
    rw [h1, map_sum]
    simp only [midApply, Matrix.map_apply, map_mul]
  constructor
  · intro h
    funext p
    rw [← key, h, Pi.zero_apply, map_zero]
    rfl
  · intro h z
    funext q
    have := key z q.1 q.2
    rw [h] at this
    exact (map_eq_zero_iff _ L.complexEmbedding.injective).mp this

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
