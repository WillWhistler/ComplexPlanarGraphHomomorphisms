module

public import SymPlGH.Evaluation.Odd.Record.RightAction

/-!
# The relative tensor product of opened letters

Lemma 13.19 (for a word the passages are taken letter by letter; the right action of `F(Y)` through
the passage; the tensorator of `F(Y) ⊗_K F(Y')` and `F(Y Y')`).

For `v ∈ F(Y) = R ⊗ Y` and `v' ∈ F(W) = R ⊗ W`, the relative tensor product
`v ⊗_R v' ∈ R ⊗ Y ⊗ W` is `∑_t (v · e_t) ⊗ v'(t, ·)`, with the right action of `F(Y)` through the
passage (`relTensorP`). After passing the reference past `Y` it is `∑_s (c_Y v)(·, s) ⊗ (e_s · v')`
(`relTensorP_eq`). So the right action of the word `Y W` acts on the second factor
(`passRightAct_cable_relTensorP`), and left multiplication acts on the first.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

/-- **The relative tensor product** `v ⊗_R v'` in `R ⊗ Y ⊗ W`. -/
def relTensorP (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (v : Λ × Y → 𝕜) (v' : Λ × W → 𝕜) :
    Λ × (Y × W) → 𝕜 :=
  fun p => ∑ t, (passRightAct A P (Pi.single t 1) *ᵥ v) (p.1,p.2.1) * v' (t,p.2.2)

/-- The relative tensor product after the passage of the reference past `Y`. -/
def relSplit (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (v : Λ × Y → 𝕜) (v' : Λ × W → 𝕜) :
    Y × (Λ × W) → 𝕜 :=
  fun q => ∑ s, (P.c *ᵥ v) (q.1,s) * ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ v') q.2

/-- Right multiplication by a basis vector has entries of the regular product. -/
theorem rightMulR_single (A : RegAlgebra Λ 𝕜) (t i a : Λ) : rightMulR A (Pi.single t 1) i a = A.mul i (a,t) := by
  simp [rightMulR, Pi.single_apply]

/-- Left multiplication by a basis vector has entries of the regular product. -/
theorem leftMulR_single_apply (A : RegAlgebra Λ 𝕜) (s i b : Λ) : leftMulR A (Pi.single s 1) i b = A.mul i (s,b) := by
  simp [leftMulR, Pi.single_apply]

/-- `(1 ⊗ S) u` sums `S` against `u` in the second factor. -/
theorem kron_one_left_mulVec {B C : Type} [Fintype C] (S : Matrix B C 𝕜) (u : Y × C → 𝕜) (q : Y × B) :
    (((1 : Matrix Y Y 𝕜) ⊗ₖ S) *ᵥ u) q = ∑ c, S q.2 c * u (q.1,c) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- `(S ⊗ 1) u` sums `S` against `u` in the first factor. -/
theorem kron_one_right_mulVec {B C : Type} [Fintype C] (S : Matrix B C 𝕜) (u : C × W → 𝕜) (q : B × W) :
    ((S ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ u) q = ∑ c, S q.1 c * u (c,q.2) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- The right action of a vector in coordinates. -/
theorem passRightAct_mulVec (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) (v : Λ × Y → 𝕜)
    (q : Λ × Y) :
    (passRightAct A P z *ᵥ v) q =
      ∑ y', ∑ s, P.cinv q (y',s) * ∑ s', rightMulR A z s s' * (P.c *ᵥ v) (y',s') := by
  rw [passRightAct, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [kron_one_left_mulVec]

/-- **The relative tensor product is the inverse passage of the split form.** -/
theorem relTensorP_eq (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (v : Λ × Y → 𝕜) (v' : Λ × W → 𝕜) :
    relTensorP A P v v' = passFirstInv P W *ᵥ relSplit A P v v' := by
  funext ⟨p,y,w⟩
  have rhs : (passFirstInv P W *ᵥ relSplit A P v v') (p,(y,w)) =
      ∑ y', ∑ s, P.cinv (p,y) (y',s) * relSplit A P v v' (y',(s,w)) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passFirstInv, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [rhs]
  simp only [relTensorP, relSplit, passRightAct_mulVec, rightMulR_single, kron_one_right_mulVec,
    leftMulR_single_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [DecidableEq Λ] in
/-- The second-factor action applied to `u` acts on each slice of `u`. -/
theorem onSecond_mulVec {B C : Type} [Fintype C] (S : Matrix (Λ × B) (Λ × C) 𝕜) (u : Y × (Λ × C) → 𝕜)
    (q : Y × (Λ × B)) : (onSecond Y S *ᵥ u) q = (S *ᵥ fun r => u (q.1,r)) q.2 := by
  simp only [Matrix.mulVec, dotProduct, onSecond, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **The right action of a word of two parts acts on the second factor of a relative tensor
product** (Lemma 13.19: the product law; left multiplication commutes with the right action). -/
theorem passRightAct_cable_relTensorP (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜)
    (P' : RefPassage Λ W 𝕜) (hP' : P'.PassLeft A) (z : Λ → 𝕜) (v : Λ × Y → 𝕜) (v' : Λ × W → 𝕜) :
    passRightAct A (P.cable P') z *ᵥ relTensorP A P v v' = relTensorP A P v (passRightAct A P' z *ᵥ v') := by
  have cancel : ∀ x : Y × (Λ × W) → 𝕜, passFirst P W *ᵥ (passFirstInv P W *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, passFirst_mul_inv, Matrix.one_mulVec]
  rw [rightAct_cable_eq, relTensorP_eq, relTensorP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cancel]
  congr 1
  funext q
  rw [onSecond_mulVec]
  simp only [relSplit]
  rw [show (fun r => ∑ s, (P.c *ᵥ v) (q.1,s) * ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ v') r) =
      ∑ s, (P.c *ᵥ v) (q.1,s) • ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix W W 𝕜)) *ᵥ v') from by
    funext r; simp [Finset.sum_apply]]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← leftMul_comm_rightAct A hA P' hP' (Pi.single s 1) z,
    ← Matrix.mulVec_mulVec]
  rfl

variable {W' : Type}

/-- **Associativity of the relative tensor product** (ordered relative tensor products):
`v ⊗ (v' ⊗ v'') = (v ⊗ v') ⊗ v''` across the passage of the cabled word. -/
theorem relTensorP_assoc (A : RegAlgebra Λ 𝕜) (hA : A.Assoc) (P : RefPassage Λ Y 𝕜)
    (P' : RefPassage Λ W 𝕜) (hP' : P'.PassLeft A) (v : Λ × Y → 𝕜) (v' : Λ × W → 𝕜) (v'' : Λ × W' → 𝕜)
    (p : Λ) (y : Y) (w : W) (w' : W') :
    relTensorP A (P.cable P') (relTensorP A P v v') v'' (p,((y,w),w')) =
      relTensorP A P v (relTensorP A P' v' v'') (p,(y,(w,w'))) := by
  simp only [relTensorP]
  simp only [passRightAct_cable_relTensorP A hA P P' hP']
  simp only [relTensorP, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

end SymPlGH.Evaluation.Odd.Record
