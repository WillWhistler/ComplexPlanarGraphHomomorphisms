module

public import SymPlGH.Evaluation.Odd.Record.RelativeTensor

/-!
# The tensor rule on relative tensor products

Lemma 13.25 (the tensor rule: split by `δ`, carry the second branch past `F(Y)` by
the passage, apply the two maps), Section 14 and Lemma 14.37 (a tensor
`f ⊗ f'` reads the second child at `c` and the first at `w(c)`, the input word of `f` being read
at the positions moved by the list of the second branch).

When the value at the unit of the second child twists the left action by `α` and that of the first
child is right-linear, the value at the unit of the tensor rule carries a relative tensor product
`v ⊗_R v'` to `Z(α̃ v) ⊗_R X(v')`, with `α̃ = c_Y^{-1} (I ⊗ α) c_Y` the action of `α` carried through
the passage (`tensorConj_relTensorP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped BigOperators Kronecker

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

/-- The action of `α` on the reference carried through the passage: `c_Y^{-1} (I ⊗ α) c_Y`. -/
def carried (P : RefPassage Λ Y 𝕜) (α : Matrix Λ Λ 𝕜) (v : Λ × Y → 𝕜) : Λ × Y → 𝕜 :=
  P.cinv *ᵥ (((1 : Matrix Y Y 𝕜) ⊗ₖ α) *ᵥ (P.c *ᵥ v))

/-- The action of `α` on the reference carried forward through the passage `PF` and back through `PB` (a word at two
lifts): `c_B^{-1} (I ⊗ α) c_F`. -/
def carriedAt (PB PF : RefPassage Λ Y 𝕜) (α : Matrix Λ Λ 𝕜) (v : Λ × Y → 𝕜) : Λ × Y → 𝕜 :=
  PB.cinv *ᵥ (((1 : Matrix Y Y 𝕜) ⊗ₖ α) *ᵥ (PF.c *ᵥ v))

/-- Through a passage relating `α` at its two lifts the carried action is `α ⊗ I`. -/
theorem carriedAt_eq (PB PF : RefPassage Λ Y 𝕜) (α : Matrix Λ Λ 𝕜)
    (hrel : PB.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ α) * PF.c = α ⊗ₖ (1 : Matrix Y Y 𝕜)) (v : Λ × Y → 𝕜) :
    carriedAt PB PF α v = (α ⊗ₖ (1 : Matrix Y Y 𝕜)) *ᵥ v := by
  unfold carriedAt
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hrel]

/-- Left multiplication by `α` applied to a basis column is the combination of left multiplications
by basis vectors. -/
theorem leftMulR_mulVec_single (A : RegAlgebra Λ 𝕜) (α : Matrix Λ Λ 𝕜) (s₀ : Λ) :
    leftMulR A (α *ᵥ Pi.single s₀ 1) = ∑ s, α s s₀ • leftMulR A (Pi.single s 1) := by
  ext i b
  simp only [leftMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The second branch of the tensor rule on the split form of a relative tensor product. -/
theorem onSecond_relSplit (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (α : Matrix Λ Λ 𝕜)
    (X₀ : Matrix (Λ × V') (Λ × Y') 𝕜)
    (twist : ∀ x, X₀ * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜)) = (leftMulR A (α *ᵥ x) ⊗ₖ (1 : Matrix V' V' 𝕜)) * X₀)
    (v : Λ × Y → 𝕜) (v' : Λ × Y' → 𝕜) :
    onSecond Y X₀ *ᵥ relSplit A P v v' = relSplit A P (carried P α v) (X₀ *ᵥ v') := by
  funext ⟨y,q⟩
  rw [onSecond_mulVec]
  simp only [relSplit, carried]
  have cc : P.c *ᵥ (P.cinv *ᵥ (((1 : Matrix Y Y 𝕜) ⊗ₖ α) *ᵥ (P.c *ᵥ v))) =
      ((1 : Matrix Y Y 𝕜) ⊗ₖ α) *ᵥ (P.c *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, P.c_cinv, Matrix.one_mulVec]
  rw [cc]
  rw [show (fun r => ∑ s, (P.c *ᵥ v) (y,s) * ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' 𝕜)) *ᵥ v') r) =
      ∑ s, (P.c *ᵥ v) (y,s) • ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix Y' Y' 𝕜)) *ᵥ v') from by
    funext r; simp [Finset.sum_apply]]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  have step : ∀ s₀ : Λ, (X₀ *ᵥ ((P.c *ᵥ v) (y,s₀) • ((leftMulR A (Pi.single s₀ 1) ⊗ₖ (1 : Matrix Y' Y' 𝕜)) *ᵥ v'))) q =
      (P.c *ᵥ v) (y,s₀) * ∑ s, α s s₀ * ((leftMulR A (Pi.single s 1) ⊗ₖ (1 : Matrix V' V' 𝕜)) *ᵥ (X₀ *ᵥ v')) q := by
    intro s₀
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, twist, ← Matrix.mulVec_mulVec]
    congr 1
    rw [kron_one_right_mulVec, leftMulR_mulVec_single]
    simp only [kron_one_right_mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => by ring
  simp only [step, kron_one_left_mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s₀ _ => by ring

/-- A four-fold sum can be reordered. -/
theorem sum_swap4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → 𝕜) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A right-linear map on the first factor of a relative tensor product. -/
theorem relTensorP_rightLin (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (Z₀ : Matrix (Λ × V) (Λ × Y) 𝕜) (right : RightLin A PY PV Z₀) {W : Type} [Fintype W] [DecidableEq W]
    (u : Λ × Y → 𝕜) (w : Λ × W → 𝕜) (p : Λ × (V × W)) :
    relTensorP A PV (Z₀ *ᵥ u) w p = ∑ x : Λ × Y, Z₀ (p.1,p.2.1) x * relTensorP A PY u w (x.1,(x.2,p.2.2)) := by
  simp only [relTensorP]
  have h : ∀ t, passRightAct A PV (Pi.single t 1) *ᵥ (Z₀ *ᵥ u) = Z₀ *ᵥ (passRightAct A PY (Pi.single t 1) *ᵥ u) := by
    intro t
    rw [Matrix.mulVec_mulVec, ← right, ← Matrix.mulVec_mulVec]
  simp only [h]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun _ _ => by simp only [Prod.mk.eta]; ring

/-- **The tensor rule at two lifts on a relative tensor product** (Lemmas 13.25 and 14.37): the second
child reads the second factor; the first child reads the first factor after the left twist of the second child
carried forward through the passage `PF` of the first word and back through its passage `PB`. -/
theorem tensorConjAt_relTensorP (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) (α : Matrix Λ Λ 𝕜)
    (twist : ∀ x, atUnit A X * (leftMulR A x ⊗ₖ (1 : Matrix Y' Y' 𝕜)) =
      (leftMulR A (α *ᵥ x) ⊗ₖ (1 : Matrix V' V' 𝕜)) * atUnit A X)
    (right : RightLin A PB PV (atUnit A Z)) (v : Λ × Y → 𝕜) (v' : Λ × Y' → 𝕜) :
    tensorConjAt A PF PB Z X *ᵥ relTensorP A PF v v' =
      relTensorP A PV (atUnit A Z *ᵥ carriedAt PB PF α v) (atUnit A X *ᵥ v') := by
  have cancel : ∀ x : Y × (Λ × Y') → 𝕜, passFirst PF Y' *ᵥ (passFirstInv PF Y' *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, passFirst_mul_inv, Matrix.one_mulVec]
  have back : ∀ (P : RefPassage Λ Y 𝕜) (x : Y × Λ → 𝕜), P.c *ᵥ (P.cinv *ᵥ x) = x := by
    intro P x
    rw [Matrix.mulVec_mulVec, P.c_cinv, Matrix.one_mulVec]
  have hsplit : relSplit A PF (carried PF α v) (atUnit A X *ᵥ v') =
      relSplit A PB (carriedAt PB PF α v) (atUnit A X *ᵥ v') := by
    have hc : PF.c *ᵥ carried PF α v = PB.c *ᵥ carriedAt PB PF α v := by
      unfold carried carriedAt
      rw [back, back]
    funext q
    simp only [relSplit, hc]
  rw [tensorConjAt_eq, relTensorP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cancel,
    onSecond_relSplit A PF α _ twist, hsplit]
  funext p
  rw [relTensorP_rightLin A PB PV _ right]
  simp only [relTensorP_eq]
  simp only [Matrix.mulVec, dotProduct, onFirst, passFirstInv, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun y' _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring

end SymPlGH.Evaluation.Odd.Record
