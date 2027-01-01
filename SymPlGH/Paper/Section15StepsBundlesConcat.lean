module

public import SymPlGH.Paper.Section15StepsBundlesAppend

/-!
# Section 15.11, group D10: the concatenation over the longer lists, carried by `Γ`

Proof of Lemma 15.56, (i)–(iii): `Γ` carries the concatenation over the list algebra with further numbers
`𝒩' = 𝒩 ⊗ ℛ` to the concatenation over `𝒩` beside the product of `ℛ`, the further list of the first factor having
passed the second factor.

* `long_yb`: the Yang–Baxter relation of the further lists, a wire and the lists, on entries.
* `long_productLaw`, `long_cable_unitary`: the passage of the further lists through a wire is natural for their
  product and unitary, on entries.
* `longOut_apply`, `concatGen_appendSort_apply`: entries of `Γ` and of the concatenation over `𝒩'` at joins.
* `longConcat`, `longOut_concatGen`: **`Γ ε' = (ε ⊗ m_ℛ)(1 ⊗ τ ⊗ 1)(Γ ⊗ Γ)`**.
* `longSum_reorder_a`, `longSum_reorder_b`, `longSum_reorder_c`: nested sums in another order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Move the outermost sum of the left side one place inwards and long_sum_descend into the next sum, on both sides. -/
macro "long_sum_sink" : tactic =>
  `(tactic| ((conv_lhs => rw [Finset.sum_comm]); refine Finset.sum_congr rfl fun _ _ => ?_))

/-- Descend into the outermost sums of both sides. -/
macro "long_sum_descend" : tactic => `(tactic| refine Finset.sum_congr rfl fun _ _ => ?_)


/-- Nested sums in another order. -/
theorem longSum_reorder_a {A0 : Type} {A1 : Type} {A2 : Type} {A3 : Type} {A4 : Type} {A5 : Type} {A6 : Type} {A7 : Type} {A8 : Type} {A9 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5] [Fintype A6] [Fintype A7] [Fintype A8] [Fintype A9] (f : A0 → A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → ℂ) :
    ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, ∑ a8, ∑ a9, f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ∑ a1, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, ∑ a8, ∑ a9, ∑ a2, ∑ a0, f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 := by
  have h1 : ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, ∑ a8, ∑ a9, f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ∑ p : A0 × A1 × A2 × A3 × A4 × A5 × A6 × A7 × A8 × A9, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ a1, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, ∑ a8, ∑ a9, ∑ a2, ∑ a0, f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ∑ p : A1 × A3 × A4 × A5 × A6 × A7 × A8 × A9 × A2 × A0, f p.2.2.2.2.2.2.2.2.2 p.1 p.2.2.2.2.2.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2, p.2.2.1, p.1)
      invFun := fun p => (p.2.2.2.2.2.2.2.2.2, p.1, p.2.2.2.2.2.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Nested sums in another order. -/
theorem longSum_reorder_b {A0 : Type} {A1 : Type} {A2 : Type} {A3 : Type} {A4 : Type} {A5 : Type} {A6 : Type} {A7 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5] [Fintype A6] [Fintype A7] (f : A0 → A1 → A2 → A3 → A4 → A5 → A6 → A7 → ℂ) :
    ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, f a0 a1 a2 a3 a4 a5 a6 a7 = ∑ a1, ∑ a4, ∑ a5, ∑ a6, ∑ a7, ∑ a0, ∑ a2, ∑ a3, f a0 a1 a2 a3 a4 a5 a6 a7 := by
  have h1 : ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, f a0 a1 a2 a3 a4 a5 a6 a7 = ∑ p : A0 × A1 × A2 × A3 × A4 × A5 × A6 × A7, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ a1, ∑ a4, ∑ a5, ∑ a6, ∑ a7, ∑ a0, ∑ a2, ∑ a3, f a0 a1 a2 a3 a4 a5 a6 a7 = ∑ p : A1 × A4 × A5 × A6 × A7 × A0 × A2 × A3, f p.2.2.2.2.2.1 p.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.2.1, p.2.2.2.1)
      invFun := fun p => (p.2.2.2.2.2.1, p.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Nested sums in another order. -/
theorem longSum_reorder_c {A0 : Type} {A1 : Type} {A2 : Type} {A3 : Type} {A4 : Type} {A5 : Type} {A6 : Type} {A7 : Type} [Fintype A0] [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4] [Fintype A5] [Fintype A6] [Fintype A7] (f : A0 → A1 → A2 → A3 → A4 → A5 → A6 → A7 → ℂ) :
    ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, f a0 a1 a2 a3 a4 a5 a6 a7 = ∑ a5, ∑ a6, ∑ a2, ∑ a3, ∑ a7, ∑ a1, ∑ a4, ∑ a0, f a0 a1 a2 a3 a4 a5 a6 a7 := by
  have h1 : ∑ a0, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ a7, f a0 a1 a2 a3 a4 a5 a6 a7 = ∑ p : A0 × A1 × A2 × A3 × A4 × A5 × A6 × A7, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ a5, ∑ a6, ∑ a2, ∑ a3, ∑ a7, ∑ a1, ∑ a4, ∑ a0, f a0 a1 a2 a3 a4 a5 a6 a7 = ∑ p : A5 × A6 × A2 × A3 × A7 × A1 × A4 × A0, f p.2.2.2.2.2.2.2 p.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2, p.2.1, p.2.2.2.2.1, p.1)
      invFun := fun p => (p.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1, p.1, p.2.1, p.2.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl


section Concat

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The inverse of a unitary map of carriers natural for the codes is natural for the codes. -/
theorem carrierHom_adjoint_of_unitary {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']
    {P₁ : F.Carrier X'} {P₂ : F.Carrier Y'} {f : Matrix Y' X' ℂ} (hf : CodeFamily.Carrier.Hom P₁ P₂ f)
    (h1 : f * fᴴ = 1) (h2 : fᴴ * f = 1) : CodeFamily.Carrier.Hom P₂ P₁ fᴴ := by
  intro r a b
  have e := hf r a b
  calc passageBlock (P₁.pass r) a b * fᴴ = fᴴ * (f * passageBlock (P₁.pass r) a b) * fᴴ := by
        rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    _ = fᴴ * passageBlock (P₂.pass r) a b := by
        rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **The Yang–Baxter relation of the further lists, a wire and the lists**, on entries: the lists `v → w` of `𝒩`
passing `X` and the tuples of `ℛ`, against `ℛ` passing `X`. -/
theorem long_yb (Pc : F.Carrier X) (v w : F.Tup s) (r r' : F.Tup t) (x x' : X) :
    ∑ h, ∑ r₁, ∑ x₁, cableBlocks (fun i => (longTailCarrier F t).pass (s i)) h w r r₁ *
        cableBlocks (fun i => Pc.pass (s i)) v h x x₁ * star (cableBlocks (fun i => Pc.pass (t i)) r' r₁ x' x₁) =
      ∑ x₂, ∑ r₂, ∑ h, star (cableBlocks (fun i => Pc.pass (t i)) r₂ r x₂ x) *
        cableBlocks (fun i => Pc.pass (s i)) h w x₂ x' *
        cableBlocks (fun i => (longTailCarrier F t).pass (s i)) v h r₂ r' := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  have hom := carrierHom_adjoint_of_unitary F (SymPlGH.Paper.Section15.framePassage_hom F t Pc) hu.1 hu.2
  have hc := cableBlocks_intertwine (fun i => (Pc.tensor (longTailCarrier F t)).pass (s i))
    (fun i => ((longTailCarrier F t).tensor Pc).pass (s i)) (F.framePassage Pc t)ᴴ
    (fun i a b => hom (s i) a b) v w
  have e := congrFun (congrFun hc (r, x)) (x', r')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply] at e
  simp only [F.cableBlocks_tensor (longTailCarrier F t) Pc s, F.cableBlocks_tensor Pc (longTailCarrier F t) s,
    Finset.sum_mul, Finset.mul_sum] at e
  have e1 : ∀ (r₁ : F.Tup t) (x₁ : X), F.framePassage Pc t (x', r') (r₁, x₁) =
      cableBlocks (fun i => Pc.pass (t i)) r' r₁ x' x₁ := fun _ _ => rfl
  have e2 : ∀ (x₂ : X) (r₂ : F.Tup t), F.framePassage Pc t (x₂, r₂) (r, x) =
      cableBlocks (fun i => Pc.pass (t i)) r₂ r x₂ x := fun _ _ => rfl
  simp only [e1, e2] at e
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm).trans (e.trans ?_)
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- The entries of `Γ` at a join. -/
theorem longOut_apply {Y' : Type} [Fintype Y'] [DecidableEq Y'] (Pc : F.Carrier Y') (z z₁ : F.Tup s) (zt r : F.Tup t)
    (y y₁ : Y') :
    longOut F s t Pc ((z, y), r) (F.tupJoin t s z₁ zt, y₁) =
      (if z = z₁ then 1 else 0) * cableBlocks (fun i => Pc.pass (t i)) r zt y y₁ := by
  simp only [longOut, longMidEquiv, submatrix_apply, Equiv.prodAssoc_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, kroneckerMap_apply, Matrix.one_apply]
  have e : (F.tupJoinEquiv t s).symm (F.tupJoin t s z₁ zt) = (z₁, zt) := F.tupSplit_tupJoin t s z₁ zt
  rw [e]
  rfl

/-- The entries of the concatenation over the longer lists at joins. -/
theorem concatGen_appendSort_apply (Pc : F.Carrier X) (z a b : F.Tup s) (zt ra rb : F.Tup t) (x x₀ : X) (y y₀ : Y) :
    concatGen (CodeFamily.appendSort t s) Pc (Y := Y) (F.tupJoin t s z zt, (x, y))
        ((F.tupJoin t s a ra, x₀), (F.tupJoin t s b rb, y₀)) =
      (if y = y₀ then 1 else 0) * ∑ ζs, ∑ ζt, ∑ w, ∑ A, ∑ m, F.frameMul s z (a, w) * F.tailCross t s w ζs A ra *
        F.frameMul t zt (A, ζt) * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) *
        star (cableBlocks (fun i => Pc.pass (t i)) rb ζt m x) := by
  simp only [concatGen, of_apply, conjTranspose_apply]
  rw [F.sum_tupJoin t s]
  simp only [F.frameMul_appendSort t s]
  have hL : ∀ (ζs : F.Tup s) (ζt : F.Tup t),
      F.framePassage Pc (CodeFamily.appendSort t s) (x₀, F.tupJoin t s b rb) (F.tupJoin t s ζs ζt, x) =
        ∑ m, cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m * cableBlocks (fun i => Pc.pass (t i)) rb ζt m x := by
    intro ζs ζt
    change cableBlocks (fun i => Pc.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s b rb)
      (F.tupJoin t s ζs ζt) x₀ x = _
    rw [F.cableBlocks_appendSort (fun r => Pc.pass r) t s, Matrix.mul_apply]
  simp only [hL, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζs _ => Finset.sum_congr rfl fun ζt _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

/-- The passage of the further lists through a wire is natural for their product, on entries. -/
theorem long_productLaw {Y' : Type} [Fintype Y'] [DecidableEq Y'] (Pc : F.Carrier Y') (h A ζt : F.Tup t)
    (x x₁ : Y') :
    ∑ zt, cableBlocks (fun i => Pc.pass (t i)) h zt x x₁ * F.frameMul t zt (A, ζt) =
      ∑ x₂, ∑ σ, ∑ α, cableBlocks (fun i => Pc.pass (t i)) σ ζt x₂ x₁ *
        cableBlocks (fun i => Pc.pass (t i)) α A x x₂ * F.frameMul t h (α, σ) :=
  SymPlGH.Evaluation.Odd.Codes.FrameChain.framePassage_productLaw F t Pc x h A ζt x₁

/-- The passage of the further lists through a wire is unitary, on entries. -/
theorem long_cable_unitary {Y' : Type} [Fintype Y'] [DecidableEq Y'] (Pc : F.Carrier Y') (σ rb : F.Tup t)
    (x₂ m : Y') :
    ∑ ζt, ∑ x₁, cableBlocks (fun i => Pc.pass (t i)) σ ζt x₂ x₁ *
        star (cableBlocks (fun i => Pc.pass (t i)) rb ζt m x₁) = if x₂ = m ∧ σ = rb then 1 else 0 := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  have e := congrFun (congrFun hu.1 (x₂, σ)) (m, rb)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
  exact e

/-- **The concatenation over `𝒩` beside the product of `ℛ`**, the further list of the first factor having passed the
second factor (proof of Lemma 15.56, (i)): `((u, r), (w, r')) ↦ ε(u ⊗ r ▷ w) ⊗ r̃ r'`. -/
def longConcat (Pc : F.Carrier X) (Pd : F.Carrier Y) :
    Matrix ((F.Tup s × (X × Y)) × F.Tup t) (((F.Tup s × X) × F.Tup t) × ((F.Tup s × Y) × F.Tup t)) ℂ :=
  Matrix.of fun p q => ∑ b, ∑ rm, ∑ r, F.tailCross t s b q.2.1.1 rm q.1.2 *
    cableBlocks (fun i => Pd.pass (t i)) r rm p.1.2.2 q.2.1.2 *
    concatGen s Pc (Y := Y) p.1 (q.1.1, (b, p.1.2.2)) * F.frameMul t p.2 (r, q.2.2)

/-- **The concatenation over the longer lists, carried by `Γ`** (proof of Lemma 15.56, (i)–(iii)): it is the
concatenation over `𝒩` beside the product of `ℛ`, after the further list of the first factor has passed the second
factor. -/
theorem longOut_concatGen (Pc : F.Carrier X) (Pd : F.Carrier Y) :
    longOut F s t (Pc.tensor Pd) * concatGen (CodeFamily.appendSort t s) Pc (Y := Y) =
      longConcat F s t Pc Pd * (longOut F s t Pc ⊗ₖ longOut F s t Pd) := by
  ext ⟨⟨z, x, y⟩, r⟩ ⟨⟨a', x₀⟩, ⟨b', y₀⟩⟩
  rw [← F.tupJoin_tupSplit t s a', ← F.tupJoin_tupSplit t s b']
  generalize (F.tupSplit t s a').1 = a
  generalize (F.tupSplit t s a').2 = ra
  generalize (F.tupSplit t s b').1 = b
  generalize (F.tupSplit t s b').2 = rb
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [longOut_apply, concatGen_appendSort_apply, Fintype.sum_prod_type, kroneckerMap_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [F.cableBlocks_tensor Pc Pd t, longConcat, of_apply, concatGen, Finset.sum_mul, Finset.mul_sum]
  have hfp : ∀ (u u' : X) (v w : F.Tup s), F.framePassage Pc s (u, v) (w, u') =
      cableBlocks (fun i => Pc.pass (s i)) v w u u' := fun _ _ _ _ => rfl
  simp only [conjTranspose_apply, hfp, ite_true, mul_one]
  have yb : ∀ (w : F.Tup s) (α : F.Tup t), ∑ ζs, ∑ A, ∑ m, F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) *
      cableBlocks (fun i => Pc.pass (t i)) α A x m = ∑ x₂, ∑ r₁, ∑ b₁, cableBlocks (fun i => Pc.pass (t i)) r₁ ra x₂ x₀ * F.tailCross t s b₁ b α r₁ *
      star (cableBlocks (fun i => Pc.pass (s i)) b₁ w x₂ x) := by
    intro w α
    have e := congrArg star (long_yb F s t Pc b w ra α x₀ x)
    have hq : ∀ (h w' : F.Tup s) (C A : F.Tup t),
        star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) h w' C A) = F.tailCross t s w' h A C :=
      fun h w' C A => F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t)
        s h w' C A
    simp only [star_sum, star_mul', star_star, hq] at e
    refine (Finset.sum_congr rfl fun ζs _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun m _ => ?_).trans
      (e.trans (Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_))
    · ring
    · ring
  calc _ = ∑ x₁, ∑ ζs, ∑ ζt, ∑ w, ∑ A, ∑ m, ∑ h, ∑ zt, (cableBlocks (fun i => Pd.pass (t i)) r h y y₀ * (F.frameMul s z (a, w) * F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * star (cableBlocks (fun i => Pc.pass (t i)) rb ζt m x₁))) * (cableBlocks (fun i => Pc.pass (t i)) h zt x x₁ * F.frameMul t zt (A, ζt)) := by
        iterate 7 long_sum_sink
        long_sum_descend
        ring
    _ = ∑ x₁, ∑ ζs, ∑ ζt, ∑ w, ∑ A, ∑ m, ∑ h, (cableBlocks (fun i => Pd.pass (t i)) r h y y₀ * (F.frameMul s z (a, w) * F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * star (cableBlocks (fun i => Pc.pass (t i)) rb ζt m x₁))) * ∑ x₂, ∑ σ, ∑ α, cableBlocks (fun i => Pc.pass (t i)) σ ζt x₂ x₁ * cableBlocks (fun i => Pc.pass (t i)) α A x x₂ * F.frameMul t h (α, σ) := by
        iterate 7 long_sum_descend
        rw [← Finset.mul_sum, long_productLaw]
    _ = ∑ ζs, ∑ w, ∑ A, ∑ m, ∑ h, ∑ x₂, ∑ σ, ∑ α, ∑ ζt, ∑ x₁, (cableBlocks (fun i => Pd.pass (t i)) r h y y₀ * F.frameMul s z (a, w) * F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * cableBlocks (fun i => Pc.pass (t i)) α A x x₂ * F.frameMul t h (α, σ)) * (cableBlocks (fun i => Pc.pass (t i)) σ ζt x₂ x₁ * star (cableBlocks (fun i => Pc.pass (t i)) rb ζt m x₁)) := by
        simp only [Finset.mul_sum]
        conv_lhs => rw [longSum_reorder_a]
        iterate 10 long_sum_descend
        ring
    _ = ∑ ζs, ∑ w, ∑ A, ∑ m, ∑ h, ∑ α, cableBlocks (fun i => Pd.pass (t i)) r h y y₀ * F.frameMul s z (a, w) * F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * cableBlocks (fun i => Pc.pass (t i)) α A x m * F.frameMul t h (α, rb) := by
        iterate 5 long_sum_descend
        simp only [← Finset.mul_sum, long_cable_unitary, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
          Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ ζs, ∑ w, ∑ A, ∑ m, ∑ α, ∑ h, (F.frameMul s z (a, w) * F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * cableBlocks (fun i => Pc.pass (t i)) α A x m) * (cableBlocks (fun i => Pd.pass (t i)) r h y y₀ * F.frameMul t h (α, rb)) := by
        iterate 4 long_sum_descend
        long_sum_sink
        long_sum_descend
        ring
    _ = ∑ ζs, ∑ w, ∑ A, ∑ m, ∑ α, (F.frameMul s z (a, w) * F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * cableBlocks (fun i => Pc.pass (t i)) α A x m) * ∑ y₂, ∑ σ, ∑ β, cableBlocks (fun i => Pd.pass (t i)) σ rb y₂ y₀ * cableBlocks (fun i => Pd.pass (t i)) β α y y₂ * F.frameMul t r (β, σ) := by
        iterate 5 long_sum_descend
        rw [← Finset.mul_sum, long_productLaw]
    _ = ∑ w, ∑ α, ∑ y₂, ∑ σ, ∑ β, ∑ ζs, ∑ A, ∑ m, (F.frameMul s z (a, w) * (cableBlocks (fun i => Pd.pass (t i)) σ rb y₂ y₀ * cableBlocks (fun i => Pd.pass (t i)) β α y y₂ * F.frameMul t r (β, σ))) * (F.tailCross t s w ζs A ra * star (cableBlocks (fun i => Pc.pass (s i)) b ζs x₀ m) * cableBlocks (fun i => Pc.pass (t i)) α A x m) := by
        simp only [Finset.mul_sum]
        conv_lhs => rw [longSum_reorder_b]
        iterate 8 long_sum_descend
        ring
    _ = ∑ w, ∑ α, ∑ y₂, ∑ σ, ∑ β, (F.frameMul s z (a, w) * (cableBlocks (fun i => Pd.pass (t i)) σ rb y₂ y₀ * cableBlocks (fun i => Pd.pass (t i)) β α y y₂ * F.frameMul t r (β, σ))) * ∑ x₂, ∑ r₁, ∑ b₁, cableBlocks (fun i => Pc.pass (t i)) r₁ ra x₂ x₀ * F.tailCross t s b₁ b α r₁ * star (cableBlocks (fun i => Pc.pass (s i)) b₁ w x₂ x) := by
        iterate 5 long_sum_descend
        simp only [← Finset.mul_sum]
        rw [yb]
    _ = _ := by
        simp only [Finset.mul_sum]
        conv_lhs => rw [longSum_reorder_c]
        iterate 8 long_sum_descend
        ring


end Concat

end SymPlGH.Paper.Section15Steps
