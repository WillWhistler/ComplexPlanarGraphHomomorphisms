module

public import SymPlGH.Evaluation.Frames.FrameAppendRight
public import SymPlGH.Paper.Section15HostCarrierProduct
public import SymPlGH.Paper.Section15StepsLegCaps
public import SymPlGH.Paper.Section15StepsStringPassagesProofConcat

/-!
# Section 15.11, group D10: the list algebra with further numbers

The list algebra with further numbers is `𝒩' = 𝒩 ⊗ ℛ`, the tuples on the sorts `s` followed by the sorts `t`
(`appendSort t s`). This file gives the constructions over `𝒩'` in terms of those over `𝒩` and over `ℛ`, as used in
the proof of Lemma 15.56.

* `frameMul_appendSort`: `(x ⊗ x')(y ⊗ y')` is `x` times `y` after `x'` has crossed it, beside the product over `ℛ`.
* `longMidEquiv`: the coordinates `𝒩' ⊗ Y = 𝒩 ⊗ (ℛ ⊗ Y)`; `longTailCarrier`: `ℛ` as a carrier of the coarse codes.
* `longOut`: `Γ_Y : 𝒩' ⊗ Y → (𝒩 ⊗ Y) ⊗ ℛ`, the further lists carried to the right (proof of Lemma 15.56, (i)), a
  unitary.
* `longOut_adjLeft`, `longOut_adjRight`: `Γ` carries the two actions of an element of `𝒩` (the right one for an element
  that passes the further lists by the exchange, `PassesTail`) to its actions on `𝒩 ⊗ Y` beside `ℛ`;
  `adjRight_appendedConst`: the right action in the coordinates `𝒩 ⊗ (ℛ ⊗ Y)`.
* `concatGen_appendSort`: the concatenation over `𝒩'` is the concatenation over `𝒩` of the wires with `ℛ` adjoined,
  followed by the concatenation over `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- Five sums in another order. -/
theorem sum_five_comm_append {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ e, ∑ b, ∑ a, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × E, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ e, ∑ b, ∑ a, f a b c d e =
      ∑ p : C × D × E × B × A, f p.2.2.2.2 p.2.2.2.1 p.1 p.2.1 p.2.2.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Five sums in a second order. -/
theorem sum_five_comm_append' {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A → B → C → D → E → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ e, ∑ c, ∑ b, ∑ d, ∑ a, f a b c d e := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ p : A × B × C × D × E, f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ e, ∑ c, ∑ b, ∑ d, ∑ a, f a b c d e =
      ∑ p : E × C × B × D × A, f p.2.2.2.2 p.2.2.1 p.2.1 p.2.2.2.1 p.1 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1, p.1)
      invFun := fun p => (p.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- **The product of the list algebra with further numbers**: `(x ⊗ x')(y ⊗ y')` is the product of `x` with the
part on `s` of `x'` carried past `y`, beside the product of the carried labels of `x'` with `y'`. -/
theorem frameMul_appendSort {P : ℕ} (t : Fin P → σ) :
    ∀ {N : ℕ} (s : Fin N → σ) (z x y : F.Tup s) (zt xt yt : F.Tup t),
      F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y yt) =
        ∑ w : F.Tup s, ∑ A : F.Tup t, F.frameMul s z (x, w) * F.tailCross t s w y A xt * F.frameMul t zt (A, yt)
  | 0, s, z, x, y, zt, xt, yt => by
    have u : ∀ w : F.Tup s, w = y := fun w => funext fun i => i.elim0
    rw [Fintype.sum_eq_single y (fun w hw => absurd (u w) hw)]
    simp only [frameMul_zero, one_mul, tailCross]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  | N + 1, s, z, x, y, zt, xt, yt => by
    have ih := frameMul_appendSort t (Fin.tail s)
    have hc := F.cableBlocks_appendSort (fun r => F.cross r (s 0)) t (Fin.tail s)
    by_cases h0 : x 0 = z 0
    · have lhs : F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y yt) =
          ∑ cs : F.Tup (Fin.tail s), ∑ ct : F.Tup t, ∑ m : F.X (s 0),
            cableBlocks (fun i => F.cross (s i.succ) (s 0)) cs (Fin.tail x) (z 0) m *
              cableBlocks (fun i => F.cross (t i) (s 0)) ct xt m (y 0) *
              F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
                (F.tupJoin t (Fin.tail s) cs ct, F.tupJoin t (Fin.tail s) (Fin.tail y) yt) := by
        rw [F.frameMul_succ (N := P + N) (appendSort t s),
          ite_eq_left_of_eq_true _ _ (eq_true (show F.tupJoin t s x xt 0 = F.tupJoin t s z zt 0 from h0))]
        show (∑ a : F.Tup (appendSort t (Fin.tail s)), cableBlocks (fun i => F.cross (appendSort t (Fin.tail s) i)
            (s 0)) a (F.tupJoin t (Fin.tail s) (Fin.tail x) xt) (z 0) (y 0) *
            F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
              (a, F.tupJoin t (Fin.tail s) (Fin.tail y) yt)) = _
        rw [F.sum_tupJoin t (Fin.tail s)]
        refine Finset.sum_congr rfl fun cs _ => Finset.sum_congr rfl fun ct _ => ?_
        rw [hc cs (Fin.tail x) ct xt, Matrix.mul_apply, Finset.sum_mul]
        rfl
      rw [lhs]
      have step : ∀ (cs : F.Tup (Fin.tail s)) (ct : F.Tup t) (m : F.X (s 0)),
          cableBlocks (fun i => F.cross (s i.succ) (s 0)) cs (Fin.tail x) (z 0) m *
              cableBlocks (fun i => F.cross (t i) (s 0)) ct xt m (y 0) *
              F.frameMul (appendSort t (Fin.tail s)) (F.tupJoin t (Fin.tail s) (Fin.tail z) zt)
                (F.tupJoin t (Fin.tail s) cs ct, F.tupJoin t (Fin.tail s) (Fin.tail y) yt) =
            ∑ w : F.Tup (Fin.tail s), ∑ A : F.Tup t,
              cableBlocks (fun i => F.cross (s i.succ) (s 0)) cs (Fin.tail x) (z 0) m *
              cableBlocks (fun i => F.cross (t i) (s 0)) ct xt m (y 0) *
              (F.frameMul (Fin.tail s) (Fin.tail z) (cs, w) * F.tailCross t (Fin.tail s) w (Fin.tail y) A ct *
                F.frameMul t zt (A, yt)) := by
        intro cs ct m
        rw [ih (Fin.tail z) cs (Fin.tail y) zt ct yt, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun cs _ => Finset.sum_congr rfl fun ct _ => Finset.sum_congr rfl fun m _ =>
        step cs ct m]
      simp only [F.sum_tup_succ s, Fin.cons_zero, Fin.tail_cons, F.frameMul_succ s z x, h0, ite_true,
        F.tailCross_succ t s, Finset.sum_mul, Finset.mul_sum]
      rw [sum_five_comm_append]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun A _ =>
        Finset.sum_congr rfl fun ct _ => Finset.sum_congr rfl fun cs _ => ?_
      simp only [headCross]
      have e : F.frameMul (fun i => s i.succ) (Fin.tail z) (cs, w) = F.frameMul (Fin.tail s) (Fin.tail z) (cs, w) := rfl
      rw [e]
      ring
    · have hl : F.frameMul (appendSort t s) (F.tupJoin t s z zt) (F.tupJoin t s x xt, F.tupJoin t s y yt) = 0 := by
        rw [F.frameMul_succ (N := P + N) (appendSort t s)]
        exact ite_eq_right_iff.mpr fun h => absurd h h0
      simp only [hl, F.frameMul_succ s z x, h0, ite_false, zero_mul, Finset.sum_const_zero]

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Append

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The coordinates `𝒩' ⊗ Y = 𝒩 ⊗ (ℛ ⊗ Y)` of a wire with the longer lists adjoined, `𝒩' = 𝒩 ⊗ ℛ`. -/
def longMidEquiv (Y : Type) : F.Tup (CodeFamily.appendSort t s) × Y ≃ F.Tup s × (F.Tup t × Y) :=
  (Equiv.prodCongr (F.tupJoinEquiv t s).symm (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ _)

/-- The tuples on `t` as a carrier of the coarse codes, passed by the crossings. -/
abbrev longTailCarrier : F.Carrier (F.Tup t) := SymPlGH.Paper.Section15.tupCarrier F t

/-- **The further lists carried to the right**, `Γ_Y : 𝒩' ⊗ Y → (𝒩 ⊗ Y) ⊗ ℛ`: the list wire `ℛ` passes `Y`
(Lemma 15.56, proof (i)). -/
def longOut (Pc : F.Carrier Y) : Matrix ((F.Tup s × Y) × F.Tup t) (F.Tup (CodeFamily.appendSort t s) × Y) ℂ :=
  ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t).submatrix (Equiv.prodAssoc _ _ _) (longMidEquiv F s t Y)

theorem longOut_unitary (Pc : F.Carrier Y) :
    longOut F s t Pc * (longOut F s t Pc)ᴴ = 1 ∧ (longOut F s t Pc)ᴴ * longOut F s t Pc = 1 := by
  have hu := CodeFamily.cablePass_unitary (fun i => Pc.pass (t i)) (fun i => Pc.magic (t i))
  have h1 : ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t) *
      ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t)ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hu.1,
      one_kronecker_one]
  have h2 : ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t)ᴴ *
      ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hu.2,
      one_kronecker_one]
  constructor
  · rw [longOut, conjTranspose_submatrix, submatrix_mul_equiv, h1, submatrix_one_equiv]
  · rw [longOut, conjTranspose_submatrix, submatrix_mul_equiv, h2, submatrix_one_equiv]

/-- **The left action of an element of `𝒩`** on `𝒩' ⊗ Y`, carried by `Γ`, is its left action on `𝒩 ⊗ Y` beside `ℛ`. -/
theorem longOut_adjLeft (Pc : F.Carrier Y) (η : F.Tup s → ℂ) :
    longOut F s t Pc * adjLeft (Y := Y) F (CodeFamily.appendSort t s) (F.appendedConst t s η) =
      (adjLeft (Y := Y) F s η ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * longOut F s t Pc := by
  have hL : adjLeft (Y := Y) F (CodeFamily.appendSort t s) (F.appendedConst t s η) =
      (adjLeft (Y := F.Tup t × Y) F s η).submatrix (longMidEquiv F s t Y) (longMidEquiv F s t Y) := by
    rw [adjLeft, listLeft, F.leftMulM_appendedConst_eq]
    ext ⟨z, y⟩ ⟨z', y'⟩
    simp only [longMidEquiv, submatrix_apply, kroneckerMap_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_apply, Prod.map, Equiv.refl_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hc : ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t) * adjLeft (Y := F.Tup t × Y) F s η =
      adjLeft (Y := Y × F.Tup t) F s η * ((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ F.framePassage Pc t) := by
    rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have hA : (adjLeft (Y := Y × F.Tup t) F s η).submatrix (Equiv.prodAssoc (F.Tup s) Y (F.Tup t))
      (Equiv.prodAssoc (F.Tup s) Y (F.Tup t)) = adjLeft (Y := Y) F s η ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ) := by
    ext ⟨⟨z, y⟩, r⟩ ⟨⟨z', y'⟩, r'⟩
    simp only [adjLeft, submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hL, longOut, submatrix_mul_equiv, hc, ← hA, submatrix_mul_equiv]

/-- **An element of `𝒩` passes the further lists by the exchange**: the tuples on `t` cross it trivially. -/
def PassesTail (η : F.Tup s → ℂ) : Prop :=
  ∀ (h : F.Tup s) (A C : F.Tup t), ∑ b, F.tailCross t s h b A C * η b = if A = C then η h else 0

theorem longTailCarrier_cross (r : Bool) (x x' : F.X r) (A C : F.Tup t) :
    star ((longTailCarrier F t).pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (t j) r) ((Equiv.refl (F.Tup t)) C) ((Equiv.refl (F.Tup t)) A) x' x := by
  show star (star (cablePass (fun i => F.cross (t i) r) (x', C) (A, x))) = _
  rw [star_star]
  rfl

/-- The right action of an element of `𝒩` on `𝒩' ⊗ Y`, in the coordinates `𝒩 ⊗ (ℛ ⊗ Y)`. -/
theorem adjRight_appendedConst (Pc : F.Carrier Y) (η : F.Tup s → ℂ) :
    adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η) =
      (adjRight F s ((longTailCarrier F t).tensor Pc) η).submatrix (longMidEquiv F s t Y) (longMidEquiv F s t Y) := by
  have h := F.rightActM_appendedConst_eq Pc (longTailCarrier F t) t (Equiv.refl (F.Tup t))
    (longTailCarrier_cross F t) s η
  ext p p'
  exact congrFun (congrFun h p) p'

/-- An element that passes the further lists by the exchange acts from the right on `𝒩 ⊗ (Y ⊗ ℛ)` as on `𝒩 ⊗ Y`,
beside `ℛ`. -/
theorem adjRight_tensor_tail (Pc : F.Carrier Y) (η : F.Tup s → ℂ) (hη : PassesTail F s t η) :
    (adjRight F s (Pc.tensor (longTailCarrier F t)) η).submatrix (Equiv.prodAssoc (F.Tup s) Y (F.Tup t))
        (Equiv.prodAssoc (F.Tup s) Y (F.Tup t)) =
      adjRight F s Pc η ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ) := by
  ext ⟨⟨z, y⟩, A⟩ ⟨⟨x, y'⟩, C⟩
  simp only [adjRight, rightActM, submatrix_apply, Equiv.prodAssoc_apply, of_apply, kroneckerMap_apply,
    conjTranspose_apply, Matrix.one_apply]
  have e : ∀ s0 : F.Tup s, ∑ b, star (F.framePassage (Pc.tensor (longTailCarrier F t)) s ((y', C), b) (s0, (y, A))) *
      η b = (if A = C then 1 else 0) * ∑ b, star (F.framePassage Pc s (y', b) (s0, y)) * η b := by
    intro s0
    change ∑ b, star (cableBlocks (fun i => (Pc.tensor (longTailCarrier F t)).pass (s i)) b s0 (y', C) (y, A)) *
      η b = _
    simp only [F.cableBlocks_tensor Pc (longTailCarrier F t) s, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    have hq : ∀ h b : F.Tup s, star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) b h C A) =
        F.tailCross t s h b A C := fun h b =>
      F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s b h C A
    have : ∀ h : F.Tup s, ∑ b, star (cableBlocks (fun i => Pc.pass (s i)) h s0 y' y) *
        star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) b h C A) * η b =
        star (cableBlocks (fun i => Pc.pass (s i)) h s0 y' y) * (if A = C then η h else 0) := by
      intro h
      simp only [hq, mul_assoc, ← Finset.mul_sum, hη h A C]
    rw [Finset.sum_congr rfl fun h _ => this h, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _
    split_ifs <;> simp
    exact Or.inl rfl
  simp only [e]
  by_cases hAC : A = C <;> simp [hAC]

/-- **The right action of an element of `𝒩` that passes the further lists by the exchange**, on `𝒩' ⊗ Y` carried
by `Γ`, is its right action on `𝒩 ⊗ Y` beside `ℛ`. -/
theorem longOut_adjRight (Pc : F.Carrier Y) (η : F.Tup s → ℂ) (hη : PassesTail F s t η) :
    longOut F s t Pc * adjRight F (CodeFamily.appendSort t s) Pc (F.appendedConst t s η) =
      (adjRight F s Pc η ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ)) * longOut F s t Pc := by
  have hc := adjRight_carrierHom s ((longTailCarrier F t).tensor Pc) (Pc.tensor (longTailCarrier F t))
    (F.framePassage Pc t) (SymPlGH.Paper.Section15.framePassage_hom F t Pc) η
  rw [adjRight_appendedConst, longOut, submatrix_mul_equiv, hc, ← adjRight_tensor_tail F s t Pc η hη,
    submatrix_mul_equiv]

/-- **The concatenation over the longer lists** `𝒩' = 𝒩 ⊗ ℛ`, in the coordinates `𝒩 ⊗ (ℛ ⊗ ·)`: the concatenation over
`𝒩` of the wires with `ℛ` adjoined, followed by the concatenation over `ℛ`. -/
theorem concatGen_appendSort {X : Type} [Fintype X] [DecidableEq X] (Pc : F.Carrier X) :
    concatGen (CodeFamily.appendSort t s) Pc (Y := Y) =
      (((1 : Matrix (F.Tup s) (F.Tup s) ℂ) ⊗ₖ concatGen t Pc (Y := Y)) *
        concatGen s ((longTailCarrier F t).tensor Pc) (Y := F.Tup t × Y)).submatrix
        (longMidEquiv F s t (X × Y)) (Prod.map (longMidEquiv F s t X) (longMidEquiv F s t Y)) := by
  ext ⟨z', x, y⟩ ⟨⟨a', x'⟩, ⟨b', y'⟩⟩
  rw [← F.tupJoin_tupSplit t s z', ← F.tupJoin_tupSplit t s a', ← F.tupJoin_tupSplit t s b']
  generalize (F.tupSplit t s z').1 = z
  generalize (F.tupSplit t s z').2 = zt
  generalize (F.tupSplit t s a').1 = a
  generalize (F.tupSplit t s a').2 = ra
  generalize (F.tupSplit t s b').1 = b
  generalize (F.tupSplit t s b').2 = rb
  simp only [concatGen, of_apply, submatrix_apply, longMidEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.prodAssoc_apply, Equiv.refl_apply, CodeFamily.tupJoinEquiv, Equiv.coe_fn_symm_mk,
    F.tupSplit_tupJoin, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply]
  rw [F.sum_tupJoin t s]
  simp only [F.frameMul_appendSort t s]
  have hL : ∀ (ζs : F.Tup s) (ζt : F.Tup t),
      F.framePassage Pc (CodeFamily.appendSort t s) (x', F.tupJoin t s b rb) (F.tupJoin t s ζs ζt, x) =
        ∑ m, cableBlocks (fun i => Pc.pass (s i)) b ζs x' m * cableBlocks (fun i => Pc.pass (t i)) rb ζt m x := by
    intro ζs ζt
    change cableBlocks (fun i => Pc.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s b rb)
      (F.tupJoin t s ζs ζt) x' x = _
    rw [F.cableBlocks_appendSort (fun r => Pc.pass r) t s, Matrix.mul_apply]
  have hR : ∀ (w : F.Tup s) (A : F.Tup t) (m : X),
      star (F.framePassage ((longTailCarrier F t).tensor Pc) s ((ra, x'), b) (w, (A, m))) =
        ∑ h, F.tailCross t s w h A ra * star (cableBlocks (fun i => Pc.pass (s i)) b h x' m) := by
    intro w A m
    change star (cableBlocks (fun i => ((longTailCarrier F t).tensor Pc).pass (s i)) b w (ra, x') (A, m)) = _
    rw [F.cableBlocks_tensor (longTailCarrier F t) Pc s, star_sum]
    apply Finset.sum_congr rfl; intro h _
    rw [star_mul', F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t)]
    rfl
  have hP : ∀ (m : X) (ζt : F.Tup t), star (F.framePassage Pc t (m, rb) (ζt, x)) =
      star (cableBlocks (fun i => Pc.pass (t i)) rb ζt m x) := fun _ _ => rfl
  simp only [hL, hR, star_sum, star_mul', Fintype.sum_prod_type, Prod.mk.injEq]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [CodeFamily.sum_five_comm_append']
  apply Finset.sum_congr rfl; intro A _
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro ζt _
  rw [hP]
  ring

end Append

end SymPlGH.Paper.Section15Steps
