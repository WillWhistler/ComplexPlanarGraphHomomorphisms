module

public import SymPlGH.Paper.Section14StepsCrossingLabels

/-!
# The carried passage at matched vectors (Lemma 14.42, the range of the squares)

If `F_{B𝔻} (S ⊗ 1) = (1 ⊗ T) F_{𝔻B}` and, for one pair `(a, b)`, a nonzero vector `ξ` of `X` is matched for `f` at
`a` and for `g` at `b` (`f_{a'a} ξ = [a' = a] ξ`, `g_{b'b} ξ = [b' = b] ξ`), and `S(e_a ⊗ e_b) = e_b ⊗ e_a`, then
`T(e_a ⊗ e_b) = e_b ⊗ e_a` (`carried_apply_of_matched`): both sides applied to `e_a ⊗ e_b ⊗ ξ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCrossingAnchor

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

theorem cable_apply_matched {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {ξ : X → ℂ} {a : A} {b : B}
    (tf : ∀ a', passageBlock f a' a *ᵥ ξ = if a' = a then ξ else 0)
    (tg : ∀ b', passageBlock g b' b *ᵥ ξ = if b' = b then ξ else 0) (x' : X) (a' : A) (b' : B) :
    ∑ x, successiveCablePassage f g (x', (a', b')) ((a, b), x) * ξ x = if a' = a ∧ b' = b then ξ x' else 0 := by
  have e : ∑ x, successiveCablePassage f g (x', (a', b')) ((a, b), x) * ξ x =
      (passageBlock f a' a *ᵥ (passageBlock g b' b *ᵥ ξ)) x' := by
    rw [Matrix.mulVec_mulVec]; rfl
  rw [e, tg]
  by_cases h2 : b' = b
  · rw [if_pos h2, tf]
    by_cases h1 : a' = a <;> simp [h1, h2]
  · simp [h2]

/-- **The carried passage at matched vectors.** -/
theorem carried_apply_of_matched {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    {S T : Matrix (B × A) (A × B) ℂ}
    (h : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T)
    {ξ : X → ℂ} (live : ξ ≠ 0) {a : A} {b : B}
    (tf : ∀ a', passageBlock f a' a *ᵥ ξ = if a' = a then ξ else 0)
    (tg : ∀ b', passageBlock g b' b *ᵥ ξ = if b' = b then ξ else 0)
    (hS : S *ᵥ Pi.single (a, b) 1 = Pi.single (b, a) 1) :
    T *ᵥ Pi.single (a, b) 1 = Pi.single (b, a) 1 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, ξ x ≠ 0 := by
    by_contra hne; exact live (funext fun x => by_contra fun hx => hne ⟨x, hx⟩)
  have hScol : ∀ b₂ a₂, S (b₂, a₂) (a, b) = if b₂ = b ∧ a₂ = a then 1 else 0 := by
    intro b₂ a₂
    have := congrFun hS (b₂, a₂)
    rw [Matrix.mulVec_single_one] at this
    simp only [Matrix.col_apply, Pi.single_apply, Prod.mk.injEq] at this
    exact this
  funext ⟨b₁, a₁⟩
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply]
  unfold TypedReferenceNatural at h
  let v : (A × B) × X → ℂ := fun p => if p.1 = (a, b) then ξ p.2 else 0
  have e := congrFun (congrArg (· *ᵥ v) h) (x₀, (b₁, a₁))
  simp only [← Matrix.mulVec_mulVec] at e
  have lhs : (successiveCablePassage g f *ᵥ ((S ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v)) (x₀, (b₁, a₁)) =
      if b₁ = b ∧ a₁ = a then ξ x₀ else 0 := by
    have hv : (S ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v = fun p => if p.1 = (b, a) then ξ p.2 else 0 := by
      funext ⟨⟨b₂, a₂⟩, x⟩
      simp only [v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
        mul_ite, mul_zero, mul_one, Prod.mk.injEq]
      rw [Finset.sum_eq_single a (fun a₃ _ ha => Finset.sum_eq_zero fun b₃ _ => Finset.sum_eq_zero fun _ _ => by
        simp [ha]) (by simp), Finset.sum_eq_single b (fun b₃ _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb])
        (by simp)]
      rw [Finset.sum_eq_single x (fun x₃ _ hx => by simp [Ne.symm hx]) (by simp)]
      simp only [and_self, if_true, hScol]
      by_cases h1 : b₂ = b <;> by_cases h2 : a₂ = a <;> simp [h1, h2]
    rw [hv]
    have := cable_apply_matched (f := g) (g := f) tg tf x₀ b₁ a₁
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b₂ _ hb => Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hb]) (by simp), Finset.sum_eq_single a (fun a₂ _ ha => Finset.sum_eq_zero fun _ _ => by simp [ha])
      (by simp)]
    simp only [if_true]
    exact this
  have rhs : ((1 : Matrix X X ℂ) ⊗ₖ T *ᵥ (successiveCablePassage f g *ᵥ v)) (x₀, (b₁, a₁)) =
      T (b₁, a₁) (a, b) * ξ x₀ := by
    have hv : successiveCablePassage f g *ᵥ v = fun p => if p.2 = (a, b) then ξ p.1 else 0 := by
      funext ⟨x', a', b'⟩
      have := cable_apply_matched tf tg x' a' b'
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v]
      rw [Finset.sum_eq_single a (fun a₂ _ ha => Finset.sum_eq_zero fun b₂ _ => by simp [ha])
        (by simp), Finset.sum_eq_single b (fun b₂ _ hb => by simp [hb]) (by simp)]
      simp only [if_true, this, Prod.mk.injEq]
    rw [hv]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
    simp [Prod.mk.injEq, ite_and]
  rw [lhs, rhs] at e
  simp only [Pi.single_apply, Prod.mk.injEq]
  by_cases hh : b₁ = b ∧ a₁ = a
  · rw [if_pos hh] at e ⊢
    exact mul_right_cancel₀ hx₀ (e.symm.trans (one_mul _).symm)
  · rw [if_neg hh] at e ⊢
    exact (mul_eq_zero.mp e.symm).resolve_right hx₀

end SymPlGH.Paper.StepsCrossingAnchor
