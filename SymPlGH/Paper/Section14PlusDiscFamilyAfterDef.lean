module

public import SymPlGH.Paper.Section14PlusDiscFamilyInnerDef

/-! # Interior placements beyond a protected prefix of the front -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) {π : Type} (isDisc : π → Bool)
  (splitAt : ℕ → π → Option (π × π)) (cutAt : ℕ → ℕ → π → Option (π × π))

inductive DiscAfterE (u : ℕ) : Disc W A → List (List Step × List W × (List Step × ℕ × π)) → Disc W A →
    List (List Step × List W × (List Step × ℕ × π)) → (ℕ → ℕ) → Prop
  | refl (d : Disc W A) (E : List (List Step × List W × (List Step × ℕ × π))) : DiscAfterE u d E d E id
  | cup {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ} (n : ℕ) (X : List W)
      (k : List Step × ℕ × π) :
      DiscAfterE u d E F E' σ → F.Placeable K n → u < n → n < (F.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      DiscAfterE u d E (F.insertCup K n X) (insEL K isDisc splitAt cutAt F n X k E') (insShift n (2 * X.length) ∘ σ)

variable {K isDisc splitAt cutAt}

variable {u : ℕ}

theorem DiscAfterE.toInner {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : DiscAfterE K isDisc splitAt cutAt u d E F E' σ) : DiscInnerE K isDisc splitAt cutAt d E F E' σ := by
  induction h with
  | refl => exact .refl _ _
  | cup n X k _ hp _ hn hX ih => exact .cup n X k ih hp (by omega) hn hX

theorem DiscAfterE.fix {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : DiscAfterE K isDisc splitAt cutAt u d E F E' σ) {j : ℕ} (hj : j ≤ u) : σ j = j := by
  induction h with
  | refl => rfl
  | cup n X k _ hp hlt hn hX ih =>
    rw [Function.comp_apply, ih]
    exact ite_eq_left (by omega)


end SymPlGH.Paper.Section14Composite
