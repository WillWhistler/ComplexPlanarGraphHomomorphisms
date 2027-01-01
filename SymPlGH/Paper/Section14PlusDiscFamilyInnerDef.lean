module

public import SymPlGH.Paper.Section14PlusDiscNodeInvChild
public import SymPlGH.Paper.Section14PlusDiscNodeDec

/-! # Histories of cups placed strictly inside a disc, carrying the entries -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) {π : Type} (isDisc : π → Bool)
  (splitAt : ℕ → π → Option (π × π)) (cutAt : ℕ → ℕ → π → Option (π × π))

inductive DiscInnerE : Disc W A → List (List Step × List W × (List Step × ℕ × π)) → Disc W A →
    List (List Step × List W × (List Step × ℕ × π)) → (ℕ → ℕ) → Prop
  | refl (d : Disc W A) (E : List (List Step × List W × (List Step × ℕ × π))) : DiscInnerE d E d E id
  | cup {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ} (n : ℕ) (X : List W)
      (k : List Step × ℕ × π) :
      DiscInnerE d E F E' σ → F.Placeable K n → n ≠ 0 → n < (F.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      DiscInnerE d E (F.insertCup K n X) (insEL K isDisc splitAt cutAt F n X k E') (insShift n (2 * X.length) ∘ σ)

variable {K isDisc splitAt cutAt}

theorem DiscInnerE.toE {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : DiscInnerE K isDisc splitAt cutAt d E F E' σ) : DiscInsE K isDisc splitAt cutAt d E F E' σ := by
  induction h with
  | refl => exact .refl _ _
  | cup n X k _ hp _ hn hX ih => exact .cup n X k ih hp hn.le hX


end SymPlGH.Paper.Section14Composite
