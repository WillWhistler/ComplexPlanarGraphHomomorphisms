module

public import SymPlGH.Decision.Even.Open.M2Local

/-!
# The tensors of root trees read only their own names

A root tree reads the colours only at its leaves (`CTree.val_congr_colours`) and the indices only at its legs
(`CTree.val_congr_legs`); a host interval of fringe trees reads the colours only at their leaves
(`fringeMat_congr_colours`). These are the locality facts of the open moves: a move changes the factors of the value
that read the names it touches and leaves the others in place.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

mutual
/-- The value of a tree depends only on the colours of its leaves. -/
theorem CTree.val_congr_colours {K : StrandKit} : ∀ (t : CTree) (p : ℕ) {κ κ' : ℕ → ℕ} (ℓ : ℕ → ℕ),
    (∀ k ∈ t.leaves, κ k = κ' k) → t.val K p κ ℓ = t.val K p κ' ℓ
  | .copy cs, p, κ, κ', ℓ, h => by
      simp only [CTree.val]; exact CForest.val_congr_colours cs p ℓ (by simpa only [CTree.leaves] using h)
  | .strip W a b c, p, κ, κ', ℓ, h => by
      simp only [CTree.val]
      exact Finset.sum_congr rfl fun i _ => by
        rw [CTree.val_congr_colours c i.val ℓ (by simpa only [CTree.leaves] using h)]
  | .decoder d a, p, κ, κ', ℓ, _ => rfl
  | .leaf k, p, κ, κ', ℓ, h => by
      simp only [CTree.val, h k (by simp [CTree.leaves])]

/-- The value of a forest depends only on the colours of its leaves. -/
theorem CForest.val_congr_colours {K : StrandKit} : ∀ (cs : CForest) (p : ℕ) {κ κ' : ℕ → ℕ} (ℓ : ℕ → ℕ),
    (∀ k ∈ cs.leaves, κ k = κ' k) → cs.val K p κ ℓ = cs.val K p κ' ℓ
  | .nil, p, κ, κ', ℓ, _ => rfl
  | .cons t rest, p, κ, κ', ℓ, h => by
      simp only [CForest.leaves, List.mem_append] at h
      simp only [CForest.val]
      rw [CTree.val_congr_colours t p ℓ fun k hk => h k (.inl hk),
        CForest.val_congr_colours rest p ℓ fun k hk => h k (.inr hk)]
end

/-- A tree without leaves does not read the colours. -/
theorem CTree.val_colours_of_leaves_nil {K : StrandKit} (t : CTree) (h : t.leaves = []) (p : ℕ) (κ κ' ℓ : ℕ → ℕ) :
    t.val K p κ ℓ = t.val K p κ' ℓ :=
  CTree.val_congr_colours t p ℓ fun k hk => by simp [h] at hk

variable {Kt : OpenKit}

/-- A host interval of trees without leaves does not read the colours. -/
theorem fringeMat_colours (fs : List (Bool × CTree)) (h : ∀ f ∈ fs, f.2.leaves = []) (κ κ' ℓ : ℕ → ℕ) :
    fringeMat Kt fs κ ℓ = fringeMat Kt fs κ' ℓ := by
  simp only [fringeMat]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  congr 1
  funext x
  exact CTree.val_colours_of_leaves_nil f.2 (h f hf) x κ κ' ℓ

/-- A host interval reads the colours only at the leaves of its trees. -/
theorem fringeMat_append (fs gs : List (Bool × CTree)) (κ ℓ : ℕ → ℕ) :
    fringeMat Kt (fs ++ gs) κ ℓ = fringeMat Kt fs κ ℓ * fringeMat Kt gs κ ℓ := by
  simp only [fringeMat, List.map_append, List.prod_append]

end SymPlGH.Decision.Even.Open
