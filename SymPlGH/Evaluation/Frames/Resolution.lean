module

public import SymPlGH.Evaluation.Frames.Projections

/-!
# Resolving a reference edge

Lemma 13.27 in the code coordinates of Lemma 13.19. The regular algebra
`K` is the function algebra of the regular lists, and the outer bimodule
`E = K ⊗ K` has basis `δ_u ⊗ δ_v`. A group acting simply transitively on
the lists gives the maps
`π_g (δ_u ⊗ δ_v) = [v = u ∘ g] δ_u`, with `π_g π_h* = [g = h] I` and
`∑_g π_g* π_g = I`. Reading one slot on both references multiplies by
`[u_s(j) = v_s(i)]`, which is the sum of `π_g* π_g` over the `g` with
`g_s(i) = j` (rule 3); the product over all slots selects one permutation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Matrix

section Action

variable {L G : Type} [Fintype L] [DecidableEq L] [Fintype G] [DecidableEq G]
variable (act : L → G → L)

/-- The projection `π_g* π_g` onto the graph of `g`. -/
def graphProjection (g : G) : Matrix (L × L) (L × L) ℂ :=
  diagonal fun uv => if uv.2 = act uv.1 g then 1 else 0

end Action

section Lists

variable {σ : Type} [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (X : σ → Type)
variable [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- The regular lists: one bijection `[n_s] → X_s` per sort. -/
abbrev RegularList := (s : σ) → (Fin (n s) ≃ X s)

/-- Independent slot permutations in each sort. -/
abbrev SlotPerm := (s : σ) → Equiv.Perm (Fin (n s))

/-- `u ∘ g`. -/
def relabel (u : RegularList n X) (g : SlotPerm n) : RegularList n X := fun s => (g s).trans (u s)

end Lists

end SymPlGH.Evaluation.Frames
