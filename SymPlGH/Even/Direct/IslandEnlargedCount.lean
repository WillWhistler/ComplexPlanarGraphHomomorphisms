module

public import SymPlGH.Even.Direct.Replay.ReplayGood
public import SymPlGH.Even.Direct.IslandEnlarged

/-!
# The constructors of the enlarged recipe of an island owner

Lemmas 14.23 and 14.37.

The enlarged recipe `islandJE` of an island owner with the grafts `gs` has `18 · |gs| + 6 · Σ_g |g.links| + 1`
constructors (`nodeCount_islandJE`): a decoder step has 9, an enlarged leaf 15, each strip of a chain adds 6, each of
the `|gs| - 1` splits of the enlarged COPY adds 3 (the split coupon, its composite and the tensor product beside the
branch), and the unit of the enlarged COPY and the closure add 4.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace TreeAddrs

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)

/-- An enlarged branch has `15` constructors and `6` more per strip of its chain. -/
theorem nodeCount_enlargedBranch (dec j : ℕ) :
    ∀ (k : ℕ) (links : List StripLink), (ta.enlargedBranch ea ws lab A dec j k links).nodeCount = 15 + 6 * links.length
  | _, [] => rfl
  | k, _ :: rest => by
      have h := nodeCount_enlargedBranch dec j (k + 1) rest
      simp only [enlargedBranch, Expr.nodeCount, h, List.length_cons]
      omega

/-- The enlarged COPY of the legs: `18` constructors per graft, `6` per strip, less the `3` of the split it lacks. -/
theorem nodeCount_enlargedComb :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] →
      (ta.enlargedComb ea ws lab A j gs).nodeCount + 3 =
        18 * gs.length + 6 * (gs.map fun g => g.links.length).sum
  | _, [], h => absurd rfl h
  | j, [g], _ => by
      simp only [enlargedComb, nodeCount_enlargedBranch, List.length_singleton, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
  | j, g :: g' :: gs, _ => by
      have h := nodeCount_enlargedComb (j + 1) (g' :: gs) (List.cons_ne_nil _ _)
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h ⊢
      simp only [enlargedComb, Expr.nodeCount, nodeCount_enlargedBranch]
      omega

end TreeAddrs

/-- **The enlarged recipe of an island owner has `18 · |gs| + 6 · Σ_g |g.links| + 1` constructors**
(Lemmas 14.23 and 14.37): linear in its grafts and strips. -/
theorem nodeCount_islandJE (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) (A : ℕ)
    (ad : IslandAddrs) (N chartL : ℕ) {gs : List GraftedDecoder} (hgs : gs ≠ []) :
    (islandJE ta ea ws lab A ad N chartL gs).nodeCount =
      18 * gs.length + 6 * (gs.map fun g => g.links.length).sum + 1 := by
  have h := ta.nodeCount_enlargedComb ea ws lab A 0 gs hgs
  simp only [islandJE, TreeAddrs.enlargedTree, Expr.nodeCount]
  omega

end SymPlGH.Record.Direct
