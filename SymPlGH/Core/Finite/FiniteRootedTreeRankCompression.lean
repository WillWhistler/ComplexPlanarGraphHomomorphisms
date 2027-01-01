module

public import SymPlGH.Core.Finite.FiniteGroupRootedGauge

/-!
# Bounded ranks for finite rooted trees

A supplied rank may contain arbitrarily large natural numbers. The
number of vertices with rank at most the current rank gives an
equivalent strict parent order bounded by the vertex count. This
normalization uses finite comparisons only and preserves the root and
parent pointers.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V : Type} [Fintype V]

namespace RankedRootedTree

/-- Count vertices at or below the supplied rank. -/
def boundedRank (tree : RankedRootedTree V) (v : V) : ℕ :=
  ((Finset.univ : Finset V).filter
    (fun w => tree.rank w ≤ tree.rank v)).card

/-- The bounded rank preserves the strict order of the original ranks. -/
theorem boundedRank_strictMono_on_rank
    (tree : RankedRootedTree V)
    {u v : V} (h : tree.rank u < tree.rank v) :
    tree.boundedRank u < tree.boundedRank v := by
  let low : Finset V := (Finset.univ : Finset V).filter
    (fun w => tree.rank w ≤ tree.rank u)
  let high : Finset V := (Finset.univ : Finset V).filter
    (fun w => tree.rank w ≤ tree.rank v)
  have hsubset : low ⊆ high := by
    intro w hw
    simp only [low, high, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw ⊢
    omega
  have hstrict : low ⊂ high :=
    (Finset.ssubset_iff_of_subset hsubset).2
      ⟨v, by simp [high], by simp [low]; omega⟩
  exact Finset.card_lt_card hstrict

/-- A finite tree with the same root and parent pointers, but with
every rank bounded by the number of vertices. -/
def compressRank (tree : RankedRootedTree V) :
    RankedRootedTree V where
  root := tree.root
  parent := tree.parent
  rank := tree.boundedRank
  decrease := by
    intro v hv
    exact tree.boundedRank_strictMono_on_rank
      (tree.decrease v hv)

/-- Compressing the ranks keeps the root. -/
@[simp] theorem compressRank_root (tree : RankedRootedTree V) :
    tree.compressRank.root = tree.root := rfl

/-- Compressing the ranks keeps the parents. -/
@[simp] theorem compressRank_parent (tree : RankedRootedTree V)
    (v : V) :
    tree.compressRank.parent v = tree.parent v := rfl

end RankedRootedTree

end SymPlGH.Core
