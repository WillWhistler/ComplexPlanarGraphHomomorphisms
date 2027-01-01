module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# Ordered exterior block of one neutral-cable star fan

The boundary of a fan between cables labelled `a` and `b` carries
`N - 1` consecutive copies of `a`, followed by one copy of `b`.
Its noncommutative ordered product is `a^(N-1) * b`.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G : Type} [Group G]

/-- The block of `N` group elements: `N - 1` copies of `a` followed by `b`. -/
def starFanGroupBlock (N : ℕ) (hN : 0 < N)
    (a b : G) : Fin N → G :=
  (Fin.snoc (fun _ : Fin (N-1) => a) b) ∘
    Fin.cast (by omega : N = (N-1)+1)

omit [Group G] in theorem starFanGroupBlock_list
    (N : ℕ) (hN : 0 < N) (a b : G) :
    List.ofFn (starFanGroupBlock N hN a b) =
      List.replicate (N-1) a ++ [b] := by
  have hcount : N = (N-1)+1 := by omega
  have hlist :
      List.ofFn (starFanGroupBlock N hN a b) =
        List.ofFn (Fin.snoc (fun _ : Fin (N-1) => a) b) := by
    unfold starFanGroupBlock
    exact (List.ofFn_congr hcount.symm
      (Fin.snoc (fun _ : Fin (N-1) => a) b)).symm
  rw [hlist, Fin.snoc_eq_append, List.ofFn_fin_append]
  simp

end SymPlGH.Core
