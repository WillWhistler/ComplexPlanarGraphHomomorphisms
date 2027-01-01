module

public import Mathlib.Data.List.FinRange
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
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

@[expose] public section

namespace List

theorem map_coe_finRange (n : ℕ) :
    (finRange n).map (fun i : Fin n => i.val) = range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finRange_succ_last, map_append, map_map, range_succ]
      simpa only [Function.comp_def, Fin.val_castSucc, map_singleton,
        Fin.val_last, ih]

end List
