/-
Copied from `planar-homomorphisms-lean/PlanarHom/CyclicRowCutUniqueness.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.GroupTheory.Perm.List
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-! A finite cyclic row cut at a specified closing dart is unique. This
eliminates the arbitrary initial representative chosen when rows are recovered
from a permutation certificate. -/

@[expose] public section

namespace PlanarHom
variable {D : Type} [DecidableEq D]

 theorem ending_words_eq (xs ys : List D) (a : D)
    (hx : (xs++[a]).Nodup) (hy : (ys++[a]).Nodup)
    (hm : ∀b,b∈xs++[a] ↔ b∈ys++[a])
    (hp : (xs++[a]).formPerm=(ys++[a]).formPerm) : xs++[a]=ys++[a] := by
  have hlen := ((List.perm_ext_iff_of_nodup hx hy).mpr hm).length_eq
  have hxp : (a::xs.reverse).Nodup := by simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using List.nodup_reverse.mpr hx
  have hyp : (a::ys.reverse).Nodup := by simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using List.nodup_reverse.mpr hy
  have hrev : (a::xs.reverse).formPerm=(a::ys.reverse).formPerm := by
    have hh := congrArg Inv.inv hp
    simpa only [←List.formPerm_reverse,List.reverse_append,List.reverse_singleton,
      List.singleton_append] using hh
  apply List.reverse_injective
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
  apply List.ext_getElem
  · simpa using hlen
  · intro i hi hj
    have hh := List.formPerm_pow_apply_head a xs.reverse hxp i
    have hk := List.formPerm_pow_apply_head a ys.reverse hyp i
    simp only [Nat.mod_eq_of_lt hi] at hh
    simp only [Nat.mod_eq_of_lt hj] at hk
    rw [←hh,←hk,hrev]
end PlanarHom
