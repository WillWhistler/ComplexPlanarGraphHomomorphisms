module

public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus
public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Conv

/-!
# Facts about lists of natural numbers

Lookups by position in a list without repetitions, lists of values on a range, zipping with a
default, rotation by one, and the product of point indicators.
-/

@[expose] public section

namespace SymPlGH.Paper

theorem idxOf_getElem_of_nodup {l : List ℕ} (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  have hm : l.idxOf l[i] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact (hl.getElem_inj_iff (hi := hm) (hj := hi)).mp (List.getElem_idxOf hm)

theorem lookup_of_mem {P : List (ℕ × ℕ)} (hP : (P.map Prod.fst).Nodup) {k v : ℕ}
    (hkv : (k, v) ∈ P) :
    (P.map Prod.snd)[(P.map Prod.fst).idxOf k]?.getD 0 = v := by
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hkv
  have hk : (P.map Prod.fst)[i]'(by simpa using hi) = k := by simp [hiv]
  have hidx : (P.map Prod.fst).idxOf k = i := by
    rw [← hk]
    exact idxOf_getElem_of_nodup hP i _
  rw [hidx]
  simp [hi, hiv]

theorem range_map_eq_ofFn {α : Type} (w : ℕ) (g : ℕ → α) :
    (List.range w).map g = List.ofFn fun i : Fin w => g i := by
  apply List.ext_getElem <;> simp

theorem mapIdx_getD_eq_zip (l l' : List ℕ) (h : l'.length = l.length) :
    l.mapIdx (fun i a => (a, l'[i]?.getD 0)) = l.zip l' := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have hi : i < l'.length := by simp at h1; omega
  simp [List.getElem?_eq_getElem hi]

theorem drop_one_append_take_one (l : List ℕ) : l.drop 1 ++ l.take 1 = l.rotate 1 := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  · rw [List.rotate_eq_drop_append_take (by simp)]

theorem prod_indicator_list {K : Type} [Field K] (cs : List ℕ) (n : ℕ) :
    (cs.map fun c => if c = n then (1 : K) else 0).prod = if ∀ c ∈ cs, c = n then 1 else 0 := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : a = n <;> simp [ha]

end SymPlGH.Paper
