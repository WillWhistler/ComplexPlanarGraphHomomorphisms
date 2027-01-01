/-
Provenance. Copied from the `undec-formal` repository at revision
`360b06e0919b7e9a910fdee5caebb34b2a02ad22`:
* `TauCeti/Computability/Primrec/List.lean` (all declarations) and
  `TauCeti/Data/List/Sections.lean` (all declarations). Original notice:
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license. Authors: The Tau Ceti contributors.
  See `licenses/TauCeti-Apache-2.0.txt`.
* `Undec/Recognition/SearchSpace.lean` (only `boundedLists`,
  `mem_boundedLists`, `boundedLists_primrec`) and
  `Undec/Recognition/ChargeSearch.lean` (only `zipWith_primrec`, made
  public).
Changes: module wrappers and project imports removed; namespace
`Undec.Recognition` renamed to `SymPlGH.Decision`.
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Sections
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Primitive-recursive list operations for the decision procedure

Rotation, first-success search, replication, sections, products and sums of
lists are primitive recursive. `boundedLists` enumerates all words of length
at most a bound over a finite alphabet, including the empty word.

Used by the decision procedure, Lemma 45.3 (finite
enumerations of discrete choices).
-/

@[expose] public section

namespace Primrec

variable {α : Type*} [Primcodable α]

/-- The first element of a list passing a test, if any, is primitive recursive, uniformly in a
parameter on which the list and the test depend primitive recursively
(Lemma 45.3). -/
theorem list_find? {β : Type*} [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).find? (p a) :=
  (list_getElem?.comp hf (list_findIdx hf hp)).of_eq fun _ =>
    List.find?_eq_getElem?_findIdx.symm

/-- The list of `n` copies of an element is primitive recursive in `n` and the element. -/
theorem list_replicate : Primrec₂ (List.replicate : ℕ → α → List α) :=
  (nat_rec' fst (const []) (list_cons.comp (snd.comp fst) (snd.comp snd)).to₂).to₂.of_eq
    fun n a => by induction n <;> simp_all [List.replicate_succ]

/-- The sections of a list of lists, all ways of choosing one entry from each list, are
primitive recursive (Lemma 45.3). -/
theorem list_sections : Primrec (List.sections : List (List α) → List (List α)) := by
  have step : Primrec₂ fun (_ : List (List α)) (q : List α × List (List α)) =>
      q.2.flatMap fun s => q.1.map fun a => a :: s :=
    (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp snd (snd.comp fst)).to₂).to₂).to₂
  exact (list_foldr .id (const [[]]) step).of_eq fun L => by
    induction L <;> simp_all [List.sections]

/-- The sum of a list is primitive recursive when addition is. Mathlib's `Primrec.list_sum` is
the special case of lists of natural numbers. -/
theorem list_sum_of_add [Add α] [Zero α] (hadd : Primrec₂ ((· + ·) : α → α → α)) :
    Primrec (List.sum : List α → α) :=
  (list_foldr .id (const 0) (hadd.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
    induction l <;> simp_all

end Primrec

namespace PrimrecRel

end PrimrecRel

namespace List

variable {α : Type*} [Primcodable α]

end List

namespace List

variable {α : Type*}

/-- The sections of `n` copies of `l` are the lists of length `n` all of whose entries lie
in `l` (Lemma 45.3). -/
theorem mem_sections_replicate {l f : List α} {n : ℕ} :
    f ∈ (replicate n l).sections ↔ f.length = n ∧ ∀ a ∈ f, a ∈ l := by
  rw [mem_sections]
  induction n generalizing f with
  | zero => cases f <;> simp
  | succ n ih => cases f <;> simp [replicate_succ, ih, and_left_comm]

end List

namespace SymPlGH.Decision

open Primrec in
/-- `List.zipWith` is primitive recursive for a primitive recursive operation. It
truncates to the shorter list, so check lengths first (Lemma 45.3). -/
theorem zipWith_primrec {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (fallback : C) {f : A → B → C} (hf : Primrec₂ f) : Primrec₂ (List.zipWith f) := by
  let T := List A × List B
  let P := T × ℕ
  have size : Primrec (fun p : T => min p.1.length p.2.length) :=
    nat_min.comp (list_length.comp fst) (list_length.comp snd)
  have as : Primrec (fun p : P => p.1.1[p.2]?) := list_getElem?.comp (fst.comp fst) snd
  have bs : Primrec (fun p : P => p.1.2[p.2]?) := list_getElem?.comp (snd.comp fst) snd
  have pair : Primrec (fun p : P => (p.1.1[p.2]?.bind fun a => p.1.2[p.2]?.map (f a)).getD fallback) :=
    option_getD.comp (option_bind as (option_map (bs.comp fst) (hf.comp (snd.comp fst) snd).to₂).to₂) (const fallback)
  refine (list_map (list_range.comp size) pair.to₂).to₂.of_eq fun xs ys => ?_
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have lengths : i < xs.length ∧ i < ys.length := by
      simpa only [List.length_zipWith, lt_min_iff] using hi
    simp [getElem?_pos, lengths.1, lengths.2]

end SymPlGH.Decision
