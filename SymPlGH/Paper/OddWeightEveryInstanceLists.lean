module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.SplitLengths
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Take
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
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Lists of blocks of a concatenated labelling

A labelling `z` of a concatenation of blocks of sizes `n i` (indexed by `finSigmaFinEquiv`) is
written out as the concatenation of the lists of its blocks, and splitting its list at the sizes
returns the lists of the blocks.

* `ofFn_eq_flatten_blocks`: `List.ofFn z` is the concatenation of the lists of the blocks;
* `splitLengths_ofFn_blocks`: splitting `List.ofFn z` at the sizes gives the lists of the blocks.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open scoped BigOperators

/-- Reading a concatenation at the start of its `i`-th list. -/
theorem getElem_flatten_prefix {α : Type} :
    ∀ (L : List (List α)) (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < L[i].length)
      (h : ((L.take i).map List.length).sum + j < L.flatten.length),
      L.flatten[((L.take i).map List.length).sum + j] = L[i][j]
  | [], i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: L, 0, _, j, hj, h => by
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatten_cons]
      rw [List.getElem_append_left (by simpa using hj)]
      rfl
  | a :: L, i + 1, hi, j, hj, h => by
      have hi' : i < L.length := by simpa using hi
      have hj' : j < L[i].length := by simpa using hj
      have key := getElem_flatten_prefix L i hi' j hj'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      exact key (by simp only [List.length_flatten, List.flatten_cons, List.length_append,
        List.sum_cons, List.map_cons, List.take_succ_cons] at h ⊢; omega)

/-- A labelling of a concatenation is the concatenation of the lists of its blocks. -/
theorem ofFn_eq_flatten_blocks {α : Type} {m : ℕ} {n : Fin m → ℕ} (z : Fin (∑ i, n i) → α) :
    List.ofFn z =
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n i) => z (finSigmaFinEquiv ⟨i, j⟩)).flatten := by
  have hlen : (List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n i) =>
      z (finSigmaFinEquiv ⟨i, j⟩)).flatten.length = ∑ i, n i := by
    simp [List.length_flatten, List.sum_ofFn]
  apply List.ext_getElem (by rw [List.length_ofFn, hlen])
  intro k hk hk'
  rw [List.getElem_ofFn]
  obtain ⟨⟨i, j⟩, hij⟩ := finSigmaFinEquiv.surjective (⟨k, by simpa using hk⟩ : Fin (∑ i, n i))
  have hval : k = (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (n i)) : ℕ) := by rw [hij]
  have hpre : ((List.take i.val (List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n i) =>
      z (finSigmaFinEquiv ⟨i, j⟩))).map List.length).sum = ∑ i' : Fin i.val, n (Fin.castLE i.2.le i') := by
    rw [List.map_take, List.map_ofFn]
    have : (List.length ∘ fun i : Fin m => List.ofFn fun j : Fin (n i) => z (finSigmaFinEquiv ⟨i, j⟩)) = n := by
      funext i; simp
    rw [this, ← Fin.ofFn_take_eq_take_ofFn i.2.le, List.sum_ofFn]
    rfl
  have hk2 : k = ((List.take i.val (List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n i) =>
      z (finSigmaFinEquiv ⟨i, j⟩))).map List.length).sum + j.val := by
    rw [hval, finSigmaFinEquiv_apply, hpre]
  have := getElem_flatten_prefix (List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n i) =>
      z (finSigmaFinEquiv ⟨i, j⟩)) i.val (by simp) j.val (by simp) (by rw [← hk2]; exact hk')
  simp only [← hk2] at this
  rw [this]
  simp only [List.getElem_ofFn]
  congr 1
  simp only [Fin.eta]
  exact hij.symm

/-- Two lists of lists with the same lengths and the same concatenation are equal. -/
theorem eq_of_flatten_eq {α : Type} :
    ∀ (L L' : List (List α)), L.map List.length = L'.map List.length → L.flatten = L'.flatten → L = L'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: L, b :: L', h, hf => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.flatten_cons] at hf
      obtain ⟨hab, hrest⟩ := List.append_inj hf h.1
      rw [hab, eq_of_flatten_eq L L' h.2 hrest]

/-- **Splitting a concatenated labelling at the sizes of the blocks gives the lists of the blocks.** -/
theorem splitLengths_ofFn_blocks {α : Type} {m : ℕ} {n : Fin m → ℕ} (z : Fin (∑ i, n i) → α) :
    (List.ofFn n).splitLengths (List.ofFn z) =
      List.ofFn fun i : Fin m => List.ofFn fun j : Fin (n i) => z (finSigmaFinEquiv ⟨i, j⟩) := by
  have hsum : (List.ofFn n).sum = (List.ofFn z).length := by simp [List.sum_ofFn]
  apply eq_of_flatten_eq
  · rw [List.map_splitLengths_length _ _ hsum.le, List.map_ofFn]
    congr 1
    funext i
    simp
  · rw [List.flatten_splitLengths _ _ hsum.ge, ← ofFn_eq_flatten_blocks]

end SymPlGH.Paper.OddWeightEveryInstance
