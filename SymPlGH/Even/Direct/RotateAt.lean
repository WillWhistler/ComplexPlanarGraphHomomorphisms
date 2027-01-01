module

public import Mathlib.Data.List.Rotate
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

/-!
# A list read from one of its entries

See Section 14. The COPY node of a vertex lists its legs in the rotation at
the vertex: they are the roots of a list of darts on which the cyclic successor is `rot ∘ rot`, the next black dart,
the colours alternating around a vertex. Read from the leg of a dart `d`, the legs start with the root of `d`, then
the root of `rot (rot d)`, and end with the root of the dart `x` with `rot (rot x) = d`.

* `rotateAt a l`: the rotation of `l` that starts at `a`.
* `rotateAt_isRotated`, `rotateAt_perm`, `rotateAt_nodup`: it is a rotation of `l`.
* `rotateAt_eq_cons`, `rotateAt_tail_eq`: for `a ∈ l` it is `a` followed by the entries after `a`, then the entries
  before `a`; `rotateAt_tail_perm`: the entries after `a` are a permutation of `l.erase a`.
* `rotateAt_map`, `rotateAt_head`, `rotateAt_second`, `rotateAt_last`: the legs of a COPY node read from one leg.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- The list `l` read from the entry `a`: the rotation of `l` that starts at `a`. -/
def rotateAt (a : ℕ) (l : List ℕ) : List ℕ := l.rotate (l.idxOf a)

/-- A list read from one of its entries is a rotation of it. -/
theorem rotateAt_isRotated (a : ℕ) (l : List ℕ) : (rotateAt a l).IsRotated l := List.IsRotated.forall l _

/-- A list read from one of its entries is a permutation of it. -/
theorem rotateAt_perm (a : ℕ) (l : List ℕ) : (rotateAt a l).Perm l := List.rotate_perm l _

/-- A list read from one of its entries has no repeats. -/
theorem rotateAt_nodup {a : ℕ} {l : List ℕ} (nd : l.Nodup) : (rotateAt a l).Nodup := List.nodup_rotate.mpr nd

/-- The entries before `a`. -/
theorem takeWhile_ne_eq_take (a : ℕ) (l : List ℕ) : l.takeWhile (· ≠ a) = l.take (l.idxOf a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      by_cases hb : b = a
      · subst hb
        rw [List.idxOf_cons_self, List.takeWhile_cons_of_neg (by simp)]
        rfl
      · rw [List.idxOf_cons_ne _ hb, List.takeWhile_cons_of_pos (by simpa using hb), ih]
        rfl

/-- The entries from `a` on. -/
theorem dropWhile_ne_eq_drop (a : ℕ) (l : List ℕ) : l.dropWhile (· ≠ a) = l.drop (l.idxOf a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      by_cases hb : b = a
      · subst hb
        rw [List.idxOf_cons_self, List.dropWhile_cons_of_neg (by simp)]
        rfl
      · rw [List.idxOf_cons_ne _ hb, List.dropWhile_cons_of_pos (by simpa using hb), ih]
        rfl

/-- **`l` read from `a`** is `a`, then the entries after `a`, then the entries before `a`. -/
theorem rotateAt_eq_cons {a : ℕ} {l : List ℕ} (h : a ∈ l) :
    rotateAt a l = a :: ((l.dropWhile (· ≠ a)).tail ++ l.takeWhile (· ≠ a)) := by
  have hi : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr h
  unfold rotateAt
  rw [dropWhile_ne_eq_drop, takeWhile_ne_eq_take, List.rotate_eq_drop_append_take hi.le,
    List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]
  rfl

/-- The tail of a list read from `a` is the part after `a` followed by the part before. -/
theorem rotateAt_tail_eq {a : ℕ} {l : List ℕ} (h : a ∈ l) :
    (rotateAt a l).tail = (l.dropWhile (· ≠ a)).tail ++ l.takeWhile (· ≠ a) := by
  rw [rotateAt_eq_cons h, List.tail_cons]

/-- A list read from a member starts with it. -/
theorem rotateAt_head {bs : List ℕ} {d : ℕ} (hd : d ∈ bs) : ∃ mid, rotateAt d bs = d :: mid :=
  ⟨_, rotateAt_eq_cons hd⟩

/-- **The entries after `a`** are a permutation of `l.erase a`. -/
theorem rotateAt_tail_perm {a : ℕ} {l : List ℕ} (h : a ∈ l) : (rotateAt a l).tail.Perm (l.erase a) := by
  have p : (rotateAt a l).Perm (a :: l.erase a) := (rotateAt_perm a l).trans (List.perm_cons_erase h)
  rw [rotateAt_eq_cons h] at p
  rw [rotateAt_tail_eq h]
  exact p.cons_inv

/-- The index of an image under a map injective on the list is the index of the original. -/
theorem idxOf_map_of_injOn {bs : List ℕ} {f : ℕ → ℕ} (inj : ∀ i ∈ bs, ∀ j ∈ bs, f i = f j → i = j) {d : ℕ}
    (hd : d ∈ bs) : (bs.map f).idxOf (f d) = bs.idxOf d := by
  induction bs with
  | nil => simp at hd
  | cons b bs ih =>
      by_cases hb : b = d
      · subst hb; simp [List.idxOf_cons_self]
      · have hfb : f b ≠ f d := fun h => hb (inj b List.mem_cons_self d hd h)
        have hd' : d ∈ bs := (List.mem_cons.mp hd).resolve_left (Ne.symm hb)
        rw [List.map_cons,List.idxOf_cons_ne _ hfb,List.idxOf_cons_ne _ hb,
          ih (fun i hi j hj => inj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)) hd']

/-- Reading the roots of the darts `bs` from the root of `d` is reading `bs` from `d`. -/
theorem rotateAt_map {bs : List ℕ} {f : ℕ → ℕ} (inj : ∀ i ∈ bs, ∀ j ∈ bs, f i = f j → i = j) {d : ℕ}
    (hd : d ∈ bs) : rotateAt (f d) (bs.map f) = (rotateAt d bs).map f := by
  unfold rotateAt
  rw [idxOf_map_of_injOn inj hd,List.map_rotate]

/-- **The second leg of a COPY node read from `d`** is the root of the next black dart `r d`. -/
theorem rotateAt_second {bs : List ℕ} (nd : bs.Nodup) (r : ℕ → ℕ) (fol : ∀ i ∈ bs, bs.formPerm i = r i) {d : ℕ}
    (hd : d ∈ bs) (two : 2 ≤ bs.length) : ∃ rest, rotateAt d bs = d :: r d :: rest := by
  obtain ⟨mid,hm⟩ := rotateAt_head hd
  have len : (rotateAt d bs).length = bs.length := List.length_rotate _ _
  have ndr : (rotateAt d bs).Nodup := rotateAt_nodup nd
  have folr : (rotateAt d bs).formPerm d = r d := by
    unfold rotateAt; rw [List.formPerm_rotate _ nd]; exact fol d hd
  cases mid with
  | nil => rw [hm] at len; simp at len; omega
  | cons x rest =>
      refine ⟨rest,?_⟩
      rw [hm] at folr ndr ⊢
      have : (d :: x :: rest).formPerm d = x := List.formPerm_apply_head _ _ _ ndr
      rw [this] at folr
      rw [folr]

/-- **The last leg of a COPY node read from `d`** is the root of the dart `x` with `r x = d`. -/
theorem rotateAt_last {bs : List ℕ} (nd : bs.Nodup) (r : ℕ → ℕ) (fol : ∀ i ∈ bs, bs.formPerm i = r i) {d : ℕ}
    (hd : d ∈ bs) (x : ℕ) (hx : x ∈ bs) (hrx : r x = d) (two : 2 ≤ bs.length) :
    ∃ mid, rotateAt d bs = d :: (mid ++ [x]) := by
  obtain ⟨mid,hm⟩ := rotateAt_head hd
  have len : (rotateAt d bs).length = bs.length := List.length_rotate _ _
  have folr : ∀ i ∈ rotateAt d bs, (rotateAt d bs).formPerm i = r i := by
    intro i hi; unfold rotateAt at hi ⊢; rw [List.formPerm_rotate _ nd]
    exact fol i ((List.mem_rotate).mp hi)
  have mne : mid ≠ [] := by
    intro h; rw [hm,h] at len; simp at len; omega
  obtain ⟨init,y,hy'⟩ := (List.eq_nil_or_concat mid).resolve_left mne
  have hy : mid = init ++ [y] := by rw [hy',List.concat_eq_append]
  refine ⟨init,?_⟩
  rw [hm,hy]
  -- the cyclic successor of the last element is the first
  have succ : (rotateAt d bs).formPerm y = d := by
    rw [hm,hy]
    simp
  have xIn : x ∈ rotateAt d bs := (List.mem_rotate).mpr hx
  have xy : x = y := by
    have := folr x xIn
    rw [hrx] at this
    have e := (rotateAt d bs).formPerm.injective (this.trans succ.symm)
    exact e
  rw [xy]

end SymPlGH.Record.Direct
