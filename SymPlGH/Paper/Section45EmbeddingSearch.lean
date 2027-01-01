module

public import SymPlGH.Algorithm.Language.IntPrimrec
public import Mathlib.Computability.Partrec

/-!
# The searches of Lemma 45.3

* `searchList l p`: the first member of the list `l` at which the test `p` is true, found by a
  recursion over the positions; it is computable when the list and the test are
  (`searchList_computable`), it returns only members that pass (`searchList_spec`), and it
  returns something whenever some member passes (`searchList_isSome`).
* `boxLists B k`: the lists of `k` integers of absolute value at most `B`, `(2B + 1)^k` of them
  (`mem_boxLists`, `length_boxLists`), primitive recursive in `B` and `k`.
-/

@[expose] public section

namespace SymPlGH.Paper.EmbeddingBound

open SymPlGH.Decision (intAdd_primrec intMul_primrec intNatCast_primrec)
open SymPlGH.Algorithm.Language (intSub_primrec)

/-! ### Search in a list -/

/-- The search up to the position `k`. -/
def searchUpTo {β : Type} (l : List β) (p : β → Bool) (k : ℕ) : Option β :=
  Nat.rec (motive := fun _ => Option β) none
    (fun i acc => Option.casesOn acc ((l[i]?).bind fun x => cond (p x) (some x) none) some) k

/-- **The first member of `l` that passes the test `p`.** -/
def searchList {β : Type} (l : List β) (p : β → Bool) : Option β := searchUpTo l p l.length

theorem searchUpTo_zero {β : Type} (l : List β) (p : β → Bool) : searchUpTo l p 0 = none := rfl

theorem searchUpTo_succ {β : Type} (l : List β) (p : β → Bool) (k : ℕ) :
    searchUpTo l p (k + 1) = Option.casesOn (searchUpTo l p k)
      ((l[k]?).bind fun x => cond (p x) (some x) none) some := rfl

theorem searchUpTo_spec {β : Type} (l : List β) (p : β → Bool) (k : ℕ) {x : β}
    (h : searchUpTo l p k = some x) : x ∈ l ∧ p x = true := by
  induction k with
  | zero => simp [searchUpTo_zero] at h
  | succ k ih =>
    rw [searchUpTo_succ] at h
    rcases hacc : searchUpTo l p k with _ | y
    · rw [hacc] at h
      change ((l[k]?).bind fun x => cond (p x) (some x) none) = some x at h
      rcases hk : l[k]? with _ | z
      · rw [hk] at h; simp at h
      · rw [hk] at h
        simp only [Option.bind_some] at h
        cases hz : p z
        · rw [hz] at h; simp at h
        · rw [hz] at h
          simp only [cond_true, Option.some.injEq] at h
          subst h
          exact ⟨List.mem_of_getElem? hk, hz⟩
    · rw [hacc] at h
      change some y = some x at h
      simp only [Option.some.injEq] at h
      subst h
      exact ih hacc

theorem searchUpTo_isSome {β : Type} (l : List β) (p : β → Bool) (k : ℕ) {i : ℕ} (hi : i < k)
    {x : β} (hx : l[i]? = some x) (hp : p x = true) : (searchUpTo l p k).isSome := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [searchUpTo_succ]
    rcases hacc : searchUpTo l p k with _ | y
    · have hik : i = k := by
        by_contra hne
        have := ih (by omega)
        rw [hacc] at this
        simp at this
      subst hik
      change (((l[i]?).bind fun x => cond (p x) (some x) none)).isSome
      simp [hx, hp]
    · rfl

theorem searchList_spec {β : Type} {l : List β} {p : β → Bool} {x : β}
    (h : searchList l p = some x) : x ∈ l ∧ p x = true :=
  searchUpTo_spec l p _ h

theorem searchList_isSome {β : Type} {l : List β} {p : β → Bool} {x : β} (hx : x ∈ l)
    (hp : p x = true) : (searchList l p).isSome := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact searchUpTo_isSome l p _ hi (List.getElem?_eq_getElem hi) hp

/-- **The search is computable** when the list and the test are. -/
theorem searchList_computable {α β : Type} [Primcodable α] [Primcodable β] {g : α → List β}
    {p : α → β → Bool} (hg : Computable g) (hp : Computable₂ p) :
    Computable fun a => searchList (g a) (p a) := by
  have hstep : Computable₂ fun (a : α) (ia : ℕ × Option β) =>
      (Option.casesOn ia.2 (((g a)[ia.1]?).bind fun x => cond (p a x) (some x) none) some :
        Option β) := by
    refine Computable.option_casesOn (Computable.snd.comp Computable.snd) ?_ ?_
    · refine Computable.option_bind ?_ ?_
      · exact Computable.list_getElem?.comp (hg.comp Computable.fst)
          (Computable.fst.comp Computable.snd)
      · refine Computable.cond ?_ ?_ (Computable.const none)
        · exact hp.comp (Computable.fst.comp Computable.fst) Computable.snd
        · exact Computable.option_some.comp Computable.snd
    · exact (Computable.option_some.comp Computable.snd).to₂
  have := Computable.nat_rec (f := fun a => (g a).length) (g := fun _ => (none : Option β))
    (Computable.list_length.comp hg) (Computable.const none) hstep
  exact this.of_eq fun a => rfl

/-! ### Boxes of integer lists -/

/-- The integers of absolute value at most `B`. -/
def intRange (B : ℕ) : List ℤ := List.map (fun i : ℕ => (i : ℤ) - (B : ℤ)) (List.range (2 * B + 1))

theorem mem_intRange {B : ℕ} {z : ℤ} : z ∈ intRange B ↔ z.natAbs ≤ B := by
  unfold intRange
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · intro h
    refine ⟨(z + B).toNat, List.mem_range.2 (by omega), by omega⟩

theorem length_intRange (B : ℕ) : (intRange B).length = 2 * B + 1 := by simp [intRange]

/-- The lists of `k` integers of absolute value at most `B`. -/
def boxLists (B k : ℕ) : List (List ℤ) :=
  Nat.rec (motive := fun _ => List (List ℤ)) [[]]
    (fun _ acc => acc.flatMap fun l => (intRange B).map fun z => z :: l) k

theorem boxLists_zero (B : ℕ) : boxLists B 0 = [[]] := rfl

theorem boxLists_succ (B k : ℕ) :
    boxLists B (k + 1) = (boxLists B k).flatMap fun l => (intRange B).map fun z => z :: l := rfl

theorem mem_boxLists {B k : ℕ} {l : List ℤ} :
    l ∈ boxLists B k ↔ l.length = k ∧ ∀ z ∈ l, z.natAbs ≤ B := by
  induction k generalizing l with
  | zero =>
    rw [boxLists_zero, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.1 h
  | succ k ih =>
    rw [boxLists_succ]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨l', hl', z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 hl'
      refine ⟨by simp [h1], fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact mem_intRange.1 hz
      · exact h2 w hw
    · rintro ⟨h1, h2⟩
      obtain ⟨z, l', rfl⟩ : ∃ z l', l = z :: l' := by
        cases l with
        | nil => simp at h1
        | cons z l' => exact ⟨z, l', rfl⟩
      exact ⟨l', ih.2 ⟨by simpa using h1, fun w hw => h2 w (List.mem_cons_of_mem _ hw)⟩, z,
        mem_intRange.2 (h2 z List.mem_cons_self), rfl⟩

theorem length_boxLists (B k : ℕ) : (boxLists B k).length = (2 * B + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [boxLists_succ, List.length_flatMap]
    simp only [List.length_map, length_intRange]
    rw [List.map_const', List.sum_replicate, ih, pow_succ]
    simp

theorem intRange_primrec : Primrec intRange := by
  have h : Primrec₂ fun (B : ℕ) (i : ℕ) => (i : ℤ) - B :=
    (intSub_primrec.comp (intNatCast_primrec.comp Primrec.snd)
      (intNatCast_primrec.comp Primrec.fst)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1))) h).of_eq fun B => by simp [intRange]

theorem boxLists_primrec : Primrec₂ boxLists := by
  have hstep : Primrec₂ fun (B : ℕ) (p : ℕ × List (List ℤ)) =>
      p.2.flatMap fun l => (intRange B).map fun z => z :: l := by
    refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
    refine (Primrec.list_map (intRange_primrec.comp (Primrec.fst.comp Primrec.fst)) ?_)
    exact (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact (Primrec.nat_rec' Primrec.snd (Primrec.const [[]])
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun p => rfl

end SymPlGH.Paper.EmbeddingBound
