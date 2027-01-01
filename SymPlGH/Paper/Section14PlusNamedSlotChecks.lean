module

public import SymPlGH.Paper.Section14PlusDiscFamilyChecks

/-!
# Equality tests between slots moved by permutation tables (proof of Lemma 14.36)

An equality test of the fold compares two sides. A side is a position `p` of the tuple and a table `t` of the slots:
its value at a tuple `z` is the entry of `t` at the slot `z p` (`sideVal`). When every table is a permutation list
(`TabPerm`) and every position lies inside the tuple, every side is a label congruence of any operation on any domain:
a projection followed by an injective map (`sideVal_congruent`). A list of pairs of sides printed by a program is then a
list of equality tests of the fold (`slotFoldChecks`), with the labels in the slot alphabet, read by a query that looks
up the side (`sideQuery`), as soon as every equality is preserved on the domain and the named tuples of the domain are
those passing all the tests.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
  SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run)

section Sides

variable {d : ℕ}

/-- A side of an equality test: a position of the tuple and a table of the slots. -/
abbrev SlotSide (d : ℕ) := ℕ × List (Fin d)

/-- The encoding of a side. -/
abbrev slotSideBits (d : ℕ) : BitEncoding (SlotSide d) :=
  prodBitEncoding natBitEncoding (listBitEncoding (finBitEncoding d))

/-- The encoding of a pair of sides. -/
abbrev slotPairBits (d : ℕ) : BitEncoding (SlotSide d × SlotSide d) :=
  prodBitEncoding (slotSideBits d) (slotSideBits d)

/-- A table of the slots is a permutation list: it has one entry for every slot and no repetition. -/
def TabPerm (t : List (Fin d)) : Prop := t.length = d ∧ t.Nodup

variable [NeZero d]

/-- **The value of a side at a tuple**: the entry of the table at the slot of the tuple at the position. -/
def sideVal {n : ℕ} (e : SlotSide d) (z : Fin n → Fin d) : Fin d :=
  e.2.getD ((List.ofFn z).getD e.1 0).val 0

/-- At a position inside the tuple, the value of a side is the entry of the table at the slot there. -/
theorem sideVal_eq {n : ℕ} (e : SlotSide d) (z : Fin n → Fin d) (h : e.1 < n) :
    sideVal e z = e.2.getD (z ⟨e.1, h⟩).val 0 := by
  unfold sideVal
  rw [List.getD_eq_getElem (List.ofFn z) 0 (by simpa using h), List.getElem_ofFn]

/-- The lookup in a permutation list is injective. -/
theorem tabPerm_getD_injective {t : List (Fin d)} (ht : TabPerm t) :
    Function.Injective fun v : Fin d => t.getD v.val 0 := by
  intro v w e
  have hv : v.val < t.length := by rw [ht.1]; exact v.isLt
  have hw : w.val < t.length := by rw [ht.1]; exact w.isLt
  simp only [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hw] at e
  exact Fin.ext ((List.Nodup.getElem_inj_iff ht.2).mp e)

/-- **A side is a label congruence** of any operation on any domain, when its position lies inside the tuple and its
table is a permutation list. -/
theorem sideVal_congruent {n : ℕ} {op : Fin d → Fin d → Fin d → Fin d} (S : (Fin n → Fin d) → Prop)
    (e : SlotSide d) (hp : e.1 < n) (ht : TabPerm e.2) : LabelCongruence op S (sideVal e) := by
  intro a b c a' b' c' _ _ _ _ _ _ e₁ e₂ e₃
  rw [sideVal_eq e _ hp, sideVal_eq e _ hp] at e₁ e₂ e₃ ⊢
  have i₁ : a ⟨e.1, hp⟩ = a' ⟨e.1, hp⟩ := tabPerm_getD_injective ht e₁
  have i₂ : b ⟨e.1, hp⟩ = b' ⟨e.1, hp⟩ := tabPerm_getD_injective ht e₂
  have i₃ : c ⟨e.1, hp⟩ = c' ⟨e.1, hp⟩ := tabPerm_getD_injective ht e₃
  unfold tupleTernaryOperation
  rw [i₁, i₂, i₃]

end Sides

section Checks

variable {d : ℕ}

/-- The sides of a list of pairs of sides, in order: the two sides of the pair `k` at `2k` and `2k + 1`. -/
def pairSides (l : List (SlotSide d × SlotSide d)) : List (SlotSide d) :=
  l.flatMap fun e => [e.1, e.2]

theorem pairSides_getD_even (l : List (SlotSide d × SlotSide d)) {k : ℕ} (hk : k < l.length) :
    (pairSides l).getD (2 * k) (0, []) = l[k].1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons e l ih =>
      cases k with
      | zero => simp [pairSides]
      | succ k =>
          have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
          have := ih (k := k) (by simpa using hk)
          simp only [pairSides] at this ⊢
          rw [List.flatMap_cons, h2]
          simpa using this

theorem pairSides_getD_odd (l : List (SlotSide d × SlotSide d)) {k : ℕ} (hk : k < l.length) :
    (pairSides l).getD (2 * k + 1) (0, []) = l[k].2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons e l ih =>
      cases k with
      | zero => simp [pairSides]
      | succ k =>
          have h2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
          have := ih (k := k) (by simpa using hk)
          simp only [pairSides] at this ⊢
          rw [List.flatMap_cons, h2]
          simpa using this

/-- Every side at an index below twice the length is a side of a pair of the list. -/
theorem pairSides_getD_mem (l : List (SlotSide d × SlotSide d)) {i : ℕ} (hi : i < 2 * l.length) :
    ∃ e ∈ l, (pairSides l).getD i (0, []) = e.1 ∨ (pairSides l).getD i (0, []) = e.2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact ⟨l[k]'(by omega), List.getElem_mem _, Or.inl (pairSides_getD_even l (by omega))⟩
  · exact ⟨l[k]'(by omega), List.getElem_mem _, Or.inr (pairSides_getD_odd l (by omega))⟩

variable {C : Type} (bits : BitEncoding C)

/-- The two sides of a pair as a list, as a program. -/
def pairListP : Program (SlotSide d × SlotSide d) (List (SlotSide d)) (slotPairBits d)
    (listBitEncoding (slotSideBits d)) :=
  consP (projectFirst _ _) (consP (projectSecond _ _) (constant _ (listBitEncoding (slotSideBits d)) []))

@[simp] theorem pairListP_run (e : SlotSide d × SlotSide d) : (pairListP (d := d)).run e = [e.1, e.2] := by
  simp [pairListP]

/-- The sides printed from a program of pairs of sides. -/
def pairSidesP (pairsP : Program C (List (SlotSide d × SlotSide d)) bits (listBitEncoding (slotPairBits d))) :
    Program C (List (SlotSide d)) bits (listBitEncoding (slotSideBits d)) :=
  (flattenFramedList (slotSideBits d)).comp ((mapFramedList pairListP).comp pairsP)

@[simp] theorem pairSidesP_run
    (pairsP : Program C (List (SlotSide d × SlotSide d)) bits (listBitEncoding (slotPairBits d))) (x : C) :
    (pairSidesP bits pairsP).run x = pairSides (pairsP.run x) := by
  simp only [pairSidesP, Program.comp_run, mapFramedList_run, flattenFramedList_run, pairSides, List.flatMap_def]
  congr 1

variable [NeZero d]

/-- **The query of the sides**: at `((x, l), row)` the value of the side `l` printed from `x` at the row. -/
def sideQuery (pairsP : Program C (List (SlotSide d × SlotSide d)) bits (listBitEncoding (slotPairBits d))) :
    Program ((C × ℕ) × List (Fin d)) (Fin d)
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d)))
      (finBitEncoding d) :=
  let side : Program ((C × ℕ) × List (Fin d)) (SlotSide d) _ (slotSideBits d) :=
    getDP ((projectSecond _ _).comp (projectFirst _ _))
      ((pairSidesP bits pairsP).comp ((projectFirst _ _).comp (projectFirst _ _))) (0, [])
  let slot : Program ((C × ℕ) × List (Fin d)) (Fin d) _ (finBitEncoding d) :=
    getDP ((projectFirst _ _).comp side) (projectSecond _ _) 0
  getDP ((ofFiniteDomain (finBitEncoding d) natBitEncoding Fin.val).comp slot) ((projectSecond _ _).comp side) 0

theorem sideQuery_run
    (pairsP : Program C (List (SlotSide d × SlotSide d)) bits (listBitEncoding (slotPairBits d))) (x : C) (l : ℕ)
    {n : ℕ} (a : Fin n → Fin d) :
    (sideQuery bits pairsP).run ((x, l), List.ofFn a) = sideVal ((pairSides (pairsP.run x)).getD l (0, [])) a := by
  simp only [sideQuery, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, pairSidesP_run,
    ofFiniteDomain_run, sideVal]

variable {bits} {op : Fin d → Fin d → Fin d → Fin d} {arity : C → ℕ}
  {dom named : (x : C) → (Fin (arity x) → Fin d) → Prop}

/-- **The equality tests of a list of pairs of sides** (the proof of Lemma 14.36): one test for every pair printed by
`pairsP`, comparing the values of its two sides, when every position lies inside the tuple, every table is a
permutation list, every equality is preserved on the domain, and on the domain the named tuples are those at which
the two sides of every pair agree. -/
def slotFoldChecks
    (pairsP : Program C (List (SlotSide d × SlotSide d)) bits (listBitEncoding (slotPairBits d)))
    (hpos : ∀ x, ∀ e ∈ pairsP.run x, e.1.1 < arity x ∧ e.2.1 < arity x)
    (htab : ∀ x, ∀ e ∈ pairsP.run x, TabPerm e.1.2 ∧ TabPerm e.2.2)
    (hpair : ∀ x, ∀ e ∈ pairsP.run x, PreservesRelation op (fun z => dom x z ∧ sideVal e.1 z = sideVal e.2 z))
    (hnamed : ∀ x z, dom x z → (named x z ↔ ∀ e ∈ pairsP.run x, sideVal e.1 z = sideVal e.2 z)) :
    FoldChecks bits op dom named d where
  marks := (mapFramedList (constant (slotPairBits d) unitBitEncoding ())).comp pairsP
  lab := fun x l z => sideVal ((pairSides (pairsP.run x)).getD l (0, [])) z
  query := sideQuery bits pairsP
  read := fun x l _ a _ => sideQuery_run bits pairsP x l a
  cong := fun x l hl => by
    simp only [Program.comp_run, mapFramedList_run, List.length_map] at hl
    obtain ⟨e, he, h | h⟩ := pairSides_getD_mem (pairsP.run x) hl
    · rw [h]; exact sideVal_congruent _ e.1 (hpos x e he).1 (htab x e he).1
    · rw [h]; exact sideVal_congruent _ e.2 (hpos x e he).2 (htab x e he).2
  pair := fun x k hk => by
    simp only [Program.comp_run, mapFramedList_run, List.length_map] at hk
    rw [pairSides_getD_even _ hk, pairSides_getD_odd _ hk]
    exact hpair x _ (List.getElem_mem hk)
  iff_named := fun x z hz => by
    simp only [Program.comp_run, mapFramedList_run, List.length_map]
    rw [hnamed x z hz]
    constructor
    · intro h k hk
      rw [pairSides_getD_even _ hk, pairSides_getD_odd _ hk]
      exact h _ (List.getElem_mem hk)
    · intro h e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have := h k hk
      rwa [pairSides_getD_even _ hk, pairSides_getD_odd _ hk] at this

end Checks

end SymPlGH.Paper.Section14Record
