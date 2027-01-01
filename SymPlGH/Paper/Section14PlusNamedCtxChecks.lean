module

public import SymPlGH.Paper.Section14PlusNamedSlotChecks

/-!
# Equality tests between slots moved by tables that depend on a context label (proof of Lemma 14.36)

A side of an equality test reads a context label `U c` of the tuple (a label congruence of the domain, with values in
`Fin u`, read by a query), the slot at a position `p`, and a list of tables of the slots, one for every value of the
context. Its value at a tuple `z` is the pair of the context and the entry of the table of that context at the slot
`z p`, coded in `Fin (u * d)` (`ctxSideVal`). When every table is a permutation list and there is a table for every
value of the context, every side is a label congruence of the domain (`ctxSideVal_congruent`): an injective function of
the pair of two label congruences. A list of pairs of sides printed by a program is then a list of equality tests of
the fold (`ctxFoldChecks`), read by `ctxSideQuery`, as soon as every equality is preserved on the domain and on the
domain the named tuples are those passing all the tests. With a constant context the tables are one slot bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
  SymPlGH.Evaluation.Summation
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run consP consP_run)

section Labels

variable {C : Type} (bits : BitEncoding C) {d : ℕ} (op : Fin d → Fin d → Fin d → Fin d) {arity : C → ℕ}
  (dom : (x : C) → (Fin (arity x) → Fin d) → Prop) (u : ℕ)

/-- **Context labels of a domain**: labels `lab x c` with values in `Fin u`, read by a query on the tuples of the
domain, each a label congruence of the domain. -/
structure CtxLabels where
  lab : (x : C) → ℕ → (Fin (arity x) → Fin d) → Fin u
  query : Program ((C × ℕ) × List (Fin d)) (Fin u)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding u)
  read : ∀ x c a, dom x a → query.run ((x, c), List.ofFn a) = lab x c a
  cong : ∀ x c, LabelCongruence op (dom x) (lab x c)

end Labels

section Sides

variable {d u : ℕ}

/-- A side with a context: the index of the context label, the position, the tables of the slots by context. -/
abbrev CtxSide (d : ℕ) := ℕ × ℕ × List (List (Fin d))

/-- The encoding of a side with a context. -/
abbrev ctxSideBits (d : ℕ) : BitEncoding (CtxSide d) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding (listBitEncoding (finBitEncoding d))))

/-- The encoding of a pair of sides with a context. -/
abbrev ctxPairBits (d : ℕ) : BitEncoding (CtxSide d × CtxSide d) :=
  prodBitEncoding (ctxSideBits d) (ctxSideBits d)

/-- The tables of a side are permutation lists, one for every value of the context. -/
def CtxTabs (u : ℕ) (ts : List (List (Fin d))) : Prop := u ≤ ts.length ∧ ∀ t ∈ ts, TabPerm t

variable [NeZero d]

/-- **The value of a side with a context** at a tuple, from the value `w` of its context there: the pair of the
context and the entry of the table of the context at the slot of the tuple at the position. -/
def ctxSideValAt {n : ℕ} (e : CtxSide d) (w : Fin u) (z : Fin n → Fin d) : Fin (u * d) :=
  finProdFinEquiv (w, (e.2.2.getD w.val []).getD ((List.ofFn z).getD e.2.1 0).val 0)

omit [NeZero d] in
theorem ofFn_getD_of_lt {n : ℕ} (y : Fin n → Fin d) (dflt : Fin d) {p : ℕ} (hp : p < n) :
    (List.ofFn y).getD p dflt = y ⟨p, hp⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_ofFn]

variable {C : Type} {bits : BitEncoding C} {op : Fin d → Fin d → Fin d → Fin d} {arity : C → ℕ}
  {dom : (x : C) → (Fin (arity x) → Fin d) → Prop}

/-- **The value of a side with a context** at a tuple of the input `x`. -/
def ctxSideVal (U : CtxLabels bits op dom u) (x : C) (e : CtxSide d) (z : Fin (arity x) → Fin d) : Fin (u * d) :=
  ctxSideValAt e (U.lab x e.1 z) z

/-- **A side with a context is a label congruence of the domain**, when its position lies inside the tuple and its
tables are permutation lists, one for every value of the context. -/
theorem ctxSideVal_congruent (U : CtxLabels bits op dom u) (x : C) (e : CtxSide d) (hp : e.2.1 < arity x)
    (ht : CtxTabs u e.2.2) : LabelCongruence op (dom x) (ctxSideVal U x e) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have split : ∀ {y y' : Fin (arity x) → Fin d}, ctxSideVal U x e y = ctxSideVal U x e y' →
      U.lab x e.1 y = U.lab x e.1 y' ∧ y ⟨e.2.1, hp⟩ = y' ⟨e.2.1, hp⟩ := by
    intro y y' h
    unfold ctxSideVal ctxSideValAt at h
    have h' := Prod.ext_iff.mp (finProdFinEquiv.injective h)
    simp only at h'
    obtain ⟨hw, hs⟩ := h'
    refine ⟨hw, ?_⟩
    rw [hw] at hs
    have htab : TabPerm (e.2.2.getD (U.lab x e.1 y').val []) := by
      have hl : (U.lab x e.1 y').val < e.2.2.length := lt_of_lt_of_le (U.lab x e.1 y').isLt ht.1
      rw [List.getD_eq_getElem _ _ hl]
      exact ht.2 _ (List.getElem_mem hl)
    have hi := tabPerm_getD_injective htab hs
    rwa [ofFn_getD_of_lt y 0 hp, ofFn_getD_of_lt y' 0 hp] at hi
  obtain ⟨w₁, s₁⟩ := split e₁
  obtain ⟨w₂, s₂⟩ := split e₂
  obtain ⟨w₃, s₃⟩ := split e₃
  have hw := U.cong x e.1 a b c a' b' c' ha hb hc ha' hb' hc' w₁ w₂ w₃
  unfold ctxSideVal ctxSideValAt
  rw [hw]
  rw [ofFn_getD_of_lt _ 0 hp, ofFn_getD_of_lt _ 0 hp]
  unfold tupleTernaryOperation
  rw [s₁, s₂, s₃]

end Sides

section Checks

variable {d u : ℕ}

/-- The sides of a list of pairs, in order: the two sides of the pair `k` at `2k` and `2k + 1`. -/
def ctxPairSides (l : List (CtxSide d × CtxSide d)) : List (CtxSide d) :=
  l.flatMap fun e => [e.1, e.2]

theorem ctxPairSides_getD_even (l : List (CtxSide d × CtxSide d)) {k : ℕ} (hk : k < l.length) :
    (ctxPairSides l).getD (2 * k) (0, 0, []) = l[k].1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons e l ih =>
      cases k with
      | zero => simp [ctxPairSides]
      | succ k =>
          have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
          have := ih (k := k) (by simpa using hk)
          simp only [ctxPairSides] at this ⊢
          rw [List.flatMap_cons, h2]
          simpa using this

theorem ctxPairSides_getD_odd (l : List (CtxSide d × CtxSide d)) {k : ℕ} (hk : k < l.length) :
    (ctxPairSides l).getD (2 * k + 1) (0, 0, []) = l[k].2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons e l ih =>
      cases k with
      | zero => simp [ctxPairSides]
      | succ k =>
          have h2 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
          have := ih (k := k) (by simpa using hk)
          simp only [ctxPairSides] at this ⊢
          rw [List.flatMap_cons, h2]
          simpa using this

/-- Every side at an index below twice the length is a side of a pair of the list. -/
theorem ctxPairSides_getD_mem (l : List (CtxSide d × CtxSide d)) {i : ℕ} (hi : i < 2 * l.length) :
    ∃ e ∈ l, (ctxPairSides l).getD i (0, 0, []) = e.1 ∨ (ctxPairSides l).getD i (0, 0, []) = e.2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact ⟨l[k]'(by omega), List.getElem_mem _, Or.inl (ctxPairSides_getD_even l (by omega))⟩
  · exact ⟨l[k]'(by omega), List.getElem_mem _, Or.inr (ctxPairSides_getD_odd l (by omega))⟩

variable {C : Type} (bits : BitEncoding C)

/-- The two sides of a pair as a list, as a program. -/
def ctxPairListP : Program (CtxSide d × CtxSide d) (List (CtxSide d)) (ctxPairBits d)
    (listBitEncoding (ctxSideBits d)) :=
  consP (projectFirst _ _) (consP (projectSecond _ _) (constant _ (listBitEncoding (ctxSideBits d)) []))

@[simp] theorem ctxPairListP_run (e : CtxSide d × CtxSide d) : (ctxPairListP (d := d)).run e = [e.1, e.2] := by
  simp [ctxPairListP]

/-- The sides printed from a program of pairs of sides. -/
def ctxPairSidesP (pairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d))) :
    Program C (List (CtxSide d)) bits (listBitEncoding (ctxSideBits d)) :=
  (flattenFramedList (ctxSideBits d)).comp ((mapFramedList ctxPairListP).comp pairsP)

@[simp] theorem ctxPairSidesP_run
    (pairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d))) (x : C) :
    (ctxPairSidesP bits pairsP).run x = ctxPairSides (pairsP.run x) := by
  simp only [ctxPairSidesP, Program.comp_run, mapFramedList_run, flattenFramedList_run, ctxPairSides,
    List.flatMap_def]
  congr 1

variable [NeZero d] {bits} {op : Fin d → Fin d → Fin d → Fin d} {arity : C → ℕ}
  {dom named : (x : C) → (Fin (arity x) → Fin d) → Prop}

/-- **The query of the sides with a context**: at `((x, l), row)` the value of the side `l` printed from `x` at the
row, the context read by the query of the context labels. -/
def ctxSideQuery (U : CtxLabels bits op dom u)
    (pairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d))) :
    Program ((C × ℕ) × List (Fin d)) (Fin (u * d))
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d)))
      (finBitEncoding (u * d)) :=
  let side : Program ((C × ℕ) × List (Fin d)) (CtxSide d) _ (ctxSideBits d) :=
    getDP ((projectSecond _ _).comp (projectFirst _ _))
      ((ctxPairSidesP bits pairsP).comp ((projectFirst _ _).comp (projectFirst _ _))) (0, 0, [])
  let ctx : Program ((C × ℕ) × List (Fin d)) (Fin u) _ (finBitEncoding u) :=
    U.query.comp ((((projectFirst _ _).comp (projectFirst _ _)).fanout ((projectFirst _ _).comp side)).fanout
      (projectSecond _ _))
  let slot : Program ((C × ℕ) × List (Fin d)) (Fin d) _ (finBitEncoding d) :=
    getDP ((projectFirst _ _).comp ((projectSecond _ _).comp side)) (projectSecond _ _) 0
  let tab : Program ((C × ℕ) × List (Fin d)) (List (Fin d)) _ (listBitEncoding (finBitEncoding d)) :=
    getDP ((ofFiniteDomain (finBitEncoding u) natBitEncoding Fin.val).comp ctx)
      ((projectSecond _ _).comp ((projectSecond _ _).comp side)) []
  let main : Program ((C × ℕ) × List (Fin d)) (Fin d) _ (finBitEncoding d) :=
    getDP ((ofFiniteDomain (finBitEncoding d) natBitEncoding Fin.val).comp slot) tab 0
  (ofFiniteDomain (prodBitEncoding (finBitEncoding u) (finBitEncoding d)) (finBitEncoding (u * d))
    finProdFinEquiv).comp (ctx.fanout main)

theorem ctxSideQuery_run (U : CtxLabels bits op dom u)
    (pairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d))) (x : C) (l : ℕ)
    (a : Fin (arity x) → Fin d) (ha : dom x a) :
    (ctxSideQuery U pairsP).run ((x, l), List.ofFn a) =
      ctxSideVal U x ((ctxPairSides (pairsP.run x)).getD l (0, 0, [])) a := by
  simp only [ctxSideQuery, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ctxPairSidesP_run, ofFiniteDomain_run, U.read x _ a ha, ctxSideVal, ctxSideValAt]

/-- **The equality tests of a list of pairs of sides with contexts** (the proof of Lemma 14.36): one test for every
pair printed by `pairsP`, comparing the values of its two sides, when every position lies inside the tuple, the tables
of every side are permutation lists, one for every value of the context, every equality is preserved on the domain,
and on the domain the named tuples are those at which the two sides of every pair agree. -/
def ctxFoldChecks (U : CtxLabels bits op dom u)
    (pairsP : Program C (List (CtxSide d × CtxSide d)) bits (listBitEncoding (ctxPairBits d)))
    (hpos : ∀ x, ∀ e ∈ pairsP.run x, e.1.2.1 < arity x ∧ e.2.2.1 < arity x)
    (htab : ∀ x, ∀ e ∈ pairsP.run x, CtxTabs u e.1.2.2 ∧ CtxTabs u e.2.2.2)
    (hpair : ∀ x, ∀ e ∈ pairsP.run x,
      PreservesRelation op (fun z => dom x z ∧ ctxSideVal U x e.1 z = ctxSideVal U x e.2 z))
    (hnamed : ∀ x z, dom x z → (named x z ↔ ∀ e ∈ pairsP.run x, ctxSideVal U x e.1 z = ctxSideVal U x e.2 z)) :
    FoldChecks bits op dom named (u * d) where
  marks := (mapFramedList (constant (ctxPairBits d) unitBitEncoding ())).comp pairsP
  lab := fun x l z => ctxSideVal U x ((ctxPairSides (pairsP.run x)).getD l (0, 0, [])) z
  query := ctxSideQuery U pairsP
  read := fun x l _ a ha => ctxSideQuery_run U pairsP x l a ha
  cong := fun x l hl => by
    simp only [Program.comp_run, mapFramedList_run, List.length_map] at hl
    obtain ⟨e, he, h | h⟩ := ctxPairSides_getD_mem (pairsP.run x) hl
    · rw [h]; exact ctxSideVal_congruent U x e.1 (hpos x e he).1 (htab x e he).1
    · rw [h]; exact ctxSideVal_congruent U x e.2 (hpos x e he).2 (htab x e he).2
  pair := fun x k hk => by
    simp only [Program.comp_run, mapFramedList_run, List.length_map] at hk
    rw [ctxPairSides_getD_even _ hk, ctxPairSides_getD_odd _ hk]
    exact hpair x _ (List.getElem_mem hk)
  iff_named := fun x z hz => by
    simp only [Program.comp_run, mapFramedList_run, List.length_map]
    rw [hnamed x z hz]
    constructor
    · intro h k hk
      rw [ctxPairSides_getD_even _ hk, ctxPairSides_getD_odd _ hk]
      exact h _ (List.getElem_mem hk)
    · intro h e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have := h k hk
      rwa [ctxPairSides_getD_even _ hk, ctxPairSides_getD_odd _ hk] at this

end Checks

end SymPlGH.Paper.Section14Record
