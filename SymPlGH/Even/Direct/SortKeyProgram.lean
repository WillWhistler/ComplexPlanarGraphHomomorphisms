module

public import SymPlGH.Even.Direct.JoinFoldProgram

/-!
# Sorting by a key as a program

Lemma 14.34 (the normalized pieces and the sorted lines of a band system).
The stable insertion sort by a numerical key (`sortKey`) inserts every entry before the first entry with a larger or
equal key (`insertKey_eq`), from the last entry to the first (`sortKey_eq_foldl`). It is a threaded fold whose key
may read a context (`sortKeyProgram`); its states are permutations of the input entries, so their sizes stay below
the size of the input (`foldl_insert_perm`, `insert_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.JoinProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB listBitEncoding_size_eq_sum listBitEncoding_size_perm)
open SymPlGH.Evaluation.Odd.Record.EvenProg (leP leP_run appP appP_run consP consP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run takeP takeP_run dropP dropP_run
  revProgram revProgram_run)

/-! ## The insertion -/

/-- **The insertion of an entry before the first entry with a larger or equal key.** -/
def insertKey {α : Type} (key : α → ℕ) (a : α) (l : List α) : List α :=
  l.take ((l.map fun b => decide (key a ≤ key b)).idxOf true) ++
    a :: l.drop ((l.map fun b => decide (key a ≤ key b)).idxOf true)

/-- Inserting by key is the ordered insertion by key. -/
theorem insertKey_eq {α : Type} (key : α → ℕ) (a : α) :
    ∀ l : List α, insertKey key a l = l.orderedInsert (fun a b => key a ≤ key b) a
  | [] => by simp [insertKey]
  | b :: l => by
      have ih := insertKey_eq key a l
      unfold insertKey at ih ⊢
      by_cases h : key a ≤ key b
      · simp [h]
      · simp [h, ih]

/-- **The sort by a key as a fold of insertions** from the last entry to the first. -/
theorem sortKey_eq_foldl {α : Type} (key : α → ℕ) (l : List α) :
    sortKey key l = l.reverse.foldl (fun acc a => insertKey key a acc) [] := by
  rw [List.foldl_reverse]
  unfold sortKey
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.insertionSort_cons, List.foldr_cons, insertKey_eq, ih]

/-! ## The program -/

section SortProg

variable {A C : Type} {eA : BitEncoding A} {eC : BitEncoding C} (keyP : Program (A × C) ℕ (prodBitEncoding eA eC) NB)

/-- **One insertion**, input `(list, (entry, context))`. -/
def insertStep0 : Program (List A × (A × C)) (List A)
    (prodBitEncoding (listBitEncoding eA) (prodBitEncoding eA eC)) (listBitEncoding eA) :=
  let I := prodBitEncoding (listBitEncoding eA) (prodBitEncoding eA eC)
  let acc : Program _ (List A) I (listBitEncoding eA) := projectFirst _ _
  let a : Program _ A I eA := (projectFirst _ _).comp (projectSecond _ _)
  let c : Program _ C I eC := (projectSecond _ _).comp (projectSecond _ _)
  let flags : Program _ (List Bool) I (listBitEncoding BB) :=
    mapWithProgram acc (leP (inProgram (keyP.comp (a.fanout c))) (keyP.comp ((entProgram eA).fanout (inProgram c))))
  let i : Program _ ℕ I NB := (firstIndexFramedList BB).comp ((constant I BB true).fanout flags)
  appP (takeP i acc) (consP a (dropP i acc))

/-- Running the program `insertStep0 keyP` on `x` returns `insertKey (fun b => keyP.run (b, x.2.2))
x.2.1 x.1`. -/
theorem insertStep0_run (x : List A × (A × C)) :
    (insertStep0 keyP).run x = insertKey (fun b => keyP.run (b, x.2.2)) x.2.1 x.1 := by
  obtain ⟨acc, a, c⟩ := x
  simp [insertStep0, insertKey, firstIndexFramedList_run]
  rfl

/-- **One insertion**, its run the insertion. -/
def insertClient : Program (List A × (A × C)) (List A)
    (prodBitEncoding (listBitEncoding eA) (prodBitEncoding eA eC)) (listBitEncoding eA) :=
  (insertStep0 keyP).transport (fun x => insertKey (fun b => keyP.run (b, x.2.2)) x.2.1 x.1) (insertStep0_run keyP)

/-- Folding the insertion gives a permutation of the inserted entries and the accumulator. -/
theorem foldl_insert_perm : ∀ (es : List (A × C)) (acc : List A),
    (es.foldl (fun s e => insertKey (fun b => keyP.run (b, e.2)) e.1 s) acc).Perm (es.map Prod.fst ++ acc)
  | [], acc => List.Perm.refl _
  | e :: es, acc => by
      rw [List.foldl_cons]
      have h1 := foldl_insert_perm es (insertKey (fun b => keyP.run (b, e.2)) e.1 acc)
      have h2 : (insertKey (fun b => keyP.run (b, e.2)) e.1 acc).Perm (e.1 :: acc) := by
        rw [insertKey_eq]
        exact List.perm_orderedInsert _ _ _
      refine h1.trans ?_
      simp only [List.map_cons, List.cons_append]
      exact (h2.append_left _).trans List.perm_middle

/-- The first components of a list of pairs have at most its bit size. -/
theorem size_map_fst_le (l : List (A × C)) :
    (listBitEncoding eA).size (l.map Prod.fst) ≤ (listBitEncoding (prodBitEncoding eA eC)).size l := by
  rw [listBitEncoding_size_eq_sum, listBitEncoding_size_eq_sum]
  have : ((l.map Prod.fst).map fun x => eA.size x + 1).sum ≤
      (l.map fun x => (prodBitEncoding eA eC).size x + 1).sum := by
    rw [List.map_map]
    apply List.sum_le_sum
    intro x _
    simp only [Function.comp, prodBitEncoding_size]
    omega
  omega

/-- A prefix of a list has at most its bit size. -/
theorem listBitEncoding_size_prefix {α : Type} (enc : BitEncoding α) {l a b : List α} (h : l = a ++ b) :
    (listBitEncoding enc).size a ≤ (listBitEncoding enc).size l := by
  have h1 := listBitEncoding_size_append enc a b
  have h2 : 2 ≤ (listBitEncoding enc).size b := by
    rw [listBitEncoding_size_eq_sum]
    omega
  rw [h]
  omega

/-- **The states of the insertion fold stay below the size of its input.** -/
theorem insert_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (listBitEncoding eA) (prodBitEncoding eA eC)
      (fun x => insertKey (fun b => keyP.run (b, x.2.2)) x.2.1 x.1) (monomialMajorant 1 1) := by
  intro acc entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding eA) (prodBitEncoding eA eC)).size (acc, entries) =
      2 * (listBitEncoding eA).size acc + 1 + (listBitEncoding (prodBitEncoding eA eC)).size entries :=
    prodBitEncoding_size _ _ _
  have run : TM2ThreadedListFold.stateAfter (fun x => insertKey (fun b => keyP.run (b, x.2.2)) x.2.1 x.1) acc
      consumed = consumed.foldl (fun s e => insertKey (fun b => keyP.run (b, e.2)) e.1 s) acc := rfl
  rw [run, listBitEncoding_size_perm eA (foldl_insert_perm keyP consumed acc), monomialMajorant_eval, pow_one,
    one_mul]
  have h1 := listBitEncoding_size_append eA (consumed.map Prod.fst) acc
  have h2 := size_map_fst_le (eA := eA) (eC := eC) consumed
  have h3 := listBitEncoding_size_prefix (prodBitEncoding eA eC) hsplit
  omega

/-- **The sort by a key reading a context as a program**, input `(list, context)` (`sortKey`). -/
def sortKeyProgram : Program (List A × C) (List A) (prodBitEncoding (listBitEncoding eA) eC) (listBitEncoding eA) :=
  let I := prodBitEncoding (listBitEncoding eA) eC
  let l : Program _ (List A) I (listBitEncoding eA) := projectFirst _ _
  let c : Program _ C I eC := projectSecond _ _
  (threadedListFold (listBitEncoding eA) (prodBitEncoding eA eC) (insertClient keyP) 1 1
    (insert_prefixBound keyP)).comp
    ((constant I (listBitEncoding eA) []).fanout ((attachRetainedToFramedList eA eC).comp ((revProgram l).fanout c)))

/-- Running the program `sortKeyProgram keyP` on `(l, c)` returns `sortKey (fun a => keyP.run (a,
c)) l`. -/
theorem sortKeyProgram_run (l : List A) (c : C) :
    (sortKeyProgram keyP).run (l, c) = sortKey (fun a => keyP.run (a, c)) l := by
  simp only [sortKeyProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, projectSecond_run,
    revProgram_run, attachRetainedToFramedList_run]
  rw [sortKey_eq_foldl]
  show (l.reverse.map fun e => (e, c)).foldl (fun s e => insertKey (fun b => keyP.run (b, e.2)) e.1 s) [] = _
  rw [List.foldl_map]

end SortProg

end SymPlGH.Record.Direct.JoinProg
