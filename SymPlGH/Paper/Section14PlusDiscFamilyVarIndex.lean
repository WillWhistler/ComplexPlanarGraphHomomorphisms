module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntriesP
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# Variable intervals for disc entries

The first matching position determines the start and length of its variable
interval. A missing position has count zero and base the total count.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run)


/-- The total number of variables strictly before the first matching entry. -/
def entryVarBase (cs : List (List Step × ℕ)) (p : List Step) : ℕ :=
  ((cs.map Prod.snd).take ((cs.map Prod.fst).idxOf p)).sum

/-- The number of variables of the first matching entry, or zero. -/
def entryVarCount (cs : List (List Step × ℕ)) (p : List Step) : ℕ :=
  (cs.map Prod.snd).getD ((cs.map Prod.fst).idxOf p) 0

/-- The variable numbers of the first matching entry. -/
def entryVarIds (cs : List (List Step × ℕ)) (p : List Step) : List ℕ :=
  List.range' (entryVarBase cs p) (entryVarCount cs p)

private theorem entry_pos_idxOf (l r : List (List Step × ℕ)) (p : List Step) (n : ℕ)
    (h : p ∉ l.map Prod.fst) :
    ((l ++ (p,n) :: r).map Prod.fst).idxOf p = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, List.map_cons, List.idxOf_cons_ne _ (Ne.symm h.1), ih h.2]
    rfl

theorem entryVarBase_append (l r : List (List Step × ℕ)) (p : List Step) (n : ℕ)
    (h : p ∉ l.map Prod.fst) :
    entryVarBase (l ++ (p,n) :: r) p = (l.map Prod.snd).sum := by
  rw [entryVarBase, entry_pos_idxOf l r p n h, List.map_append, ← List.length_map (f := Prod.snd),
    List.take_left]

theorem entryVarCount_append (l r : List (List Step × ℕ)) (p : List Step) (n : ℕ)
    (h : p ∉ l.map Prod.fst) :
    entryVarCount (l ++ (p,n) :: r) p = n := by
  rw [entryVarCount, entry_pos_idxOf l r p n h, List.map_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
  rfl

theorem entryVarIds_append (l r : List (List Step × ℕ)) (p : List Step) (n : ℕ)
    (h : p ∉ l.map Prod.fst) :
    entryVarIds (l ++ (p,n) :: r) p = List.range' (l.map Prod.snd).sum n := by
  rw [entryVarIds, entryVarBase_append l r p n h, entryVarCount_append l r p n h]

variable {I : Type} {eI : BitEncoding I}
    (csP : Program I (List (List Step × ℕ)) eI (listBitEncoding (prodBitEncoding stepsBits NB)))
    (pP : Program I (List Step) eI stepsBits)

def entryVarPosP : Program I ℕ eI NB :=
  (firstIndexFramedList stepsBits).comp (pP.fanout ((mapFramedList (projectFirst stepsBits NB)).comp csP))

def entryVarBaseP : Program I ℕ eI NB :=
  naturalListSum.comp ((takeFramedList NB).comp ((entryVarPosP csP pP).fanout
    ((mapFramedList (projectSecond stepsBits NB)).comp csP)))

def entryVarCountP : Program I ℕ eI NB :=
  getDP (entryVarPosP csP pP) ((mapFramedList (projectSecond stepsBits NB)).comp csP) 0

theorem entryVarBaseP_run (x : I) :
    (entryVarBaseP csP pP).run x = entryVarBase (csP.run x) (pP.run x) := by
  simp only [entryVarBaseP, entryVarBase, entryVarPosP, Program.comp_run, Program.fanout_run, naturalListSum_run,
    takeFramedList_run, firstIndexFramedList_run, mapFramedList_run]
  rfl

theorem entryVarCountP_run (x : I) :
    (entryVarCountP csP pP).run x = entryVarCount (csP.run x) (pP.run x) := by
  simp only [entryVarCountP, entryVarCount, entryVarPosP, Program.comp_run, Program.fanout_run, getDP_run,
    firstIndexFramedList_run, mapFramedList_run]
  rfl

variable {A : Type} {eA : BitEncoding A} (budgetP : Program I (List A) eI (listBitEncoding eA))

/-- Materialize a variable interval within an available list length. -/
def entryVarIdsP : Program I (List ℕ) eI LNB :=
  mapWithProgram ((framedPrefixRange eA).comp ((entryVarCountP csP pP).fanout budgetP))
    (addP (inProgram (entryVarBaseP csP pP)) (entProgram _))

theorem entryVarIdsP_run_min (x : I) :
    (entryVarIdsP csP pP budgetP).run x = List.range' (entryVarBase (csP.run x) (pP.run x))
      (min (entryVarCount (csP.run x) (pP.run x)) (budgetP.run x).length) := by
  simp only [entryVarIdsP, mapWithProgram_run, Program.comp_run, Program.fanout_run, framedPrefixRange_run,
    addP_run, entProgram_run, inProgram_run, entryVarBaseP_run, entryVarCountP_run,
    List.range'_eq_map_range]

theorem entryVarIdsP_run (x : I)
    (h : entryVarCount (csP.run x) (pP.run x) ≤ (budgetP.run x).length) :
    (entryVarIdsP csP pP budgetP).run x = entryVarIds (csP.run x) (pP.run x) := by
  rw [entryVarIdsP_run_min, min_eq_left h, entryVarIds]

private theorem entry_take_getD_le_sum (ns : List ℕ) (i : ℕ) :
    (ns.take i).sum + ns.getD i 0 ≤ ns.sum := by
  induction ns generalizing i with
  | nil => simp
  | cons a ns ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.take_succ_cons, List.getD_cons_succ, List.sum_cons, List.sum_cons, add_assoc]
      have := ih i
      omega

theorem entryVar_end_le (cs : List (List Step × ℕ)) (p : List Step) :
    entryVarBase cs p + entryVarCount cs p ≤ (cs.map Prod.snd).sum :=
  entry_take_getD_le_sum _ _

theorem entryVarIdsP_run_total (x : I)
    (h : ((csP.run x).map Prod.snd).sum ≤ (budgetP.run x).length) :
    (entryVarIdsP csP pP budgetP).run x = entryVarIds (csP.run x) (pP.run x) := by
  apply entryVarIdsP_run
  have := entryVar_end_le (csP.run x) (pP.run x)
  omega

theorem entryVarIdsP_run_append (x : I) (l r : List (List Step × ℕ)) (p : List Step) (n : ℕ)
    (hc : csP.run x = l ++ (p,n) :: r) (hp : pP.run x = p) (h : p ∉ l.map Prod.fst)
    (hb : n ≤ (budgetP.run x).length) :
    (entryVarIdsP csP pP budgetP).run x = List.range' (l.map Prod.snd).sum n := by
  rw [entryVarIdsP_run_min, hc, hp, entryVarBase_append _ _ _ _ h, entryVarCount_append _ _ _ _ h, min_eq_left hb]

/-- When a uniform bound on the count is available, no extra list input is needed. -/
def entryVarIdsBoundP (b : ℕ) : Program I (List ℕ) eI LNB :=
  entryVarIdsP csP pP (constant eI LNB (List.range b))

theorem entryVarIdsBoundP_run (b : ℕ) (x : I) (h : entryVarCount (csP.run x) (pP.run x) ≤ b) :
    (entryVarIdsBoundP csP pP b).run x = entryVarIds (csP.run x) (pP.run x) :=
  entryVarIdsP_run csP pP (constant eI LNB (List.range b)) x (by simpa using h)


end SymPlGH.Paper.Section14Record
