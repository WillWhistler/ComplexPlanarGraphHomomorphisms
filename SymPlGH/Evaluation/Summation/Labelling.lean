module

public import SymPlGH.Evaluation.Summation.ClassScan
public import SymPlGH.Complexity.Structured.MalTsevQuotientRepresentatives
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The labelling lemma

See Lemma 12.4: access to `q` can be by a polynomial-time test of equivalence on complete tuples
alone. Given a frame of a preserved relation and a comparison of
two complete words which, on supported tuples, is the kernel of a
classifier into `Fin r` compatible with the Mal'tsev operation, a
polynomial-time program assigns labels in `Fin r` with the same kernel.

The program scans the frame keeping a first representative of each class,
then runs `r` rounds, each adding the coordinatewise combinations of all
triples of representatives and scanning again. Every comparison is between
supported words. The label of a word is the position of the first
equivalent representative. All lists are truncated at `r`, which is
never active on valid inputs.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

/-- Words over the alphabet. -/
abbrev wordBits (d : ℕ) : BitEncoding (List (Fin d)) := listBitEncoding (finBitEncoding d)

/-- Lists of words. -/
abbrev wordsBits (d : ℕ) : BitEncoding (List (List (Fin d))) := listBitEncoding (wordBits d)

variable {C : Type} (bits : BitEncoding C) {d : ℕ}


variable (same : Program (C × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding bits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)

/-- Boolean negation. -/
def notProgram : Program Bool Bool boolBitEncoding boolBitEncoding :=
  (selectByBool boolBitEncoding).comp ((Program.identity boolBitEncoding).fanout ((constant boolBitEncoding boolBitEncoding false).fanout (constant boolBitEncoding boolBitEncoding true)))

/-- The negation program negates. -/
theorem notProgram_run (b : Bool) : notProgram.run b = !b := by
  cases b <;> rfl

/-- Compare a word with each entry of a list. -/
def compareAllProgram :
    Program (C × (List (List (Fin d)) × List (Fin d))) (List Bool)
      (prodBitEncoding bits (prodBitEncoding (wordsBits d) (wordBits d))) (listBitEncoding boolBitEncoding) :=
  let rest := projectSecond bits (prodBitEncoding (wordsBits d) (wordBits d))
  let rearranged := ((projectFirst (wordsBits d) (wordBits d)).comp rest).fanout
    ((projectFirst bits (prodBitEncoding (wordsBits d) (wordBits d))).fanout ((projectSecond (wordsBits d) (wordBits d)).comp rest))
  let attached := (attachRetainedToFramedList (wordBits d) (prodBitEncoding bits (wordBits d))).comp rearranged
  let inner := projectSecond (wordBits d) (prodBitEncoding bits (wordBits d))
  let client := same.comp (((projectFirst bits (wordBits d)).comp inner).fanout
    ((projectFirst (wordBits d) (prodBitEncoding bits (wordBits d))).fanout ((projectSecond bits (wordBits d)).comp inner)))
  (mapFramedList client).comp attached

/-- The compare-all program compares a word with each listed word. -/
theorem compareAllProgram_run (c : C) (ys : List (List (Fin d))) (x : List (Fin d)) :
    (compareAllProgram bits same).run (c, (ys, x)) = ys.map (fun y => same.run (c, (y, x))) := by
  simp [compareAllProgram]

/-- Is some entry of the list equivalent to the word? -/
def anyEquivProgram :
    Program (C × (List (List (Fin d)) × List (Fin d))) Bool
      (prodBitEncoding bits (prodBitEncoding (wordsBits d) (wordBits d))) boolBitEncoding :=
  anyBoolFramedListProgram.comp (compareAllProgram bits same)

/-- The program deciding whether a word is equivalent to some listed word. -/
theorem anyEquivProgram_run (c : C) (ys : List (List (Fin d))) (x : List (Fin d)) :
    (anyEquivProgram bits same).run (c, (ys, x)) = ys.any (fun y => same.run (c, (y, x))) := by
  apply Bool.eq_iff_iff.mpr
  change anyBoolFramedListProgram.run ((compareAllProgram bits same).run (c, (ys, x))) = true ↔ _
  rw [anyBoolFramedListProgram_eq_true_iff, compareAllProgram_run, List.any_eq_true]
  simp

/-- The scan of `ClassScan` with the comparison at a context. -/
def scanProgram :
    Program (C × List (List (Fin d))) (List (List (Fin d))) (prodBitEncoding bits (wordsBits d)) (wordsBits d) :=
  let N := prodBitEncoding natBitEncoding (wordBits d)
  let X := prodBitEncoding bits (wordsBits d)
  let enum := (enumerateFramedList (wordBits d)).comp (projectSecond bits (wordsBits d))
  let attached := (attachRetainedToFramedList N X).comp (enum.fanout (Program.identity X))
  let outer := projectSecond N X
  let entry := projectFirst N X
  let context := (projectFirst bits (wordsBits d)).comp outer
  let list := (projectSecond bits (wordsBits d)).comp outer
  let index := (projectFirst natBitEncoding (wordBits d)).comp entry
  let word := (projectSecond natBitEncoding (wordBits d)).comp entry
  let earlier := (takeFramedList (wordBits d)).comp (index.fanout list)
  let keep := notProgram.comp ((anyEquivProgram bits same).comp (context.fanout (earlier.fanout word)))
  (mapFramedList word).comp ((filterFramedList keep).comp attached)

/-- Pairing with a fixed `y`, filtering and mapping equals filtering by the paired predicate and
    mapping the paired function. -/
theorem map_filter_attach {α β γ : Type} (l : List α) (y : β) (pred : α × β → Bool)
    (g : α × β → γ) :
    ((l.map fun e => (e, y)).filter pred).map g = (l.filter fun e => pred (e, y)).map fun e => g (e, y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : pred (a, y) = true
      · simp [h, ih]
      · simp [h, ih]

/-- The scan program finds the first matching entry. -/
theorem scanProgram_run (c : C) (xs : List (List (Fin d))) :
    (scanProgram bits same).run (c, xs) = scanFirst (fun y x => same.run (c, (y, x))) xs := by
  simp only [scanProgram, Program.comp_run, Program.fanout_run, mapFramedList_run, filterFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run]
  rw [map_filter_attach]
  unfold scanFirst
  congr 1
  apply List.filter_congr
  intro p _
  change notProgram.run ((anyEquivProgram bits same).run (c, (xs.take p.1, p.2))) = _
  rw [notProgram_run, anyEquivProgram_run]

/-- All coordinatewise combinations of triples of entries. -/
def triplesProgram (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List (List (Fin d))) (List (List (Fin d))) (wordsBits d) (wordsBits d) :=
  let pairs := (cartesianFramedList (wordBits d) (wordBits d)).comp ((Program.identity (wordsBits d)).fanout (Program.identity (wordsBits d)))
  let triples := (cartesianFramedList (prodBitEncoding (wordBits d) (wordBits d)) (wordBits d)).comp (pairs.fanout (Program.identity (wordsBits d)))
  (mapFramedList (malTsevPointwiseProgram d fallback operation)).comp triples

/-- The list of triple combinations. -/
def tripleWords (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (L : List (List (Fin d))) : List (List (Fin d)) :=
  ((L.flatMap fun u => L.map fun v => (u, v)).flatMap fun uv => L.map fun w => (uv, w)).map
    (malTsevPointwiseProgram d fallback operation).run

/-- The triples program applies the operation to all triples of listed words. -/
theorem triplesProgram_run (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (L : List (List (Fin d))) :
    (triplesProgram fallback operation).run L = tripleWords fallback operation L := by
  simp only [triplesProgram, tripleWords, Program.comp_run, Program.fanout_run, mapFramedList_run,
    cartesianFramedList_run, Program.identity, id]

/-- One round: add the triple combinations, scan, truncate at `r`. -/
def roundProgram (r : ℕ) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (C × List (List (Fin d))) (C × List (List (Fin d))) (prodBitEncoding bits (wordsBits d))
      (prodBitEncoding bits (wordsBits d)) :=
  let context := projectFirst bits (wordsBits d)
  let list := projectSecond bits (wordsBits d)
  let candidates := (appendFramedList (wordBits d)).comp (list.fanout ((triplesProgram fallback operation).comp list))
  let scanned := (scanProgram bits same).comp (context.fanout candidates)
  context.fanout ((takeFramedList (wordBits d)).comp
    ((constant (prodBitEncoding bits (wordsBits d)) natBitEncoding r).fanout scanned))

/-- The mathematical round. -/
def roundWords (r : ℕ) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) (c : C)
    (L : List (List (Fin d))) : List (List (Fin d)) :=
  (scanFirst (fun y x => same.run (c, (y, x))) (L ++ tripleWords fallback operation L)).take r

/-- The round program performs one round of closure under the operation. -/
theorem roundProgram_run (r : ℕ) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (c : C) (L : List (List (Fin d))) :
    (roundProgram bits same r fallback operation).run (c, L) =
      (c, roundWords bits same r fallback operation c L) := by
  simp only [roundProgram, roundWords, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, appendFramedList_run, triplesProgram_run, scanProgram_run, takeFramedList_run,
    constant_run]

/-- `k` rounds. -/
def roundsProgram (r : ℕ) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) :
    ℕ → Program (C × List (List (Fin d))) (C × List (List (Fin d))) (prodBitEncoding bits (wordsBits d))
      (prodBitEncoding bits (wordsBits d))
  | 0 => Program.identity _
  | k + 1 => (roundProgram bits same r fallback operation).comp
      (roundsProgram r fallback operation k)

/-- The rounds program performs `r` rounds of closure. -/
theorem roundsProgram_run (r : ℕ) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (c : C) (L : List (List (Fin d))) (k : ℕ) :
    (roundsProgram bits same r fallback operation k).run (c, L) =
      (c, (roundWords bits same r fallback operation c)^[k] L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (roundProgram bits same r fallback operation).run
        ((roundsProgram bits same r fallback operation k).run (c, L)) = _
      rw [ih, roundProgram_run, Function.iterate_succ_apply']

/-- The representatives after `r` rounds, from the frame of the context. -/
def representativesProgram (r : ℕ) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (seeds : Program C (List (List (Fin d))) bits (wordsBits d)) :
    Program C (List (List (Fin d))) bits (wordsBits d) :=
  let start := (Program.identity bits).fanout ((takeFramedList (wordBits d)).comp
    ((constant bits natBitEncoding r).fanout
      ((scanProgram bits same).comp ((Program.identity bits).fanout seeds))))
  (projectSecond bits (wordsBits d)).comp ((roundsProgram bits same r fallback operation r).comp start)

/-- The initial scan of the frame. -/
def startWords (r : ℕ) (c : C) (seeds : List (List (Fin d))) : List (List (Fin d)) :=
  (scanFirst (fun y x => same.run (c, (y, x))) seeds).take r

/-- The representatives program computes the representatives. -/
theorem representativesProgram_run (r : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) (seeds : Program C (List (List (Fin d))) bits (wordsBits d))
    (c : C) :
    (representativesProgram bits same r fallback operation seeds).run c =
      (roundWords bits same r fallback operation c)^[r] (startWords bits same r c (seeds.run c)) := by
  change ((roundsProgram bits same r fallback operation r).run (c, _)).2 = _
  rw [roundsProgram_run]
  simp only [startWords, Program.comp_run, Program.fanout_run, takeFramedList_run, constant_run,
    scanProgram_run]
  rfl

/-- A natural number as an element of `Fin r`, with a default out of range. -/
def toFinProgram (r : ℕ) (positive : 0 < r) : Program ℕ (Fin r) natBitEncoding (finBitEncoding r) :=
  (selectFramedListGetD (finBitEncoding r) ⟨0, positive⟩).comp
    ((Program.identity natBitEncoding).fanout
      (constant natBitEncoding (listBitEncoding (finBitEncoding r)) (List.finRange r)))

/-- The conversion program converts a bounded natural. -/
theorem toFinProgram_run (r : ℕ) (positive : 0 < r) (i : ℕ) (lt : i < r) :
    (toFinProgram r positive).run i = ⟨i, lt⟩ := by
  change (List.finRange r)[i]?.getD ⟨0, positive⟩ = _
  simp [lt]

/-- **Labelling lemma** (for Lemma 12.4): the label of a word is the position
of its first equivalent representative. -/
def labelProgram (r : ℕ) (positive : 0 < r) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) (seeds : Program C (List (List (Fin d))) bits (wordsBits d)) :
    Program (C × List (Fin d)) (Fin r) (prodBitEncoding bits (wordBits d)) (finBitEncoding r) :=
  let context := projectFirst bits (wordBits d)
  let reps := (representativesProgram bits same r fallback operation seeds).comp context
  let flags := (compareAllProgram bits same).comp (context.fanout (reps.fanout (projectSecond bits (wordBits d))))
  let index := (firstIndexFramedList boolBitEncoding).comp ((constant (prodBitEncoding bits (wordBits d)) boolBitEncoding true).fanout flags)
  (toFinProgram r positive).comp index

/-- The labelling program computes the labels. -/
theorem labelProgram_run (r : ℕ) (positive : 0 < r) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) (seeds : Program C (List (List (Fin d))) bits (wordsBits d))
    (c : C) (x : List (Fin d)) :
    (labelProgram bits same r positive fallback operation seeds).run (c, x) =
      (toFinProgram r positive).run
        ((((representativesProgram bits same r fallback operation seeds).run c).map
          (fun y => same.run (c, (y, x)))).idxOf true) := by
  simp [labelProgram, compareAllProgram_run]

end

end SymPlGH.Evaluation.Summation
