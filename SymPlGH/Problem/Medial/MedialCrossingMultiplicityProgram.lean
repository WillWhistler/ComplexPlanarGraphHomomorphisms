module

public import SymPlGH.Problem.Medial.MedialCrossingSortProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Finite

/-!
# Source-paid crossing multiplicity counts

The crossing-site row is sorted within each pair. The count program
compares one candidate pair with every physical site and counts the
matching Boolean flags. It is total on arbitrary numeric rows.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured

abbrev MedialCrossingMultiplicityProgram.N := SymPlGH.natBitEncoding
open MedialCrossingMultiplicityProgram
abbrev MedialCrossingMultiplicityProgram.B := SymPlGH.boolBitEncoding
abbrev MedialCrossingMultiplicityProgram.NN := SymPlGH.prodBitEncoding N N
abbrev MedialCrossingMultiplicityProgram.Row := SymPlGH.listBitEncoding NN
abbrev MedialCrossingMultiplicityProgram.Input := SymPlGH.prodBitEncoding Row NN
abbrev MedialCrossingMultiplicityProgram.PairInput := SymPlGH.prodBitEncoding NN NN

/-- The increasing pair at each physical crossing site. -/
noncomputable def sortedCrossingSites
    (tables : List ℕ × List ℕ) : List (ℕ × ℕ) :=
  (numericCrossingSitePairs tables).map sortNumericPair

/-- Source-paid normalized crossing-site row. -/
noncomputable def sortedCrossingSitesProgram :
    Program (List ℕ × List ℕ) (List (ℕ × ℕ))
      (SymPlGH.prodBitEncoding
        (SymPlGH.listBitEncoding N)
        (SymPlGH.listBitEncoding N)) Row :=
  (mapFramedList sortNumericPairProgram).comp
    numericCrossingSitePairsProgram

/-- Running `sortedCrossingSitesProgram` on `tables` returns `sortedCrossingSites tables`. -/
@[simp] theorem sortedCrossingSitesProgram_run
    (tables : List ℕ × List ℕ) :
    sortedCrossingSitesProgram.run tables =
      sortedCrossingSites tables := by
  simp [sortedCrossingSitesProgram, sortedCrossingSites]

/-- Coordinatewise equality of two encoded numeric pairs. -/
noncomputable def equalNumericPairsProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool PairInput B := by
  let first : Program _ _ PairInput NN := projectFirst NN NN
  let second : Program _ _ PairInput NN := projectSecond NN NN
  let firstLeft := (projectFirst N N).comp first
  let firstRight := (projectSecond N N).comp first
  let secondLeft := (projectFirst N N).comp second
  let secondRight := (projectSecond N N).comp second
  let leftEqual := equal.comp (firstLeft.fanout secondLeft)
  let rightEqual := equal.comp (firstRight.fanout secondRight)
  let both : Program (Bool × Bool) Bool
      (SymPlGH.prodBitEncoding B B) B :=
    ofFiniteDomain _ _ (fun pair => pair.1 && pair.2)
  exact (both.comp (leftEqual.fanout rightEqual)).transport
    (fun input => decide (input.1 = input.2))
    (by
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp [both, leftEqual, rightEqual,
        firstLeft, firstRight, secondLeft, secondRight,
        first, second, Prod.mk.injEq])

/-- Running `equalNumericPairsProgram` on `(first, second)` returns `decide (first = second)`. -/
@[simp] theorem equalNumericPairsProgram_run
    (first second : ℕ × ℕ) :
    equalNumericPairsProgram.run (first, second) =
      decide (first = second) := rfl

/-- Number of occurrences of a candidate normalized pair. -/
def numericCrossingMultiplicity
    (rows : List (ℕ × ℕ)) (pair : ℕ × ℕ) : ℕ :=
  (rows.filter fun row => decide (row = pair)).length

/-- Standard TM2 count of a candidate pair in a framed row. -/
noncomputable def numericCrossingMultiplicityProgram :
    Program (List (ℕ × ℕ) × (ℕ × ℕ)) ℕ Input N := by
  let rows : Program _ _ Input Row := projectFirst Row NN
  let pair : Program _ _ Input NN := projectSecond Row NN
  let flags := (retainedWordRow equalNumericPairsProgram).comp
    (pair.fanout rows)
  let selected := (filterFramedList (Program.identity B)).comp flags
  exact (lengthFramedList B).comp selected

/-- The crossing multiplicity program computes the crossing multiplicity of a pair in a list of
    rows. -/
@[simp] theorem numericCrossingMultiplicityProgram_run
    (rows : List (ℕ × ℕ)) (pair : ℕ × ℕ) :
    numericCrossingMultiplicityProgram.run (rows, pair) =
      numericCrossingMultiplicity rows pair := by
  simp [numericCrossingMultiplicityProgram,
    numericCrossingMultiplicity]
  change (List.filter id
      (rows.map fun row => decide (pair = row))).length =
    (rows.filter fun row => decide (row = pair)).length
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro row _
  simp [eq_comm]

end SymPlGH.Medial
