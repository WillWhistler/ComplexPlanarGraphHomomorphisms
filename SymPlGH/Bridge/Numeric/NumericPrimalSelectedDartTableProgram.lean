module

public import SymPlGH.Bridge.OfficialPrimalTreeScanCompletion
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Option

/-!
# Vertex-indexed selected-dart lookup

The bounded primal scan emits discovery-ordered `(child ID, dart)`
records. This source-paid lookup prints one selected dart for every
entry of a supplied vertex-ID row. The root and malformed missing
keys receive the total default dart zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericPrimalSelectedDartTableProgram := natBitEncoding
abbrev LN_numericPrimalSelectedDartTableProgram := listBitEncoding N_numericPrimalSelectedDartTableProgram
abbrev NumericPrimalSelectedDartTableProgram.Pair := prodBitEncoding N_numericPrimalSelectedDartTableProgram N_numericPrimalSelectedDartTableProgram
open NumericPrimalSelectedDartTableProgram
abbrev NumericPrimalSelectedDartTableProgram.Pairs := listBitEncoding Pair
abbrev NumericPrimalSelectedDartTableProgram.Input := prodBitEncoding Pairs N_numericPrimalSelectedDartTableProgram

/-- First selected dart for a child ID, defaulting to zero when the
physical discovery record row has no such child. -/
def numericPrimalSelectedDartAt
    (records : List (ℕ × ℕ)) (child : ℕ) : ℕ :=
  (records.map Prod.snd)[(records.map Prod.fst).idxOf child]?.getD 0

/-- Standard-TM2 first-key lookup on the physical record row. -/
noncomputable def numericPrimalSelectedDartAtProgram :
    Program (List (ℕ × ℕ) × ℕ) ℕ Input N_numericPrimalSelectedDartTableProgram := by
  let records : Program _ _ Input Pairs :=
    projectFirst Pairs N_numericPrimalSelectedDartTableProgram
  let child : Program _ _ Input N_numericPrimalSelectedDartTableProgram :=
    projectSecond Pairs N_numericPrimalSelectedDartTableProgram
  let keys := (mapFramedList
    (projectFirst N_numericPrimalSelectedDartTableProgram N_numericPrimalSelectedDartTableProgram)).comp records
  let darts := (mapFramedList
    (projectSecond N_numericPrimalSelectedDartTableProgram N_numericPrimalSelectedDartTableProgram)).comp records
  let lookup := (firstOptionalValueForKey N_numericPrimalSelectedDartTableProgram N_numericPrimalSelectedDartTableProgram).comp
    (child.fanout (keys.fanout darts))
  exact ((optionGetD N_numericPrimalSelectedDartTableProgram 0).comp lookup).transport
    (fun input =>
      numericPrimalSelectedDartAt input.1 input.2)
    (by
      intro input
      rcases input with ⟨recordValues, childID⟩
      have hfirst : (projectFirst N_numericPrimalSelectedDartTableProgram N_numericPrimalSelectedDartTableProgram).run =
          (Prod.fst : ℕ × ℕ → ℕ) := rfl
      have hsecond : (projectSecond N_numericPrimalSelectedDartTableProgram N_numericPrimalSelectedDartTableProgram).run =
          (Prod.snd : ℕ × ℕ → ℕ) := rfl
      simp [numericPrimalSelectedDartAt, lookup,
        keys, darts, records, child,
        hfirst, hsecond])

/-- `numericPrimalSelectedDartAtProgram` computes `numericPrimalSelectedDartAt`. -/
@[simp] theorem numericPrimalSelectedDartAtProgram_run
    (records : List (ℕ × ℕ)) (child : ℕ) :
    numericPrimalSelectedDartAtProgram.run
      (records, child) =
        numericPrimalSelectedDartAt records child := rfl

/-- Print one selected dart per physical vertex-ID entry. -/
noncomputable def numericPrimalSelectedDartTableProgram :
    Program (List (ℕ × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding Pairs LN_numericPrimalSelectedDartTableProgram) LN_numericPrimalSelectedDartTableProgram :=
  retainedWordRow numericPrimalSelectedDartAtProgram

/-- The selected dart table program lists the selected dart of each vertex identifier, read from
    `records`. -/
@[simp] theorem numericPrimalSelectedDartTableProgram_run
    (records : List (ℕ × ℕ)) (vertexIDs : List ℕ) :
    numericPrimalSelectedDartTableProgram.run
      (records, vertexIDs) =
        vertexIDs.map
          (numericPrimalSelectedDartAt records) := by
  simp [numericPrimalSelectedDartTableProgram]

end SymPlGH.Bridge
