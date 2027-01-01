module

public import SymPlGH.Problem.CaiChen.CaiChenPrefixExtensionProgram
public import SymPlGH.Complexity.Structured.FramedListOptionalLookup

/-!
# Checking a numeric class label against a fixed domain

The uniform class-label oracle returns a natural number. For a fixed
domain `Fin d`, a supported tuple's answer is in range, but malformed
inputs may produce any natural. This source-paid finite table converts
an in-range answer to `some (Fin d)` and rejects out-of-range answers.
The table is fixed with the language, not synthesized by an instance.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

/-- Look up a numeric label in the fixed `0, ..., d-1` palette.
The program is total for every binary natural input. -/
noncomputable def boundedLabelProgram (d : ℕ) :
    Program ℕ (Option (Fin d))
      natBitEncoding
      (optionBitEncoding (finBitEncoding d)) := by
  let F := finBitEncoding d
  let Keys := listBitEncoding natBitEncoding
  let Values := listBitEncoding F
  let key : Program ℕ ℕ natBitEncoding
      natBitEncoding := Program.identity natBitEncoding
  let keys : Program ℕ (List ℕ)
      natBitEncoding Keys :=
    constant natBitEncoding Keys (List.range d)
  let values : Program ℕ (List (Fin d))
      natBitEncoding Values :=
    constant natBitEncoding Values (List.finRange d)
  exact
    (firstOptionalValueForExistingKey
      natBitEncoding F).comp
        (key.fanout (keys.fanout values))

/-- The bounded label program reads a value as an element of `Fin d`. -/
@[simp] theorem boundedLabelProgram_run
    (d value : ℕ) :
    (boundedLabelProgram d).run value =
      if (List.range d).idxOf value < d then
        (List.finRange d)[
          (List.range d).idxOf value]?
      else none := by
  simp [boundedLabelProgram,
    firstOptionalValueForExistingKey_run]

/-- On a semantic class label the checked numeric lookup returns
the original finite label, with no defaulting or modular wraparound. -/
theorem boundedLabelProgram_of_fin
    {d : ℕ} (classId : Fin d) :
    (boundedLabelProgram d).run classId.val =
      some classId := by
  rw [boundedLabelProgram_run]
  have hidx : (List.range d).idxOf
      classId.val = classId.val := by
    have hrange : classId.val <
        (List.range d).length := by
      simpa only [List.length_range] using
        classId.isLt
    simpa only [List.getElem_range]
      using (List.nodup_range (n := d)).idxOf_getElem
        classId.val hrange
  rw [hidx]
  simp [classId.isLt, List.getElem_finRange]

end SymPlGH.Problem.CaiChen
