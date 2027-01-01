module

public import SymPlGH.Core.ExactPivotWitnessCompact
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Physical compaction of witnessed sample weights

A witnessed pivot reduction may emit repeated genuine sample labels.
This module compares arbitrary injectively encoded labels on a
standard two-tape machine, selects each matching field weight,
and sums those weights in the exact order of the retained sample
list. The field-list sum carries its own prefix-size proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Equality of two arbitrary injectively encoded labels, obtained
from the first-index scanner on a singleton framed list. -/
noncomputable def encodedLabelEqualProgram
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program (A × A) Bool
      (prodBitEncoding labelEncoding labelEncoding)
      boolBitEncoding := by
  let first := projectFirst labelEncoding labelEncoding
  let second := projectSecond labelEncoding labelEncoding
  let singleton := (singletonFramedList labelEncoding).comp second
  let index := (firstIndexFramedList labelEncoding).comp
    (first.fanout singleton)
  let zero := constant
    (prodBitEncoding labelEncoding labelEncoding)
    natBitEncoding 0
  exact equal.comp (index.fanout zero)

/-- The label equality program decides equality of labels. -/
@[simp] theorem encodedLabelEqualProgram_run
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (left right : A) :
    (encodedLabelEqualProgram labelEncoding).run
        (left, right) = decide (left = right) := by
  by_cases h : left = right
  · subst right
    simp [encodedLabelEqualProgram]
  · simp [encodedLabelEqualProgram, h]

/-- One weight contributes its field value precisely when its
genuine sample label matches the retained label. -/
noncomputable def fieldWeightMatchProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program (A × (A × P.K)) P.K
      (prodBitEncoding labelEncoding
        (prodBitEncoding labelEncoding P.bitEncoding))
      P.bitEncoding := by
  let Pair := prodBitEncoding labelEncoding P.bitEncoding
  let Input := prodBitEncoding labelEncoding Pair
  let sample := projectFirst labelEncoding Pair
  let pair := projectSecond labelEncoding Pair
  let label := (projectFirst labelEncoding P.bitEncoding).comp pair
  let weight := (projectSecond labelEncoding P.bitEncoding).comp pair
  let matchFlag := (encodedLabelEqualProgram labelEncoding).comp
    (sample.fanout label)
  let zero := constant Input P.bitEncoding 0
  exact (selectByBool P.bitEncoding).comp
    (matchFlag.fanout (weight.fanout zero))

/-- The weight match program returns the weight when the label matches and zero otherwise. -/
@[simp] theorem fieldWeightMatchProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (sample label : A) (weight : P.K) :
    (fieldWeightMatchProgram P labelEncoding).run
        (sample, (label, weight)) =
      if sample = label then weight else 0 := by
  simp [fieldWeightMatchProgram]

/-- Sum every occurrence of one retained sample label. -/
noncomputable def fieldWeightForSampleProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program (A × List (A × P.K)) P.K
      (prodBitEncoding labelEncoding
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))
      P.bitEncoding :=
  P.fieldListSum.comp
    (retainedWordRow
      (fieldWeightMatchProgram P labelEncoding))

/-- The weight-for-sample program sums the matching weights. -/
@[simp] theorem fieldWeightForSampleProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (sample : A) (weights : List (A × P.K)) :
    (fieldWeightForSampleProgram P labelEncoding).run
        (sample, weights) =
      (weights.map fun pair =>
        if sample = pair.1 then pair.2 else 0).sum := by
  simp only [fieldWeightForSampleProgram, Program.comp_run,
    Presentation.fieldListSum_run, retainedWordRow_run]
  congr 1
  apply List.map_congr_left
  intro pair _
  rcases pair with ⟨label, weight⟩
  simp

/-- Print all compact coefficients in the exact retained-sample
order. The input includes the original list of sample labels and the
full repeated weighted witness, so this is a total standard TM2. -/
noncomputable def fieldCompactSampleWeightsProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program (List A × List (A × P.K)) (List P.K)
      (prodBitEncoding
        (listBitEncoding labelEncoding)
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) :=
  (retainedWordRow
    ((fieldWeightForSampleProgram P labelEncoding).comp
      (swapProduct
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding))
        labelEncoding))).comp
      (swapProduct
        (listBitEncoding labelEncoding)
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))

/-- The sample weights program computes the weight of each sample. -/
@[simp] theorem fieldCompactSampleWeightsProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (samples : List A) (weights : List (A × P.K)) :
    (fieldCompactSampleWeightsProgram P labelEncoding).run
        (samples, weights) =
      samples.map fun sample =>
        (weights.map fun pair =>
          if sample = pair.1 then pair.2 else 0).sum := by
  simp [fieldCompactSampleWeightsProgram,
    fieldWeightForSampleProgram_run]

end SymPlGH.Bridge
