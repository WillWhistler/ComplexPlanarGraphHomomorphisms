module

public import SymPlGH.Bridge.FieldNormalizeSampleWeightsProgram
public import SymPlGH.Core.ExactPivotNormalizedAppend
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed witness row for an accepted candidate

The input is an accepted candidate label and the repeated weights
recorded by its pivot reduction. The standard machine forms the
candidate-minus-reduction witness and normalizes it to one entry
per retained label. Its output is the exact coefficient list stored
by `normalizedRemainderRow` once the pivot reduction is supplied.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Negate one field weight while retaining its genuine sample
label byte-for-byte. -/
noncomputable def fieldNegatedWeightProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :
    Program (A × P.K) (A × P.K)
      (prodBitEncoding labelEncoding P.bitEncoding)
      (prodBitEncoding labelEncoding P.bitEncoding) := by
  let Pair := prodBitEncoding labelEncoding P.bitEncoding
  let label := projectFirst labelEncoding P.bitEncoding
  let weight := projectSecond labelEncoding P.bitEncoding
  exact label.fanout (P.negationProgram.comp weight)

/-- The negation program negates a weight. -/
@[simp] theorem fieldNegatedWeightProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A)
    (label : A) (weight : P.K) :
    (fieldNegatedWeightProgram P labelEncoding).run
        (label, weight) = (label, -weight) := by
  simp [fieldNegatedWeightProgram]

/-- Form `[(candidate, 1)]` followed by the negated repeated
weights of the candidate's pivot reduction. -/
noncomputable def fieldRemainderWeightsProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :
    Program (A × List (A × P.K)) (List (A × P.K))
      (prodBitEncoding labelEncoding
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))
      (listBitEncoding
        (prodBitEncoding labelEncoding P.bitEncoding)) := by
  let Pair := prodBitEncoding labelEncoding P.bitEncoding
  let W := listBitEncoding Pair
  let Input := prodBitEncoding labelEncoding W
  let sample := projectFirst labelEncoding W
  let raw := projectSecond labelEncoding W
  let one := constant Input P.bitEncoding 1
  let head := (singletonFramedList Pair).comp
    (sample.fanout one)
  let tail := (mapFramedList
    (fieldNegatedWeightProgram P labelEncoding)).comp raw
  exact (appendFramedList Pair).comp (head.fanout tail)

/-- The remainder weights program negates all weights. -/
@[simp] theorem fieldRemainderWeightsProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A)
    (sample : A) (weights : List (A × P.K)) :
    (fieldRemainderWeightsProgram P labelEncoding).run
        (sample, weights) =
      (sample, 1) :: weights.map
        (fun pair => (pair.1, -pair.2)) := by
  simp [fieldRemainderWeightsProgram]

/-- Print the normalized accepted-row witness from the old sample
list, new candidate label, and its physically reduced raw weights. -/
noncomputable def fieldNormalizedRemainderWitnessProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program
      (List A × (A × List (A × P.K)))
      (List (A × P.K))
      (prodBitEncoding
        (listBitEncoding labelEncoding)
        (prodBitEncoding labelEncoding
          (listBitEncoding
            (prodBitEncoding labelEncoding P.bitEncoding))))
      (listBitEncoding
        (prodBitEncoding labelEncoding P.bitEncoding)) := by
  let Pair := prodBitEncoding labelEncoding P.bitEncoding
  let W := listBitEncoding Pair
  let E := listBitEncoding labelEncoding
  let New := prodBitEncoding labelEncoding W
  let Input := prodBitEncoding E New
  let oldSamples := projectFirst E New
  let candidate := projectSecond E New
  let sample := (projectFirst labelEncoding W).comp candidate
  let appended := (appendFramedList labelEncoding).comp
    (oldSamples.fanout
      ((singletonFramedList labelEncoding).comp sample))
  let rawWitness := (fieldRemainderWeightsProgram
    P labelEncoding).comp candidate
  exact (fieldNormalizeSampleWeightsProgram P labelEncoding).comp
    (appended.fanout rawWitness)

/-- The remainder witness program computes the normalised remainder witness. -/
@[simp] theorem fieldNormalizedRemainderWitnessProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (samples : List A) (sample : A)
    (rawWeights : List (A × P.K)) :
    (fieldNormalizedRemainderWitnessProgram P labelEncoding).run
        (samples, (sample, rawWeights)) =
      normalizeSampleWeights (samples ++ [sample])
        ((sample, 1) :: rawWeights.map
          (fun pair => (pair.1, -pair.2))) := by
  simp [fieldNormalizedRemainderWitnessProgram]

end SymPlGH.Bridge
