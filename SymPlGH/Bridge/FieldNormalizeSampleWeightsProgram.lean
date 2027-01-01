module

public import SymPlGH.Bridge.FieldCompactSampleWeightsProgram
public import SymPlGH.Core.ExactPivotWitnessNormalize
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed normalized sample witnesses

For every retained sample label, print that label together with the
sum of all of its weighted occurrences. This is the executable
coefficient-row format stored by the compact pivot builder.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- One retained label and the sum of its weights in the supplied
repeated witness list. -/
noncomputable def fieldNormalizedSampleEntryProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program (List (A × P.K) × A) (A × P.K)
      (prodBitEncoding
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding))
        labelEncoding)
      (prodBitEncoding labelEncoding P.bitEncoding) := by
  let W := listBitEncoding
    (prodBitEncoding labelEncoding P.bitEncoding)
  let weight := (fieldWeightForSampleProgram P labelEncoding).comp
    (swapProduct W labelEncoding)
  let label := projectSecond W labelEncoding
  exact label.fanout weight

/-- The normalised entry program pairs a sample with its weight. -/
@[simp] theorem fieldNormalizedSampleEntryProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (weights : List (A × P.K)) (sample : A) :
    (fieldNormalizedSampleEntryProgram P labelEncoding).run
        (weights, sample) =
      (sample, (weights.map fun pair =>
        if sample = pair.1 then pair.2 else 0).sum) := by
  simp [fieldNormalizedSampleEntryProgram]

/-- The full normalized witnessed coefficient row. Every label in
the sample list appears once, including labels with zero weight. -/
noncomputable def fieldNormalizeSampleWeightsProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A) :
    Program (List A × List (A × P.K))
      (List (A × P.K))
      (prodBitEncoding
        (listBitEncoding labelEncoding)
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))
      (listBitEncoding
        (prodBitEncoding labelEncoding P.bitEncoding)) :=
  (retainedWordRow
    (fieldNormalizedSampleEntryProgram P labelEncoding)).comp
      (swapProduct
        (listBitEncoding labelEncoding)
        (listBitEncoding
          (prodBitEncoding labelEncoding P.bitEncoding)))

/-- The normalisation program computes the normalised sample weights. -/
@[simp] theorem fieldNormalizeSampleWeightsProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (labelEncoding : BitEncoding A)
    (samples : List A) (weights : List (A × P.K)) :
    (fieldNormalizeSampleWeightsProgram P labelEncoding).run
        (samples, weights) =
      normalizeSampleWeights samples weights := by
  rw [fieldNormalizeSampleWeightsProgram]
  simp only [Program.comp_run, swapProduct_run,
    retainedWordRow_run]
  rw [show normalizeSampleWeights samples weights =
      samples.map fun sample =>
        (sample, (weights.map fun pair =>
          if sample = pair.1 then pair.2 else 0).sum) by
    rw [normalizeSampleWeights,
      ← List.ofFn_getElem_eq_map samples
        (fun sample =>
          (sample, (weights.map fun pair =>
            if sample = pair.1 then pair.2 else 0).sum))]
    congr 1
    funext i
    congr 1
    induction weights with
    | nil => simp [compactSampleWeights]
    | cons pair rest ih =>
        rcases pair with ⟨label, weight⟩
        simp [compactSampleWeights, ih]]
  apply List.map_congr_left
  intro sample _
  exact fieldNormalizedSampleEntryProgram_run P
    labelEncoding weights sample

end SymPlGH.Bridge
