module

public import SymPlGH.Core.ExactPivotWitnessCompact

/-!
# Normalizing sparse sample-coordinate lists

This field-level normalization stores one weight per retained sample,
in the retained sample order. It preserves the represented feature
vector when the original list is supported on distinct samples, and
its output length is exactly the sample count. Applying it after
every pivot insertion prevents row witnesses themselves from growing
through repeated substitution; a costed complete builder is separate.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq A]

/-- One weighted-list entry for each retained sample, including
zero weights. This is computable from the explicit sample and input
weight lists over computable field addition and label equality. -/
def normalizeSampleWeights (samples : List A)
    (weights : List (A × F)) : List (A × F) :=
  List.ofFn fun k : Fin samples.length =>
    (samples.get k,
      compactSampleWeights (F := F) samples weights k)

/-- Normalized sample weights have one entry per sample. -/
@[simp] theorem normalizeSampleWeights_length
    (samples : List A) (weights : List (A × F)) :
    (normalizeSampleWeights (F := F) samples weights).length =
      samples.length := by
  simp [normalizeSampleWeights]

/-- The weighted list is the sum of the weighted feature vectors. -/
theorem sampleWeightedList_eq_map_sum
    (feature : A → I → F) (weights : List (A × F)) :
    sampleWeightedList feature weights =
      (weights.map fun pair => pair.2 • feature pair.1).sum := by
  induction weights with
  | nil => rfl
  | cons pair weights ih =>
      rcases pair with ⟨sample, weight⟩
      simp [sampleWeightedList, ih]

/-- Normalising the weights keeps the weighted sum. -/
theorem sampleWeightedList_normalizeSampleWeights
    (feature : A → I → F)
    (samples : List A) (weights : List (A × F)) :
    sampleWeightedList feature
        (normalizeSampleWeights samples weights) =
      ∑ k : Fin samples.length,
        compactSampleWeights (F := F) samples weights k •
          feature (samples.get k) := by
  rw [sampleWeightedList_eq_map_sum]
  simp only [normalizeSampleWeights, List.map_ofFn,
    List.sum_ofFn]
  rfl

/-- Normalization preserves exact feature semantics under distinct
sample labels and supported input coefficients. -/
theorem normalizeSampleWeights_correct
    (feature : A → I → F)
    (samples : List A) (hnodup : samples.Nodup)
    (weights : List (A × F))
    (hsupport : ∀ pair ∈ weights, pair.1 ∈ samples) :
    sampleWeightedList feature
        (normalizeSampleWeights samples weights) =
      sampleWeightedList feature weights := by
  rw [sampleWeightedList_normalizeSampleWeights]
  exact compactSampleWeights_correct feature samples
    hnodup weights hsupport

/-- Normalized sample weights are supported on the samples. -/
theorem normalizeSampleWeights_supported
    (samples : List A) (weights : List (A × F)) :
    ∀ pair ∈ normalizeSampleWeights (F := F) samples weights,
      pair.1 ∈ samples := by
  intro pair hpair
  change pair ∈ List.ofFn (fun k : Fin samples.length =>
    (samples.get k,
      compactSampleWeights (F := F) samples weights k)) at hpair
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hpair
  subst pair
  exact List.get_mem samples k

end SymPlGH
