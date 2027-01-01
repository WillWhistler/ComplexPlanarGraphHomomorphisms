module

public import SymPlGH.Core.ExactPivotWitnessNodup

/-!
# Compacting computed sample coordinates

A witnessed reduction returns a weighted list whose labels lie in
the retained sample list. Summing weights for equal labels produces
an exact coefficient vector indexed by that retained list. Distinct
sample labels ensure that each weighted term is counted once. The
output row has length at most the feature dimension; computing it
from the current expanded witness list has no polynomial cost bound.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq A]

/-- Sum all weights attached to each retained sample label. The
output is indexed in the exact order of `samples`. -/
def compactSampleWeights (samples : List A) :
    List (A × F) → Fin samples.length → F
  | [] => 0
  | (sample, weight) :: rest =>
      fun k =>
        (if samples.get k = sample then weight else 0) +
          compactSampleWeights samples rest k

/-- A single sample weight sums to the weighted feature vector of the sample. -/
theorem singleSampleWeight_sum
    (feature : A → I → F)
    (samples : List A)
    (hnodup : samples.Nodup)
    (sample : A) (hsample : sample ∈ samples)
    (weight : F) :
    ∑ k : Fin samples.length,
        (if samples.get k = sample then weight else 0) •
          feature (samples.get k) =
      weight • feature sample := by
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hsample
  have hiff (k : Fin samples.length) :
      samples.get k = sample ↔ k = index := by
    constructor
    · intro hk
      exact hnodup.injective_get (hk.trans hindex.symm)
    · intro hk
      subst k
      exact hindex
  simp only [hiff]
  simp
  simpa only [List.get_eq_getElem] using
    congrArg (fun a => weight • feature a) hindex

/-- Compaction preserves the represented feature vector whenever
all weighted labels are among the distinct retained samples. -/
theorem compactSampleWeights_correct
    (feature : A → I → F)
    (samples : List A)
    (hnodup : samples.Nodup)
    (weights : List (A × F))
    (hsupport : ∀ pair ∈ weights, pair.1 ∈ samples) :
    ∑ k : Fin samples.length,
        compactSampleWeights (F := F) samples weights k •
          feature (samples.get k) =
      sampleWeightedList feature weights := by
  induction weights with
  | nil => simp [compactSampleWeights, sampleWeightedList]
  | cons pair weights ih =>
      rcases pair with ⟨sample, weight⟩
      have hhead : sample ∈ samples :=
        hsupport (sample, weight) (List.mem_cons_self)
      have htail : ∀ pair ∈ weights, pair.1 ∈ samples := by
        intro pair hpair
        exact hsupport pair (List.mem_cons_of_mem _ hpair)
      simp only [compactSampleWeights, add_smul,
        Finset.sum_add_distrib, sampleWeightedList]
      rw [singleSampleWeight_sum feature samples hnodup
        sample hhead weight, ih htail]

end SymPlGH
