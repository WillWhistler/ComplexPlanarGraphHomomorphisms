module

public import SymPlGH.Core.ExactPivotSampleInsert
public import Mathlib.Data.List.ProdSigma
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Completion witnesses of a binary record node

The two child witness types and the admissible local choice type form a product.
This models disjoint child variables, so every combination of those witnesses
is a completion of the node. The retained witnesses name individual assignments.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH

variable {K Local Left Right I J H : Type} [Field K]

/-- Combine the admitted local choice with one retained witness from each child. -/
def mergeCompletions (choices : List Local) (left : List Left) (right : List Right) :
    List (Local × Left × Right) :=
  choices ×ˢ (left ×ˢ right)

/-- A triple lies in the merged completions exactly when each component lies in its list. -/
@[simp] theorem mem_mergeCompletions (choices : List Local) (left : List Left)
    (right : List Right) (w : Local × Left × Right) :
    w ∈ mergeCompletions choices left right ↔
      w.1 ∈ choices ∧ w.2.1 ∈ left ∧ w.2.2 ∈ right := by
  rcases w with ⟨u, a, b⟩
  simp [mergeCompletions]

/-- The message of the original, individual completion at a binary node. -/
def mergeCompletionMessage
    (node : Local → (I → K) →ₗ[K] (J → K) →ₗ[K] (H → K))
    (leftMessage : Left → I → K) (rightMessage : Right → J → K)
    (w : Local × Left × Right) : H → K :=
  node w.1 (leftMessage w.2.1) (rightMessage w.2.2)

/-- For each admissible local choice, bilinearity permits replacing both
child completion sets by lists of actual spanning witnesses. -/
theorem mergeCompletions_span
    (node : Local → (I → K) →ₗ[K] (J → K) →ₗ[K] (H → K))
    (leftMessage : Left → I → K) (rightMessage : Right → J → K)
    (choices : List Local) (left : List Left) (right : List Right)
    (allChoices : ∀ u, u ∈ choices)
    (leftSpan : sampleVectorSpan leftMessage left = Submodule.span K (Set.range leftMessage))
    (rightSpan : sampleVectorSpan rightMessage right = Submodule.span K (Set.range rightMessage)) :
    sampleVectorSpan (mergeCompletionMessage node leftMessage rightMessage)
        (mergeCompletions choices left right) =
      Submodule.span K (Set.range (mergeCompletionMessage node leftMessage rightMessage)) := by
  let message := mergeCompletionMessage node leftMessage rightMessage
  let parentSpan := sampleVectorSpan message (mergeCompletions choices left right)
  change parentSpan = Submodule.span K (Set.range message)
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨w, _, rfl⟩
    exact Set.mem_range_self w
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u, a, b⟩, rfl⟩
    have leftMem : leftMessage a ∈ sampleVectorSpan leftMessage left := by
      rw [leftSpan]
      exact Submodule.subset_span (Set.mem_range_self a)
    have rightMem : rightMessage b ∈ sampleVectorSpan rightMessage right := by
      rw [rightSpan]
      exact Submodule.subset_span (Set.mem_range_self b)
    change node u (leftMessage a) (rightMessage b) ∈ parentSpan
    apply LinearMap.BilinMap.apply_apply_mem_of_mem_span parentSpan _ _ (node u) _
      _ _ leftMem rightMem
    rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩
    exact Submodule.subset_span
      ⟨(u, a', b'), (mem_mergeCompletions choices left right _).mpr
        ⟨allChoices u, ha', hb'⟩, rfl⟩

section Pivot

variable [DecidableEq K]
variable (node : Local → (I → K) →ₗ[K] (J → K) →ₗ[K] (H → K))
variable (leftMessage : Left → I → K) (rightMessage : Right → J → K)
variable (coordinates : List H) (choices : List Local) (left : List Left) (right : List Right)

end Pivot

end SymPlGH.Record
