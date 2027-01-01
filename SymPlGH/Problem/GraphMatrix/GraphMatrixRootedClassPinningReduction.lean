module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedClassPinning
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningReduction

/-!
# Costed connected-block pinning with averaged rooted tests

The supplied rooted-test combination represents a class-averaged
weight, rather than the literal support-block indicator. Its semantic
correctness is required only on connected source graphs. The query
printer and fixed-field recovery program are the standard
two-tape machines; the connectedness proof is erased by the encoding.

Existence of a class map, an averaged weight, and a finite test family
is not inferred here. Nor is a graph-homomorphism hardness theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

/-- A connected support-block component reduces to the full graph
matrix oracle using a supplied averaged weight and a supplied finite
rooted-test representation of that weight. -/
noncomputable def connectedAverageBlockStructuredFiniteQuery
    {d m t : ℕ} {κ : Type*} [DecidableEq κ]
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (block : Fin d → κ)
    (hblock : ∀ i j, M i j ≠ 0 → block i = block j)
    (k : κ)
    (weight : Fin d → P.K)
    (hweight : ConnectedRootedBlockWeight M block k weight)
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
    (coeff : Fin t → P.K)
    (htests : RootedWeightTests M weight test coeff) :
    StructuredFiniteQuery connectedPositiveBitEncoding bitEncoding
      P.bitEncoding P.bitEncoding
      (connectedBlockValue M block k) (value M) where
  queries input :=
    List.ofFn fun i : Fin t => rootJoinCode (test i) input.val
  recover _ answers :=
    ∑ i : Fin t, coeff i * answers[i.val]?.getD 0
  correct input := by
    have h := connected_rootedBlockValue_eq_rootJoin_queries
      M block k weight hweight (positiveEdges input.val)
      input.prop test coeff htests
    change (∑ i : Fin t,
      coeff i *
        ((List.ofFn fun i : Fin t =>
          rootJoinCode (test i) input.val).map
            (value M))[i.val]?.getD 0) =
      connectedBlockValue M block k input
    rw [connectedBlockValue_eq_positiveBlockValue M block hblock]
    simpa [positiveBlockValue, List.map_ofFn,
      rootJoinCode_eq_ofEdges] using h.symm
  queryProgram := (rootedPinningQueryProgram test).restrictInput
  recoveryProgram := (rootedPinningRecoveryProgram P coeff).restrictFirstInput
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The connected average block query asks `t` queries. -/
@[simp] theorem connectedAverageBlock_queryCount
    {d m t : ℕ} {κ : Type*} [DecidableEq κ]
    (P : Presentation d) (M : Fin d → Fin d → P.K)
    (block : Fin d → κ)
    (hblock : ∀ i j, M i j ≠ 0 → block i = block j)
    (k : κ)
    (weight : Fin d → P.K)
    (hweight : ConnectedRootedBlockWeight M block k weight)
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
    (coeff : Fin t → P.K)
    (htests : RootedWeightTests M weight test coeff)
    (input : ConnectedPositiveCode) :
    ((connectedAverageBlockStructuredFiniteQuery
      P M block hblock k weight hweight test coeff htests).queries
      input).length = t := by
  simp [connectedAverageBlockStructuredFiniteQuery]

end SymPlGH.Problem.GraphMatrix
