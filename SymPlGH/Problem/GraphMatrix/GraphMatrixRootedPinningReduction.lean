module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedJoinProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.PolynomialBound

/-!
# Fixed-field finite-query reduction for rooted support-block pinning

The source is a positive checked graph with a distinguished root `0`.
Its exact source value is the contribution from one specified support
block at the root. A supplied finite rooted test family and separator
coefficients yield a fixed list of public graph-matrix queries.

Both query printing and exact coefficient recovery are implemented by
standard two-tape polynomial-time machines through the structured
program algebra. No separator-existence or graph-homomorphism hardness
theorem is asserted here.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

universe v

/-- The block-indicated rooted graph-matrix partition function on a
positive public graph. -/
def positiveBlockValue {d : ℕ} {K : Type v} [Field K]
    {κ : Type*} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ)
    (input : PositiveCode) : K :=
  rootedBlockValue M block k (positiveEdges input)

/-- Print the fixed ordered family of official graph-matrix queries
using the independently checked rooted-join writer. -/
noncomputable def rootedPinningQueryProgram {m t : ℕ}
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1))) :
    Program PositiveCode (List Code) positiveBitEncoding
      (listBitEncoding bitEncoding) :=
  (listFixedPrograms positiveBitEncoding bitEncoding
    (List.ofFn fun i : Fin t => rootJoinCodeProgram (test i))).transport
      (fun input => List.ofFn fun i : Fin t => rootJoinCode (test i) input)
      (by
        intro input
        simp only [listFixedPrograms_run, List.map_ofFn]
        rfl)

/-- The query program lists the root joins of each test with the input. -/
@[simp] theorem rootedPinningQueryProgram_run {m t : ℕ}
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
    (input : PositiveCode) :
    (rootedPinningQueryProgram test).run input =
      List.ofFn fun i : Fin t => rootJoinCode (test i) input := rfl

/-- One supplied coefficient times one indexed oracle answer. A
short answer list contributes zero in that position, making recovery
total on every list of candidate oracle values. -/
noncomputable def rootedPinningTermProgram {d t : ℕ}
    (P : Presentation d) (coeff : Fin t → P.K)
    (i : Fin t) :
    Program (List P.K) P.K
      (listBitEncoding P.bitEncoding) P.bitEncoding := by
  let A := listBitEncoding P.bitEncoding
  let index := constant A natBitEncoding i.val
  let answer := (selectFramedListGetD P.bitEncoding 0).comp
    (index.fanout (Program.identity A))
  let scalar := constant A P.bitEncoding (coeff i)
  exact (P.multiplicationProgram.comp
    (scalar.fanout answer)).transport
      (fun answers => coeff i * answers[i.val]?.getD 0)
      (by intro answers; rfl)

/-- The term program multiplies the `i`-th answer by its coefficient. -/
@[simp] theorem rootedPinningTermProgram_run {d t : ℕ}
    (P : Presentation d) (coeff : Fin t → P.K)
    (i : Fin t) (answers : List P.K) :
    (rootedPinningTermProgram P coeff i).run answers =
      coeff i * answers[i.val]?.getD 0 := rfl

/-- Exact standard-machine coefficient recovery from a fixed number
of oracle answers, under the presentation's coordinate encoding. -/
noncomputable def rootedPinningRecoveryProgram {d t : ℕ}
    (P : Presentation d) (coeff : Fin t → P.K) :
    Program (PositiveCode × List P.K) P.K
      (prodBitEncoding positiveBitEncoding
        (listBitEncoding P.bitEncoding)) P.bitEncoding := by
  let A := listBitEncoding P.bitEncoding
  let answers := projectSecond positiveBitEncoding A
  let terms := listFixedPrograms A P.bitEncoding
    (List.ofFn fun i : Fin t => rootedPinningTermProgram P coeff i)
  exact (P.fieldListSum.comp (terms.comp answers)).transport
    (fun input => ∑ i : Fin t,
      coeff i * input.2[i.val]?.getD 0)
    (by
      intro input
      simp [terms, answers, List.sum_ofFn])

/-- The recovery program sums the answers weighted by the coefficients. -/
@[simp] theorem rootedPinningRecoveryProgram_run {d t : ℕ}
    (P : Presentation d) (coeff : Fin t → P.K)
    (input : PositiveCode) (answers : List P.K) :
    (rootedPinningRecoveryProgram P coeff).run
        (input, answers) =
      ∑ i : Fin t, coeff i * answers[i.val]?.getD 0 := rfl

/-- A positive graph code together with connectedness of its ordered
edge-list graph. The certificate has no serialized payload. -/
abbrev ConnectedPositiveCode :=
  { input : PositiveCode // EdgeConnected (positiveEdges input) }

/-- The bit encoding of `ConnectedPositiveCode`. -/
noncomputable def connectedPositiveBitEncoding :
    BitEncoding ConnectedPositiveCode :=
  BitEncoding.restrict positiveBitEncoding
    (fun input : PositiveCode => EdgeConnected (positiveEdges input))

/-- The complete contribution from assignments confined to the named
support block, on a connected positive public graph. -/
def connectedBlockValue {d : ℕ} {K : Type v} [Field K]
    {κ : Type*} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ)
    (input : ConnectedPositiveCode) : K :=
  ∑ assignment :
      Fin ((input.val.val.val.variableCount - 1) + 1) → Fin d,
    if ∀ vertex, block (assignment vertex) = k then
      edgeWeight M (positiveEdges input.val) assignment else 0

/-- On a connected graph, the root-colour block condition is exactly
the all-vertices block condition for every nonzero summand. -/
theorem connectedBlockValue_eq_positiveBlockValue
    {d : ℕ} {K : Type v} [Field K]
    {κ : Type*} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ)
    (hblock : ∀ i j, M i j ≠ 0 → block i = block j)
    (k : κ) (input : ConnectedPositiveCode) :
    connectedBlockValue M block k input =
      positiveBlockValue M block k input.val :=
  connected_supportBlockTerm_eq_rootedBlockValue
    M block hblock (positiveEdges input.val) input.prop k

end SymPlGH.Problem.GraphMatrix
