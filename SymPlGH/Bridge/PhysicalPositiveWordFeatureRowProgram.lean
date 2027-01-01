module

public import SymPlGH.Bridge.CanonicalOrderedActionSemantics
public import SymPlGH.Bridge.FixedTargetFeatureRowProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Conditional costed positive-word feature rows

The seed is the bounded-feature row of the identity matrix, printed
from unary degree. The physical generator-action step is exact. The
word is reversed before the left-to-right threaded fold, matching
the positive-word convention `action a (value of tail)`.

The standard threaded-list host needs one polynomial encoded-size
bound for every prefix state of every supplied initial row. This
module retains that resource explicitly; the matrix-word height
proof for canonical seed inputs alone does not imply the generic
host's stronger all-input premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {X A : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- A costed action fold under an explicit original-input bound on
every intermediate encoded state. -/
noncomputable def physicalPositiveWordActionFoldProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent)) :
    Program ((ℕ × List P.K) × List A) (ℕ × List P.K)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (listBitEncoding P.bitEncoding))
        (listBitEncoding aEncoding))
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) :=
  threadedListFold
    (prodBitEncoding unaryNatBitEncoding
      (listBitEncoding P.bitEncoding)) aEncoding
    (physicalPositiveWordActionStepProgram P
      aEncoding generators) constant exponent hstate

/-- The word action fold applies the generators of a positive word to a vector. -/
@[simp] theorem physicalPositiveWordActionFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent))
    (n : ℕ) (vector : List P.K) (word : List A) :
    (physicalPositiveWordActionFoldProgram P aEncoding generators
      constant exponent hstate).run ((n, vector), word) =
      word.foldl (fun state a =>
        (physicalPositiveWordActionStepProgram P
          aEncoding generators).run (state, a)) (n, vector) := rfl

/-- Physical iteration over the reversed word equals the semantic
positive-word feature vector, serialized in canonical order. -/
theorem physicalPositiveWordActionFoldProgram_semantic
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent))
    (n : ℕ)
    (seed : BoundedMonomialExponent (X × X) n → P.K)
    (word : List A) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    (physicalPositiveWordActionFoldProgram P aEncoding generators
      constant exponent hstate).run
        ((n, order.map seed), word.reverse) =
      (n, order.map (positiveWordVector seed
        (canonicalPrintedActionTable P generators n).action word)) := by
  intro order
  rw [physicalPositiveWordActionFoldProgram_run]
  induction word with
  | nil => rfl
  | cons a rest ih =>
      rw [List.reverse_cons, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih]
      exact physicalPositiveWordActionStepProgram_run_semantic
        P aEncoding generators a n
        (positiveWordVector seed
          (canonicalPrintedActionTable P generators n).action rest)

/-- Conditional standard-TM2 writer for the complete bounded-feature
row of a positive generator word. Unary degree and the literal word
are the public input. The fold's all-prefix size resource is explicit. -/
noncomputable def physicalPositiveWordFeatureRowProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent)) :
    Program (ℕ × List A) (List P.K)
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding aEncoding))
      (listBitEncoding P.bitEncoding) := by
  let U := unaryNatBitEncoding
  let R := listBitEncoding P.bitEncoding
  let W := listBitEncoding aEncoding
  let degree := projectFirst U W
  let word := projectSecond U W
  let seed := (canonicalFixedTargetFeatureRowProgram P
    (1 : Matrix X X P.K)).comp degree
  let initial := degree.fanout seed
  let reversed := (reverseFramedList aEncoding).comp word
  let folded := (physicalPositiveWordActionFoldProgram
    P aEncoding generators constant exponent hstate).comp
      (initial.fanout reversed)
  exact (projectSecond U R).comp folded

/-- The conditional physical word-row writer emits the genuine
direct bounded-monomial feature row of that matrix word. -/
theorem physicalPositiveWordFeatureRowProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent))
    (n : ℕ) (word : List A) :
    (physicalPositiveWordFeatureRowProgram P aEncoding generators
      constant exponent hstate).run (n, word) =
        (boundedFeatureCoordinateOrder (C := X × X) n).map
          (directBoundedMonomialFeatureVector (F := P.K) n
            (matrixCoordinates (positiveMatrixWord generators word))) := by
  let seed := directBoundedMonomialFeatureVector (F := P.K) n
    (matrixCoordinates (1 : Matrix X X P.K))
  have hseed :
      (canonicalFixedTargetFeatureRowProgram P
        (1 : Matrix X X P.K)).run n =
        (boundedFeatureCoordinateOrder (C := X × X) n).map seed := by
    rw [canonicalFixedTargetFeatureRowProgram_run]
    simp only [seed, directBoundedMonomialFeatureVector_eq]
  change ((physicalPositiveWordActionFoldProgram P aEncoding generators
      constant exponent hstate).run
        ((n, (canonicalFixedTargetFeatureRowProgram P
          (1 : Matrix X X P.K)).run n), word.reverse)).2 = _
  rw [hseed]
  rw [physicalPositiveWordActionFoldProgram_semantic
    P aEncoding generators constant exponent hstate n seed word]
  exact congrArg (fun v =>
    (boundedFeatureCoordinateOrder (C := X × X) n).map v)
      ((canonicalPrintedActionTable P generators n).positiveWordVector_eq word)

/-- Standard-TM2 writer for one complete feature row per retained
positive generator word. The sample list is physically present in
the input, and each sample invokes the conditional costed word-row
program. -/
noncomputable def physicalPositiveWordSampleRowsProgram
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent)) :
    Program (ℕ × List (List A)) (List (List P.K))
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding (listBitEncoding aEncoding)))
      (listBitEncoding (listBitEncoding P.bitEncoding)) :=
  retainedWordRow
    (physicalPositiveWordFeatureRowProgram P aEncoding generators
      constant exponent hstate)

/-- The printed sample-row packet contains the genuine bounded
feature vector of every displayed positive matrix word. -/
theorem physicalPositiveWordSampleRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (constant exponent : ℕ)
    (hstate : IntermediateStateSizeBound
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding P.bitEncoding)) aEncoding
      (physicalPositiveWordActionStepProgram P
        aEncoding generators).run
      (monomialMajorant constant exponent))
    (n : ℕ) (samples : List (List A)) :
    (physicalPositiveWordSampleRowsProgram P aEncoding generators
      constant exponent hstate).run (n, samples) =
        samples.map (fun word =>
          (boundedFeatureCoordinateOrder (C := X × X) n).map
            (directBoundedMonomialFeatureVector (F := P.K) n
              (matrixCoordinates
                (positiveMatrixWord generators word)))) := by
  simp [physicalPositiveWordSampleRowsProgram,
    physicalPositiveWordFeatureRowProgram_run]

end SymPlGH.Bridge
