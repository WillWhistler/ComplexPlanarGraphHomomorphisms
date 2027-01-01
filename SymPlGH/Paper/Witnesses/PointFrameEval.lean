module

public import SymPlGH.Paper.Witnesses.PointFrame
public import SymPlGH.Paper.FiniteType.Evaluators

/-!
# The point-indicator test on the two-power part, with the odd evaluator

Pinned one-face evaluation of sorted sheets, for the one-face theorem of Section 48. The odd cyclic evaluator at roots
(Theorem 15.1) is the library's theorem, so finite raw type of the point
frame alone gives polynomial-time evaluation of every fielded input of the
pointed presentation, and in particular of every pinned fielded value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.TwoSorted
open PlanarHom.Complexity (FP BitEncoding)
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev ValueBits_pointFrameEval (F : PlanarCounting.Statement.ExactFieldPresentation) :=
  SymPlGH.Bridge.valueBitEncoding F.toValueCodecPresentation

/-- **The point-indicator test on the two-power part** (Section 48). Let `P` be a two-sorted datum
with `q ≥ 1` colours on each
shore whose block is a complex Hadamard matrix with entries `2^s`-th roots of
unity, whose fields are zero or `h`-th roots of unity at every colour, and
whose field has a conjugation and the square roots `√n`, `n ≤ q²`. If the
point frame has finite raw type at `2^s`, every fielded input of the pointed
presentation is evaluated in polynomial time: any fields at any vertices, a
pin being the point indicator of its colour. -/
theorem pointedFieldedValue_fp {q : ℕ} (P : Presentation q q) (s : ℕ) (positive : 0 < q)
    (periodic : ∀ i j, P.block i j ^ (2 ^ s) = 1)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => P.field.complexEmbedding (P.block i j)).IsHadamard)
    (h : ℕ) (hpos : 0 < h)
    (leftRoots : ∀ mark : Fin P.leftFields.length, ∀ x,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ h = 1)
    (rightRoots : ∀ mark : Fin P.rightFields.length, ∀ y,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ h = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (roots : ∀ n ≤ q ^ 2, ∃ root : P.field.K,
      P.field.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n)
    (finite : PointFrameFRT P h hpos leftRoots rightRoots s) :
    FP (BitEncoding.ofLocal (fieldedInputBits (pointedPresentation P)))
      (BitEncoding.ofLocal (ValueBits_pointFrameEval P.field)) (fieldedValue (pointedPresentation P)) :=
  pointedFieldedValue_fp_of_odd P s positive periodic hadamard h hpos leftRoots rightRoots
    conjugation roots finite SymPlGH.Paper.FiniteType.oddCyclicEvaluatorsAtRoots

/-- **Pinned evaluation through the point frame**: any problem with a costed
finite-query reduction to the fielded inputs of the pointed presentation (for
instance the pinned instances of a sorted sheet, once its odd part is split
off) is in polynomial time under the hypotheses of `pointedFieldedValue_fp`. -/
theorem fp_of_query_to_pointed {X W : Type} {inputBits : SymPlGH.BitEncoding X}
    {valueBits : SymPlGH.BitEncoding W} {value : X → W}
    {q : ℕ} (P : Presentation q q) (s : ℕ) (positive : 0 < q)
    (periodic : ∀ i j, P.block i j ^ (2 ^ s) = 1)
    (hadamard : (show Matrix (Fin q) (Fin q) ℂ from
      fun i j => P.field.complexEmbedding (P.block i j)).IsHadamard)
    (h : ℕ) (hpos : 0 < h)
    (leftRoots : ∀ mark : Fin P.leftFields.length, ∀ x,
      P.leftFields.get mark x = 0 ∨ P.leftFields.get mark x ^ h = 1)
    (rightRoots : ∀ mark : Fin P.rightFields.length, ∀ y,
      P.rightFields.get mark y = 0 ∨ P.rightFields.get mark y ^ h = 1)
    (conjugation : ∃ conj : P.field.K →+* P.field.K,
      ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (roots : ∀ n ≤ q ^ 2, ∃ root : P.field.K,
      P.field.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n)
    (finite : PointFrameFRT P h hpos leftRoots rightRoots s)
    (query : StructuredFiniteQuery inputBits (fieldedInputBits (pointedPresentation P))
      valueBits (ValueBits_pointFrameEval P.field) value (fieldedValue (pointedPresentation P))) :
    FP (BitEncoding.ofLocal inputBits) (BitEncoding.ofLocal valueBits) value :=
  query.fp_of_targetFP (pointedFieldedValue_fp P s positive periodic hadamard h hpos
    leftRoots rightRoots conjugation roots finite)

end SymPlGH.Paper.Witnesses
