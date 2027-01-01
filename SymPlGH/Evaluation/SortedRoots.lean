module

public import SymPlGH.Structure.Primary.Necessity
public import SymPlGH.Structure.Primary.RootedEntrance

/-!
# Sorted evaluation with a conjugation and square roots in the frame's field

See Sections 11 and 14. The primary split
produces its cyclic datum over a field with a conjugation compatible with the
complex embedding and the square roots `√n`, `n ≤ q`, at an entry period `2^s`
that the framed orders divide (`exists_paidCyclicEntrance_of_momentLaws_atRoots`;
Section 41). The two cyclic evaluators are stated with the conjugation and
the roots as a hypothesis on the frame, the odd one also with the framed orders:

* `EvenCyclicEvaluatorsAtRoots`, `OddCyclicEvaluatorsAtRoots`, implied by
  `EvenCyclicEvaluators` and `OddCyclicEvaluators`;
* `CyclicOutcomeAtRoots`: the outcome of the primary split carrying the
  conjugation, the roots and the framed orders;
* `sortedEvaluation_of_fields_atRoots`: `Frontier.sortedEvaluation` from the two
  evaluators at roots and the moment laws of Section 10.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Sorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord HasUnmarkedOddLeaf)
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.Assembly

abbrev V_sortedRoots (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

/-- The even cyclic evaluator (Theorem 14.1) at a frame whose field
has a conjugation and the square roots of `n ≤ q` (Theorem 14.1). -/
def EvenCyclicEvaluatorsAtRoots : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {frame : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation frame period),
    FramedCyclicPresentation.IsEvenDatum frame period → C.HasFiniteRawType →
      frame.ConjugationRoots → C.ValueInFP

/-- The odd cyclic evaluator (Theorem 15.1) at a frame whose field
has a conjugation and the square roots of `n ≤ q`, and whose framed orders
divide the entry period `2^s` (Theorem 15.1: `m = 2^s` is the entry and
field exponent from Section 11). -/
def OddCyclicEvaluatorsAtRoots : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {frame : FramedProductData P R}
    {s : ℕ} (cyclic : FramedCyclicPresentation frame (2 ^ s)),
      let palette := FramedCyclicPresentation.localPalette frame (2 ^ s)
      cyclic.HasFiniteRawType → HasLocalTagOneWord palette → HasUnmarkedOddLeaf palette →
        frame.ConjugationRoots → (frame.leftFramedOrder ∣ 2 ^ s ∧ frame.rightFramedOrder ∣ 2 ^ s) →
          cyclic.ValueInFP

/-- The outcome of the primary split (Section 11) with
the conjugation and the roots in the field of the frame, and the framed
orders dividing the entry period. -/
def CyclicOutcomeAtRoots {N : ℕ} (Q : SymPlGH.GHStatement.Presentation N) : Prop :=
  SymPlGH.GHStatement.HasPolynomialTimeAlgorithm Q ∨
  ∃ (q : ℕ) (P : Presentation q q) (R : ResiduePalette P) (frame : FramedProductData P R)
    (s : ℕ) (cyclic : FramedCyclicPresentation frame (2 ^ s)),
    frame.ConjugationRoots ∧ (frame.leftFramedOrder ∣ 2 ^ s ∧ frame.rightFramedOrder ∣ 2 ^ s) ∧
    cyclic.HasFiniteRawType ∧
    Nonempty (StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      cyclic.inputBits (V_sortedRoots Q.field) (V_sortedRoots cyclic.field)
      (SymPlGH.GHStatement.value Q) cyclic.value) ∧
    ((HasLocalTagOneWord (FramedCyclicPresentation.localPalette frame (2 ^ s)) ∧
        HasUnmarkedOddLeaf (FramedCyclicPresentation.localPalette frame (2 ^ s))) ∨
      FramedCyclicPresentation.IsEvenDatum frame (2 ^ s))

/-- Even and odd cyclic evaluators at roots give a polynomial-time algorithm for the outcome. -/
theorem hasPolynomialTimeAlgorithm_of_outcomeAtRoots (even : EvenCyclicEvaluatorsAtRoots)
    (odd : OddCyclicEvaluatorsAtRoots) {N : ℕ} {Q : SymPlGH.GHStatement.Presentation N}
    (outcome : CyclicOutcomeAtRoots Q) : SymPlGH.GHStatement.HasPolynomialTimeAlgorithm Q := by
  rcases outcome with direct | ⟨q, P, R, frame, s, cyclic, roots, orders, raw, ⟨query⟩, branch⟩
  · exact direct
  · have solve : cyclic.ValueInFP := by
      rcases branch with ⟨word, outlet⟩ | evenDatum
      · exact odd cyclic raw word outlet roots orders
      · exact even cyclic evenDatum raw roots
    let read := query.recodeValues (SymPlGH.GHStatement.ghPublicAnswerReader Q.field)
      (SymPlGH.Complexity.Structured.Program.identity (V_sortedRoots cyclic.field))
      (SymPlGH.GHStatement.ghPublicAnswerReader_run Q.field) (fun _ => rfl)
    exact SymPlGH.GHStatement.hasPolynomialTimeAlgorithm_of_fp_publicValue Q
      (read.fp_of_targetFP solve)

/-- `cyclicOutcome_of_momentLaws` with the conjugation and the roots. -/
theorem cyclicOutcomeAtRoots_of_momentLaws {E : ExactFieldPresentation} {l r q m n : ℕ}
    (D : TwinPhaseCompletionData E l r q q)
    (A : Matrix (Fin m) (Fin m) E.K) (C : Matrix (Fin n) (Fin n) E.K)
    (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) {oddPeriod t : ℕ}
    (positive : 0 < q) (oddPeriodOdd : Odd oddPeriod)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map E.complexEmbedding).IsHadamard)
    (odd : Odd (Nat.card G))
    (read : ∀ i j, E.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (finite : ∀ arity (word : Fin arity → Bool), (unmarkedRays D.normalizedCompletedPalette word).Finite) :
    CyclicOutcomeAtRoots D.originalPresentation.symmetricBlockPresentation := by
  have threeOdd : Odd (oddPeriod * 3) := oddPeriodOdd.mul (by decide)
  have wide : 1 < oddPeriod * 3 := by have := oddPeriodOdd.pos; omega
  have outer3 (i j : Fin m) : A i j ^ (oddPeriod * 3) = 1 := by
    rw [pow_mul, outerRoots, one_pow]
  have parent3 : D.period ∣ oddPeriod * 3 * 2 ^ t :=
    parentPeriod.trans ⟨3, by ring⟩
  have roots3 (side : Bool) (d : ℕ) (i : Fin q) : D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 3 * 2 ^ t) = 1 := by
    rcases roots side d i with zero | one
    · exact .inl zero
    · exact .inr (by rw [show oddPeriod * 3 * 2 ^ t = oddPeriod * 2 ^ t * 3 by ring,
        pow_mul, one, one_pow])
  obtain ⟨q', P', R', frame, s, cyclic, conj, orders, raw, query, branch⟩ :=
    D.exists_paidCyclicEntrance_of_momentLaws_atRoots A C row column positive (oddPeriod * 3) threeOdd
      t tensor outer3 innerRoots hadC oddRows oddColumns odd read parent3 roots3
      (TwinPhaseCompletionData.MomentLaws.mul D row column laws 3) wide finite
  exact .inr ⟨q', P', R', frame, s, cyclic, conj, orders, raw, query, branch⟩

/-- The public algorithm from the inputs of Section 11 and the two cyclic
evaluators at roots. -/
theorem hasPolynomialTimeAlgorithm_of_splitDataAtRoots (even : EvenCyclicEvaluatorsAtRoots)
    (odd : OddCyclicEvaluatorsAtRoots) {S : EdgeProblem} (data : PrimarySplitData S) :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm S.member.2 := by
  rcases data with direct | ⟨E, l, r, q, D, link, m, n, A, C, row, column, G, _, _, oddRows, oddColumns,
    oddPeriod, t, positive, oddPeriodOdd, tensor, outerRoots, innerRoots, hadC, oddCard, read,
    parentPeriod, roots, laws, finite⟩
  · exact direct
  · exact link (hasPolynomialTimeAlgorithm_of_outcomeAtRoots even odd
      (cyclicOutcomeAtRoots_of_momentLaws D A C row column oddRows oddColumns positive oddPeriodOdd
        tensor outerRoots innerRoots hadC oddCard read parentPeriod roots laws finite))

end SymPlGH.Evaluation.Sorted
