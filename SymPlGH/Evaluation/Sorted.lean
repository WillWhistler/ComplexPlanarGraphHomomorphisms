module

public import SymPlGH.Assembly.FiniteType
public import SymPlGH.Structure.Primary.MomentLaws
public import SymPlGH.Structure.Primary.Lift
public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Problem.EdgeScaleAlgorithm

/-!
# Sorted evaluation from the primary split and the two cyclic evaluators

See Section 11: at a sorted sheet with finite raw type, the primary split gives one two-power cyclic datum with finite
raw type and a query from the public problem to it. Its order is
one (the value is computed directly), or the datum is even
(Theorem 14.1) or has a unit-charge field (Lemma 15.5).

* `EvenCyclicEvaluators`: the even evaluator (Theorem 14.1),
  `C.ValueInFP` for an even datum with FRT.
* `SymPlGH.TwoSorted.OddCyclicEvaluators`: the odd evaluator
  (Section 11).
* `PrimaryOutcome`, `SortedPrimarySplit`: the primary split in the
  evaluation direction.
* `sortedEvaluation_of_split`: the field `Frontier.sortedEvaluation` from the
  split and the two evaluators.
* `SplitConclusion`, `PrimarySplitData`: the conclusion of Section 11
  at a lift `TwinPhaseCompletionData` (the split of Theorem 10.1, the moment
  laws of Section 10, finite unmarked rays of the normalized palette), and a
  lift whose public block evaluates the edge.
* `cyclicOutcome_of_momentLaws`, `sortedEvaluation_of_splitData`: evaluation
  from these inputs through `exists_paidCyclicEntrance_of_momentLaws` and the
  cyclic entrance. The odd period is enlarged by a factor three, so
  a trivial odd part needs no separate case.
* `link_of_scaledBlock`: scalar removal (Section 11).
* `PrimaryNecessity`, `sortedEvaluation_of_necessity`: the remaining
  mathematics as one proposition on the dephased lift of
  `exists_twinPhaseData`, and `Frontier.sortedEvaluation` from it and the
  two evaluators.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Sorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord HasUnmarkedOddLeaf)
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open PlanarHom.Complexity
open SymPlGH.Assembly

private abbrev V (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation
/-- The even cyclic evaluator (Theorem 14.1 proved in Lemma 14.38):
an even two-power cyclic datum with finite raw type at the boundaries fixing shores and charges has its value in
FP (`Even/Direct/Skeleton.lean`, `Even/OriginalFrame.lean`). -/
def EvenCyclicEvaluators : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {frame : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation frame period),
    FramedCyclicPresentation.IsEvenDatum frame period → C.HasFiniteRawType → C.ValueInFP


/-- The conclusion of Section 11 at a periodic lift `D` (the
checks of the calculation pass):

* `A`, `C`, `row`, `column`, `oddRows`, `oddColumns`: the dephased split
  `K = χ ⊗ C` of Theorem 9.2, with `A` the character table of the odd
  group `G` and `C` complex Hadamard of two-power order;
* `MomentLaws`: Theorem 10.1 for the normalized moments;
* finite unmarked rays of the normalized palette: physical FRT on the core
  (Sections 7 and 11). -/
def SplitConclusion {E : ExactFieldPresentation} {l r q : ℕ}
    (D : TwinPhaseCompletionData E l r q q) : Prop :=
  ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin m) E.K) (C : Matrix (Fin n) (Fin n) E.K)
    (row column : Fin q ≃ Fin m × Fin n)
    (G : Type) (_ : CommGroup G) (_ : Fintype G)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddPeriod t : ℕ),
    0 < q ∧ Odd oddPeriod ∧
    (∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2) ∧
    (∀ i j, A i j ^ oddPeriod = 1) ∧
    (∀ i j, C i j ^ (2 ^ t : ℕ) = 1) ∧
    (C.map E.complexEmbedding).IsHadamard ∧
    Odd (Nat.card G) ∧
    (∀ i j, E.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ)) ∧
    D.period ∣ oddPeriod * 2 ^ t ∧
    (∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1) ∧
    D.MomentLaws row column oddRows oddColumns oddPeriod t ∧
    ∀ arity (word : Fin arity → Bool), (unmarkedRays D.normalizedCompletedPalette word).Finite

/-- The inputs of Section 11 at one edge problem: a direct algorithm,
or a periodic lift `D` whose public block evaluates the problem and which
satisfies `SplitConclusion`. -/
def PrimarySplitData (S : EdgeProblem) : Prop :=
  SymPlGH.GHStatement.HasPolynomialTimeAlgorithm S.member.2 ∨
  ∃ (E : ExactFieldPresentation) (l r q : ℕ) (D : TwinPhaseCompletionData E l r q q),
    (SymPlGH.GHStatement.HasPolynomialTimeAlgorithm D.originalPresentation.symmetricBlockPresentation →
      SymPlGH.GHStatement.HasPolynomialTimeAlgorithm S.member.2) ∧
    SplitConclusion D

/-- Scalar removal (Section 11: `κ` is removed at cost `κ^{|E|}`): if the
edge is a scalar times the public block of a presentation with no
fields, an algorithm for that block evaluates the edge. -/
theorem link_of_scaledBlock {l r : ℕ} (P : Presentation l r) (B : Fin l → Fin r → P.field.K)
    (scalar : P.field.K) (scaled : ∀ x y, B x y = scalar * P.block x y) :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm P.symmetricBlockPresentation →
      SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (EdgeProblem.sorted P.field B).member.2 := by
  intro algorithm
  have table : symmetricBlock B = fun i j => scalar * symmetricBlock P.block i j := by
    funext i j
    simp only [symmetricBlock]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [scaled]
  have same : (unmarkedPresentation P.field B).symmetricBlockPresentation =
      P.symmetricBlockPresentation.edgeScale scalar := by
    unfold Presentation.symmetricBlockPresentation SymPlGH.GHStatement.Presentation.edgeScale
      SymPlGH.GHStatement.SymmetricInteraction.edgeScale
    simp only [unmarkedPresentation]
    congr 2
  have target := SymPlGH.GHStatement.edgeScale_hasPolynomialTimeAlgorithm_of_original _ scalar algorithm
  rw [← same] at target
  exact target

/-- The remaining mathematics of the primary split at a sorted sheet with
finite raw type (for Corollary 11.6): for some positive multiple `h` of the lift period,
every lift `D` of the edge over its own field at period `h`, with core
dephased at the class `0` (as produced by `exists_twinPhaseData`), satisfies
`SplitConclusion`. -/
def PrimaryNecessity : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (L : PeriodicLift fun x y => F.complexEmbedding (B x y)),
    SymPlGH.FiniteType.SortedFRT (Matrix.of B) →
    ∃ h : ℕ, 0 < h ∧ L.period ∣ h ∧
      ∀ (D : TwinPhaseCompletionData F l r L.order L.order) (κ : F.K),
        D.period = h → D.couponExponent = h →
        D.leftClass = L.rowClass → D.rightClass = L.colClass →
        (∀ b, D.core ⟨0, L.order_pos⟩ b = 1) → (∀ a, D.core a ⟨0, L.order_pos⟩ = 1) → κ ≠ 0 →
        (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y)) →
        (∃ ρ σ : Fin L.order → ℂ, (∀ a, ρ a ^ h = 1) ∧ (∀ b, σ b ^ h = 1) ∧
          ∀ a b, F.complexEmbedding (D.core a b) = ρ a * L.core a b * σ b) →
        SplitConclusion D

/-- The inputs of Section 11 at every sorted sheet with finite raw type,
from `PrimaryNecessity`: the lift is read in the coefficient field and the
scalar is removed. -/
theorem splitData_of_necessity (nec : PrimaryNecessity) {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (sheet : (EdgeProblem.sorted F B).IsSheet)
    (finite : (EdgeProblem.sorted F B).FRT) : PrimarySplitData (EdgeProblem.sorted F B) := by
  obtain ⟨L⟩ := sheet
  obtain ⟨h, hpos, hdiv, conclude⟩ := nec F B L finite
  obtain ⟨D, κ, period, coupon, left, right, rowOne, colOne, live, scaled, gauge⟩ :=
    SymPlGH.Structure.Primary.exists_twinPhaseData L h hpos hdiv
  refine .inr ⟨F, l, r, L.order, D, ?_,
    conclude D κ period coupon left right rowOne colOne live scaled gauge⟩
  exact link_of_scaledBlock D.originalPresentation B κ scaled

end SymPlGH.Evaluation.Sorted
