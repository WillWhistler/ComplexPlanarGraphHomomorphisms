module

public import SymPlGH.Evaluation.Parity.SortedEdge
public import SymPlGH.Evaluation.Parity.Moments
public import SymPlGH.Hardness.Ordinary.OrderOne
public import SymPlGH.Evaluation.Ordinary.Normal

/-!
# Ordinary parity: the case split and the all-even branch

See Lemma 45.1. An ordinary sheet is read through
its normalized lift (core diagonal one, `normalizeLift`).

* `ordinary_case_split`: at physical FRT, either the normalized core
  has order one, or it has order at least two and some odd moment below
  the full period is nonzero (the parity evaluator of Section 17), or it has
  order at least two, all odd moments vanish, and the sorted sheet of Section 16
  exists (`exists_sortedSheet`): regular block `Λ = √n G`, and the sorted edge `β_x² Λ(i(x), α)` presented over a
  number field as an `IsSheet`.
* `AllEvenSortedTransfer`: the two reductions of Section 16 between the
  ordinary sheet and that sorted sheet (from ordinary FRT to sorted
  FRT, and the reverse construction), stated for every such sorted
  sheet.
* `ordinaryEvaluation_allEven`: in the all-even branch, the sorted
  evaluator (the type of `Frontier.sortedEvaluation`) and the transfer
  give `HasPolynomialTimeAlgorithm P`.
* `ordinaryEvaluation_of_parity`: the field `Frontier.ordinaryEvaluation`
  from the typed parity evaluator, the sorted evaluator and the two
  reductions of Section 16.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Hardness.Ordinary SymPlGH.ProjectingSpider
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix BigOperators

/-- The normalized lift of an ordinary sheet. -/
def sheetLift {q : ℕ} (P : Presentation q) (sheet : (EdgeProblem.ordinary P).IsSheet) :
    OrdLift P :=
  normalizeLift (Classical.choice sheet)

/-- The diagonal of the core of the sheet lift is `1`. -/
theorem sheetLift_diag {q : ℕ} (P : Presentation q) (sheet : (EdgeProblem.ordinary P).IsSheet)
    (a : Fin (sheetLift P sheet).order) : (sheetLift P sheet).core a a = 1 :=
  normalizeLift_core_diag _ a

/-- The type of `Frontier.sortedEvaluation` at `FRT := EdgeProblem.FRT`. -/
def SortedEvaluation : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K),
    (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT →
      HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2

/-- The type of `Frontier.ordinaryEvaluation` at `FRT := EdgeProblem.FRT`. -/
def OrdinaryEvaluation : Prop :=
  ∀ {q : ℕ} (P : Presentation q), (EdgeProblem.ordinary P).IsSheet →
    (EdgeProblem.ordinary P).FRT → HasPolynomialTimeAlgorithm P

/-- **The two reductions of Corollary 16.9** between an ordinary sheet whose odd
moments vanish and its sorted sheet: sorted FRT from ordinary FRT
(right-vertex trees), and the ordinary value from the sorted value
(left leaf adjustment, triangle identities, checkerboard triangulation
of black faces). -/
def AllEvenSortedTransfer : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    OddMomentsVanish L → (EdgeProblem.ordinary P).FRT →
    ∀ (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (F : ExactFieldPresentation)
      (B : Fin q → Fin L.order → F.K),
      Λ = (Real.sqrt L.order : ℂ) • G → Gᴴ * G = 1 → (∀ r, ∑ c, G c r = 1) →
      TriangleLaw L.core G →
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
      (EdgeProblem.sorted F B).FRT ∧
        (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 →
          HasPolynomialTimeAlgorithm P)

/-- **The all-even branch is evaluated** by the sorted evaluator through
the reductions of Section 16. -/
theorem ordinaryEvaluation_allEven (sortedEval : SortedEvaluation)
    (transfer : AllEvenSortedTransfer) {q : ℕ} (P : Presentation q)
    (sheet : (EdgeProblem.ordinary P).IsSheet) (frt : (EdgeProblem.ordinary P).FRT)
    (h2 : 2 ≤ (sheetLift P sheet).order) (hvan : OddMomentsVanish (sheetLift P sheet)) :
    HasPolynomialTimeAlgorithm P := by
  obtain ⟨G, Λ, F, B, hΛ, hGu, hcol, -, tri, -, -, hB, hS⟩ :=
    exists_sortedSheet (sheetLift P sheet) (sheetLift_diag P sheet) h2 frt
  obtain ⟨sfrt, red⟩ := transfer P (sheetLift P sheet) (sheetLift_diag P sheet) h2 hvan frt
    G Λ F B hΛ hGu hcol tri hB
  exact red (sortedEval F B hS sfrt)

/-- **`Frontier.ordinaryEvaluation`** from the typed parity evaluator
(odd branch, `hasPolynomialTimeAlgorithm_of_oddMoment`, which
also settles order one), the sorted evaluator and the two reductions of
Corollary 16.9. -/
theorem ordinaryEvaluation_of_parity
    (evaluate : SymPlGH.Evaluation.Ordinary.TypedParityEvaluation)
    (sortedEval : SortedEvaluation) (transfer : AllEvenSortedTransfer) :
    OrdinaryEvaluation := by
  intro q P sheet frt
  by_cases hv : OddMomentsVanish (sheetLift P sheet)
  · by_cases one : (Classical.choice sheet).order = 1
    · exact SymPlGH.Evaluation.Ordinary.hasPolynomialTimeAlgorithm_of_orderOne P _ one
    · have h2 : 2 ≤ (sheetLift P sheet).order := by
        have := (Classical.choice sheet).order_pos
        change 2 ≤ (Classical.choice sheet).order
        omega
      exact ordinaryEvaluation_allEven sortedEval transfer P sheet frt h2 hv
  · exact SymPlGH.Evaluation.Ordinary.hasPolynomialTimeAlgorithm_of_oddMoment evaluate P _ frt hv

end SymPlGH.Evaluation.Parity
