module

public import SymPlGH.Problem.Actual.ActualCrossPublicPayment
public import SymPlGH.Problem.Positive.PositiveCrossTensorChart
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# The nonnegative shape of a positive saturated cross table

The public block for the positive specialization reduces to the
original problem. On the nonhard branch the nonnegative
classification reads an Ising tensor on the two original shores,
with positive outer weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open SymPlGH.Bridge
open scoped Classical

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- If the original presentation is not Turing hard and a table respecting the actual cross
    relations reads as a positive real matrix, that matrix is, up to bijections of rows and
    columns, `a i * b j` times a Boolean cube tensor with positive weights. -/
theorem positiveShape_of_actualCrossRelations
    (lPositive : 0 < l) (rPositive : 0 < r)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (target : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations target)
    (real : Fin l → Fin r → ℝ) (positive : ∀ i j, 0 < real i j)
    (read : ∀ i j, qbarComplexEmbedding
      (target (leftDomainEquiv l r i,rightDomainEquiv l r j) : Qbar) = (real i j : ℂ)) :
    ∃ (m n k : ℕ) (a : Fin m → ℝ) (b : Fin n → ℝ) (ρ : Fin k → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ (∀ j, 0 < ρ j) ∧
      ∃ (left : Fin l ≃ Fin m × PlanarHom.Boolean.Cube k)
        (right : Fin r ≃ Fin n × PlanarHom.Boolean.Cube k),
        ∀ i j, real i j = a (left i).1 * b (right j).1 *
          PlanarHom.Boolean.tensor ρ (left i).2 (right j).2 := by
  obtain ⟨E,block,table,⟨query⟩⟩ := D.exists_actualCrossPublicQuery target relations
  let Q := (unmarkedPresentation E block).symmetricBlockPresentation
  have entry (i : Fin l) (j : Fin r) : E.complexEmbedding (block i j) = (real i j : ℂ) := by
    change qbarComplexEmbedding (E.intoQbar (block i j)) = _
    rw [table, read]
  have full (i j : Fin (l+r)) :
      Q.field.complexEmbedding (Q.interaction.table i j) = ((symmetricBlock real i j : ℝ) : ℂ) := by
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective j
    change E.complexEmbedding (symmetricBlock block (finSumFinEquiv x) (finSumFinEquiv y)) = _
    cases x <;> cases y <;> simp [symmetricBlock, entry]
  have nonnegative (i j : Fin (l+r)) : 0 ≤ symmetricBlock real i j := by
    unfold symmetricBlock
    split <;> try exact le_rfl
    all_goals exact (positive _ _).le
  have classification := realNonnegative_publicClass_of_notHard Q
    (fun i j => ⟨symmetricBlock real i j,full i j⟩)
    (fun i j => by rw [full, Complex.ofReal_re]; exact nonnegative i j)
    (notTuringHard_of_publicFiniteQuery Q D.originalPresentation.symmetricBlockPresentation query notHard)
  simp only [full, Complex.ofReal_re] at classification
  exact positiveCrossTensor_of_nonnegativeClass real lPositive rPositive positive classification

end SymPlGH.TwoSorted.TwinPhaseCompletionData
