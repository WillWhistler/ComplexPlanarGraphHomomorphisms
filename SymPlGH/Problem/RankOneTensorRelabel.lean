module

public import SymPlGH.Problem.RankOneTensorBranch
public import SymPlGH.Problem.RankOneTensorFactor
public import SymPlGH.Problem.Twin.TwinMeasure
public import SymPlGH.Problem.MatrixRelabelMeasure

/-!
# A relabelled rank-one tensor factor

An entrywise colour equivalence identifies an original public matrix
with an explicit rank-one tensor presentation. Exact evaluation,
complexity branches and the induction measure then transport across
that equivalence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- Colour relabelling preserves the complete plane-multigraph GH sum
when the fixed field and every matrix entry agree. -/
theorem value_eq_of_matrix_relabel
    {q r : ℕ} (P : Presentation q)
    (N : SymmetricInteraction P.field.K r)
    (e : Fin q ≃ Fin r)
    (hentry : ∀ i j,
      P.interaction.table i j = N.table (e i) (e j))
    (input : PlaneGraphInput) :
    value P input =
      value ({ field := P.field, interaction := N } : Presentation r)
        input := by
  classical
  unfold value
  let G := input.val.toGraph (Classical.choose input.property)
  change (∑ σ : Fin input.val.vertices → Fin q,
      ∏ edge : Fin input.val.edges.length,
        P.interaction.table (σ (G.src edge)) (σ (G.dst edge))) =
    ∑ τ : Fin input.val.vertices → Fin r,
      ∏ edge : Fin input.val.edges.length,
        N.table (τ (G.src edge)) (τ (G.dst edge))
  apply Fintype.sum_equiv
    (Equiv.piCongrRight (fun _ : Fin input.val.vertices => e))
  intro assignment
  apply Finset.prod_congr rfl
  intro edge _
  exact hentry _ _

end SymPlGH.GHStatement
