module

public import SymPlGH.Problem.Induction

/-!
# An official finite-colour presentation of moment expansions

A fixed finite-fibre moment datum has a finite expanded colour type.
Enumerating it by `Fin q` gives an ordinary planar GH presentation over
the same exact field. Its public graph input and answer encodings are
identical to those of the degree-weighted quotient problem. This is
the costed fixed-presentation form.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

variable {m : ℕ} {Fibre : Fin m → Type}
variable [∀ c, Fintype (Fibre c)]

/-- A numbering of the expansion colours. -/
noncomputable def momentExpansionFinEquiv :
    Fin (Fintype.card (MomentExpansionColor Fibre)) ≃
      MomentExpansionColor Fibre :=
  (Fintype.equivFin _).symm

/-- The expansion as a canonical public `Fin q` symmetric
interaction. The palette remains fixed outside each graph input. -/
noncomputable abbrev momentExpansionPresentation
    (P : Presentation m)
    (amplitude : ∀ c, Fibre c → P.field.K) :
    Presentation (Fintype.card (MomentExpansionColor Fibre)) where
  field := P.field
  interaction := {
    table := fun i j => momentExpansionInteraction
      P.interaction amplitude
      (momentExpansionFinEquiv (Fibre := Fibre) i)
      (momentExpansionFinEquiv (Fibre := Fibre) j)
    symmetric := by
      intro i j
      exact momentExpansionInteraction_symmetric
        P.interaction amplitude _ _
  }

private noncomputable def momentExpansionAssignmentEquiv
    (vertices : ℕ) :
    (Fin vertices →
      Fin (Fintype.card (MomentExpansionColor Fibre))) ≃
      (Fin vertices → MomentExpansionColor Fibre) :=
  Equiv.piCongrRight (fun _ => momentExpansionFinEquiv)

/-- The ordinary GH value of the expanded public matrix equals the
degree-weighted value of the fixed quotient on exactly the same plane
multigraph, including loops and isolates. -/
theorem momentExpansionPresentation_value_eq_weighted
    (P : Presentation m)
    (amplitude : ∀ c, Fibre c → P.field.K)
    (input : PlaneGraphInput) :
    value (momentExpansionPresentation P amplitude) input =
      degreeWeightedValue P
        (momentExpansionWeight amplitude) input := by
  classical
  let G := input.val.toGraph (Classical.choose input.property)
  have hsum :
      (∑ σ : Fin input.val.vertices →
          Fin (Fintype.card (MomentExpansionColor Fibre)),
        ∏ e : Fin input.val.edges.length,
          (momentExpansionPresentation P amplitude).interaction.table
            (σ (G.src e)) (σ (G.dst e))) =
      ∑ τ : Fin input.val.vertices → MomentExpansionColor Fibre,
        ∏ e : Fin input.val.edges.length,
          momentExpansionInteraction P.interaction amplitude
            (τ (G.src e)) (τ (G.dst e)) := by
    apply Fintype.sum_equiv
      (momentExpansionAssignmentEquiv
        (Fibre := Fibre) input.val.vertices)
    intro σ
    apply Finset.prod_congr rfl
    intro e _
    rfl
  change (∑ σ : Fin input.val.vertices →
      Fin (Fintype.card (MomentExpansionColor Fibre)),
    ∏ e : Fin input.val.edges.length,
      (momentExpansionPresentation P amplitude).interaction.table
        (σ (G.src e)) (σ (G.dst e))) = _
  rw [hsum]
  exact momentExpansion_graphValue_eq_degreeWeighted
    G P.interaction amplitude

end SymPlGH.GHStatement
