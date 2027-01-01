module

public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# The selector as a finite-colour GH presentation

The product colours of the algebraic selector are enumerated by `Fin (q*2)`.
This identifies the selector with an ordinary symmetric GH matrix over the
same exact field. The equality is semantic; no costed oracle reduction is
asserted here.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- Enumerate the two-element selector fibre in the public finite colour
domain. -/
def selectorColourEquiv (q : ℕ) :
    Fin (q * 2) ≃ Fin q × Bool :=
  (finProdFinEquiv (m := q) (n := 2)).symm.trans
    ((Equiv.refl (Fin q)).prodCongr finTwoEquiv)

/-- The finite symmetric interaction `A ⊗ s sᵀ`, with `s = (1,-1)`.
Its exact field presentation is inherited from `A`. -/
def selectorPresentation {q : ℕ} (P : Presentation q) :
    Presentation (q * 2) where
  field := P.field
  interaction := {
    table i j :=
      P.interaction.table (selectorColourEquiv q i).1
          (selectorColourEquiv q j).1 *
        selectorSign (selectorColourEquiv q i).2 *
        selectorSign (selectorColourEquiv q j).2
    symmetric := by
      intro i j
      rw [P.interaction.symmetric]
      ring
  }

private def selectorAssignmentEquiv (q vertices : ℕ) :
    (Fin vertices → Fin (q * 2)) ≃
      (Fin vertices → Fin q × Bool) :=
  Equiv.piCongrRight (fun _ => selectorColourEquiv q)

/-- The standard finite-colour GH sum is exactly the doubled-colour
selector sum, for every public plane input. -/
theorem selectorPresentation_value_eq_selectorValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    value (selectorPresentation P) input = selectorValue P input := by
  classical
  unfold value selectorValue selectorGraphValue
  apply Fintype.sum_equiv (selectorAssignmentEquiv q input.val.vertices)
  intro σ
  apply Finset.prod_congr rfl
  intro e _
  rfl

/-- On the public GH input type, the selector is
`2^|V|` times the original value on even-degree graphs and zero on
graphs with an odd-degree vertex. -/
theorem selectorPresentation_value_eq_evenValue {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    value (selectorPresentation P) input =
      if GraphCode.EvenDegree input.val
          (Classical.choose input.property) then
        (2 : P.field.K) ^ input.val.vertices * value P input else 0 := by
  rw [selectorPresentation_value_eq_selectorValue,
    selectorValue_eq_evenValue]

end SymPlGH.GHStatement
