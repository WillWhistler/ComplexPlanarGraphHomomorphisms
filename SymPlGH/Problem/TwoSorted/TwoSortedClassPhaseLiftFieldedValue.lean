module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftValue
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftFieldedValue

/-!
# Official right-class phase lift

A common right-class fibre has a class-dependent edge phase. Unary
fields ignore that fibre. On right-degree-divisible inputs, the phase
cancels and each right vertex contributes the fixed fibre cardinality.
This is the fielded-palette form of the support-class calculation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

/-- Lift a fixed right-class palette by one uniformly sized fibre.
The gauge may depend on the class and fibre position. -/
def rightClassPhaseLiftPresentation
    {l t : ℕ} (Q : Presentation l t)
    (n : ℕ) (omega : Fin t → Fin n → Q.field.K) :
    Presentation l (t * n) where
  field := Q.field
  block := fun x y =>
    let cb : Fin t × Fin n := finProdFinEquiv.symm y
    Q.block x cb.1 * omega cb.1 cb.2
  leftFields := Q.leftFields
  rightFields := Q.rightFields.map (fun f y =>
    f (finProdFinEquiv.symm y).1)

/-- Copy the plane graph and every mark occurrence to the right-class
lift. Only the fixed colour domain changes. -/
def rightClassPhaseLiftInput
    {l t : ℕ} (Q : Presentation l t)
    (n : ℕ) (omega : Fin t → Fin n → Q.field.K)
    (input : FieldedInput Q) :
    FieldedInput (rightClassPhaseLiftPresentation Q n omega) := by
  let L := rightClassPhaseLiftPresentation Q n omega
  have hright : Q.rightFields.length = L.rightFields.length := by
    simp [L, rightClassPhaseLiftPresentation]
  exact {
    graph := input.graph
    leftMarks := input.leftMarks
    rightMarks := fun v =>
      (input.rightMarks v).map (Fin.cast hright)
  }

end SymPlGH.TwoSorted
