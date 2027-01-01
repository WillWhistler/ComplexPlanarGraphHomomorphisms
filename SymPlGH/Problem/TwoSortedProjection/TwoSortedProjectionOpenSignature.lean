module

public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedSignature
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionOpenPowerGeometry
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleScalarRecovery
public import SymPlGH.Problem.TwoSorted.TwoSortedGramPublicInput
/-!
# Exact field signatures of the marked projection cell and cross pump

The two row centres use the same actual palette mark. A column junction
carries weight one. The resulting cross table is a positive power of the
marked bundle interaction followed by the original rectangular block,
with the column colour as its first index.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom

noncomputable section

variable {L R F : Type} [CommSemiring F]

/-- The given rectangular block with its column index first. -/
def Presentation.columnBlock {l r : ℕ} (P : Presentation r l) :
    Matrix (Fin l) (Fin r) P.field.K :=
  Matrix.of fun y x => P.block x y

/-- Actual row mark and unit field for unmarked column vertices. -/
def Presentation.openProjectionField {l r : ℕ} (P : Presentation r l)
    (mark : Fin P.leftFields.length) : Fin l ⊕ Fin r → P.field.K :=
  Sum.elim (fun _ => 1) (P.leftFields.get mark)

/-- The open projection field is one on left colours. -/
@[simp] theorem Presentation.openProjectionField_inl {l r : ℕ}
    (P : Presentation r l) (mark : Fin P.leftFields.length) (y : Fin l) :
    P.openProjectionField mark (.inl y) = 1 := rfl

end
end SymPlGH.TwoSorted
