module

public import SymPlGH.Statement.GHDefs
public import SymPlGH.Statement.FiniteQbarPresentation

/-! Every finite symmetric algebraic interaction has one exact rational-
coordinate presentation. No choice of presentation is made by an input
algorithm; the choice is fixed with the interaction. -/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

private noncomputable def matrixValues {q : ℕ}
    (M : SymmetricInteraction Qbar q) : Finset Qbar := by
  classical
  exact Finset.univ.image (fun ij : Fin q × Fin q => M.table ij.1 ij.2)

private theorem matrix_value_mem {q : ℕ}
    (M : SymmetricInteraction Qbar q) (i j : Fin q) :
    M.table i j ∈ matrixValues M := by
  classical
  unfold matrixValues
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- The coverage conjunct of the public GH statement. The finite list of
matrix entries generates a finite extension of the rationals. -/
theorem presentationCoverage : PresentationCoverage := by
  intro q M
  classical
  let constants := matrixValues M
  let K : IntermediateField ℚ Qbar :=
    SymPlGH.Statement.finiteQbarField constants
  let F : ExactFieldPresentation :=
    { K := K
      dimension := Module.finrank ℚ K
      coordinates := (Module.finBasis ℚ K).equivFun
      intoQbar := K.val.toRingHom }
  let lifted : SymmetricInteraction K q :=
    { table := fun i j =>
        ⟨M.table i j,
          SymPlGH.Statement.mem_finiteQbarField constants
            (M.table i j) (matrix_value_mem M i j)⟩
      symmetric := by
        intro i j
        apply Subtype.ext
        exact M.symmetric i j }
  refine ⟨⟨F, lifted⟩, ?_⟩
  rfl

end SymPlGH.GHStatement
