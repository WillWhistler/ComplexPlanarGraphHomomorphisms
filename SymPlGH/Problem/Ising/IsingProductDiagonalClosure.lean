module

public import SymPlGH.Problem.UntiedSymmetricComponent
public import SymPlGH.Core.Finite.FiniteTupleSwapMinor

/-! The untied product-diagonal test is polynomially closed. -/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted SymPlGH
open scoped Classical

variable {K : Type*} [Field K] {d : ℕ}

/-- The product diagonal condition is closed. -/
theorem isClosed_isProductDiagonal :
    @IsClosed _ (matrixFrameTopology (Cube d) K) {A | IsProductDiagonal A} := by
  let : TopologicalSpace (CubeMatrix d K) := matrixFrameTopology (Cube d) K
  let : TopologicalSpace (Cube d → K) := affinePolynomialTopology (Cube d) K
  let entries (A : CubeMatrix d K) (i : Cube d) := A i i
  let f : Cube d → MvPolynomial (Cube d × Cube d) K := fun i => MvPolynomial.X (i, i)
  have continuous : Continuous entries := by
    let : TopologicalSpace (Cube d × Cube d → K) := affinePolynomialTopology (Cube d × Cube d) K
    have comp := (polynomialTupleMap_continuous f).comp
      (continuous_induced_dom : Continuous (matrixCoordinates (X := Cube d) (F := K)))
    convert comp using 1
    funext A i
    simp only [entries, Function.comp_apply, polynomialTupleMap, f, MvPolynomial.eval_X, matrixCoordinates]
  let off : Set (CubeMatrix d K) :=
    ⋂ i : Cube d, ⋂ j : {j : Cube d // i ≠ j}, {A | A i j.val = 0}
  have offClosed : IsClosed off :=
    isClosed_iInter (fun i => isClosed_iInter (fun j => matrixEntry_zero_isClosed i j.val))
  have shape : {A : CubeMatrix d K | IsProductDiagonal A} =
      off ∩ entries ⁻¹' {w | IsKronecker w} := by
    ext A
    simp only [off, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, pure, rfl⟩
      refine ⟨fun i j => Matrix.diagonal_apply_ne _ j.property, ?_⟩
      have read : entries (Matrix.diagonal w) = w := funext (Matrix.diagonal_apply_eq w)
      rwa [read]
    · rintro ⟨zeros, pure⟩
      refine ⟨entries A, pure, ?_⟩
      ext i j
      by_cases same : i = j
      · subst j
        exact (Matrix.diagonal_apply_eq _ _).symm
      · rw [Matrix.diagonal_apply_ne _ same]
        exact zeros i ⟨j, same⟩
  rw [shape]
  exact offClosed.inter (isClosed_kronecker.preimage continuous)

end SymPlGH.IsingProbes
