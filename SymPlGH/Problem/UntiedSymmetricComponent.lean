module

public import SymPlGH.Problem.Ising.IsingBinaryFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# Recovering an untied component from symmetric tests

Rank-one Fourier projectors test each column of a binary table.
In an irreducible component containing the identity, the diagonal
is the only possible nonzero position in its column.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted SymPlGH
open scoped Classical Matrix

variable {d : ℕ} {K : Type*} [Field K]

/-- The binary Fourier transform is continuous. -/
theorem binaryFourier_continuous :
    @Continuous _ _ (matrixFrameTopology (Cube d) K) (matrixFrameTopology (Cube d) K)
      (binaryFourier : CubeMatrix d K → CubeMatrix d K) := by
  let : TopologicalSpace (CubeMatrix d K) := matrixFrameTopology (Cube d) K
  let W : CubeMatrix d K := cubeWalsh d
  let L : CubeMatrix d K := ((2 : K)^d)⁻¹ • W
  have comp := (matrixFrame_mul_right_continuous W).comp (matrixFrame_mul_left_continuous L)
  convert comp using 1
  funext A
  simp only [Function.comp_apply, binaryFourier, L, W, Matrix.smul_mul]

/-- The matrices with a given entry zero form a closed set. -/
theorem matrixEntry_zero_isClosed (i j : Cube d) :
    @IsClosed _ (matrixFrameTopology (Cube d) K) {A : CubeMatrix d K | A i j = 0} := by
  let : TopologicalSpace (CubeMatrix d K) := matrixFrameTopology (Cube d) K
  let : TopologicalSpace (Cube d × Cube d → K) := affinePolynomialTopology (Cube d × Cube d) K
  let p : MvPolynomial (Cube d × Cube d) K := MvPolynomial.X (i, j)
  have closed : IsClosed {a : Cube d × Cube d → K | MvPolynomial.eval a p = 0} :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_zeroLocus p)
  have pulled := closed.preimage
    (continuous_induced_dom : Continuous (matrixCoordinates (X := Cube d) (F := K)))
  simpa only [Set.preimage_ofPred_eq, p, MvPolynomial.eval_X, matrixCoordinates] using pulled

variable [NeZero (2 : K)]

end SymPlGH.IsingProbes
