module

public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Problem.AllOnesFrameAbsorption

/-!
# Monomial binaries at an untied Ising unit

The Fourier image of the all-ones component consists of product
diagonals. The coordinate point diagonals test arbitrary members of
the closed frame, including members with zero rows or columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted SymPlGH
open scoped Classical BigOperators Matrix

variable {d : ℕ} {K : Type*} [Field K]

/-- The diagonal of a tensor product of binary diagonal matrices. -/
def IsProductDiagonal (A : CubeMatrix d K) : Prop :=
  ∃ f : Cube d → K, IsKronecker f ∧ A = Matrix.diagonal f

/-- The exact component and operations of an untied binary frame. -/
structure UntiedBinaryFrame (d : ℕ) (K : Type*) [Field K] where
  matrices : Set (CubeMatrix d K)
  ones : frameOnes ∈ matrices
  closed : @IsClosed _ (matrixFrameTopology (Cube d) K) matrices
  cone : ∀ A ∈ matrices, ∀ c : K, c • A ∈ matrices
  series : ∀ A ∈ matrices, ∀ B ∈ matrices, A * B ∈ matrices
  entrywise : ∀ A ∈ matrices, ∀ B ∈ matrices, A ⊙ B ∈ matrices
  transpose : ∀ A ∈ matrices, Aᵀ ∈ matrices
  component : ∀ A, A ∈ matrixAllOnesComponent matrices ones ↔ IsProductDiagonal (binaryFourier A)

namespace UntiedBinaryFrame

variable (F : UntiedBinaryFrame d K) [NeZero (2 : K)]

/-- The specified component contains the series identity. -/
theorem identity_mem_component : (1 : CubeMatrix d K) ∈ matrixAllOnesComponent F.matrices F.ones := by
  apply (F.component _).mpr
  rw [binaryFourier_one]
  exact ⟨fun _ => 1,⟨1,fun _ _ => 1,fun _ => by simp⟩,Matrix.diagonal_one.symm⟩

/-- The indicator of a point. -/
def pointIndicator (a : Cube d) (x : Cube d) : K := if x = a then 1 else 0

variable [Infinite K]

end UntiedBinaryFrame

end SymPlGH.IsingProbes
