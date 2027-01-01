module

public import SymPlGH.Problem.Ising.IsingBinaryFrame
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
/-!
# Diagonal tests in a tied Ising frame

A tied point pin is in the all-ones component. A binary table
with a nonzero read at that pin is absorbed into the component.
This supplies a tied product diagonal directly for Gram binaries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K G : Type*} [Field K] {d : ℕ}

/-- Equal unary factors on all coordinates in a given tie group. -/
def IsTiedProductDiagonal (group : Fin d → G) (A : CubeMatrix d K) : Prop :=
  ∃ (scale : K) (weight : G → Bool → K),
    A = Matrix.diagonal (fun x => scale * ∏ i, weight (group i) (x i))

/-- The frame operations and the all-ones component in one fixed
tied chart. -/
structure TiedBinaryFrame (group : Fin d → G) (K : Type*) [Field K] where
  matrices : Set (CubeMatrix d K)
  ones : frameOnes ∈ matrices
  closed : @IsClosed _ (matrixFrameTopology (Cube d) K) matrices
  cone : ∀ A ∈ matrices, ∀ c : K, c • A ∈ matrices
  series : ∀ A ∈ matrices, ∀ B ∈ matrices, A * B ∈ matrices
  entrywise : ∀ A ∈ matrices, ∀ B ∈ matrices, A ⊙ B ∈ matrices
  component : ∀ A, A ∈ matrixAllOnesComponent matrices ones ↔
    IsTiedProductDiagonal group (binaryFourier A)

namespace TiedBinaryFrame

variable {group : Fin d → G} (F : TiedBinaryFrame group K) [NeZero (2 : K)]

/-- The identity lies in the all-ones component. -/
theorem identity_mem_component : (1 : CubeMatrix d K) ∈ matrixAllOnesComponent F.matrices F.ones := by
  apply (F.component _).mpr
  rw [binaryFourier_one]
  refine ⟨1,fun _ _ => 1,?_⟩
  simp [Matrix.diagonal_one]

omit [NeZero (2 : K)] in
private theorem tiedPoint_product (bits : G → Bool) :
    IsTiedProductDiagonal group (Matrix.diagonal (UntiedBinaryFrame.pointIndicator (K := K)
      (bits ∘ group))) := by
  refine ⟨1,fun g t => if t = bits g then 1 else 0,?_⟩
  congr 1
  funext x
  rw [one_mul]
  by_cases same : x = bits ∘ group
  · subst x
    simp [UntiedBinaryFrame.pointIndicator, Function.comp_apply]
  · obtain ⟨i,different⟩ := Function.ne_iff.mp same
    exact (ite_eq_right same).trans
      (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right different)).symm

variable [Infinite K]

/-- A frame matrix with a live tied Fourier entry is a tied product diagonal. -/
theorem isTiedProductDiagonal_of_live_tied_entry (A : CubeMatrix d K) (mem : A ∈ F.matrices)
    (bits : G → Bool) (live : binaryFourier A (bits ∘ group) (bits ∘ group) ≠ 0) :
    IsTiedProductDiagonal group (binaryFourier A) := by
  let x : Cube d := bits ∘ group
  let P : CubeMatrix d K := Matrix.diagonal (UntiedBinaryFrame.pointIndicator x)
  let test := binaryFourier P
  have inComponent : test ∈ matrixAllOnesComponent F.matrices F.ones := by
    apply (F.component _).mpr
    change IsTiedProductDiagonal group (binaryFourier (binaryFourier P))
    rw [binaryFourier_involution]
    exact tiedPoint_product bits
  have pairing : (∑ i, ∑ j, test i j * A i j) ≠ 0 := by
    rw [← binaryFourier_pairing]
    change (∑ i, ∑ j, binaryFourier (binaryFourier P) i j * binaryFourier A i j) ≠ 0
    rw [binaryFourier_involution]
    simpa [P, Matrix.diagonal_apply, UntiedBinaryFrame.pointIndicator] using live
  exact (F.component _).mp (matrixAllOnesComponent_absorb_of_pairing_ne_zero _ _
    F.closed F.cone F.series F.entrywise F.identity_mem_component A mem test inComponent pairing)

/-- The Fourier transform of a frame matrix with nonzero Fourier trace is a tied product diagonal. -/
theorem isTiedProductDiagonal_of_trace_ne_zero (A : CubeMatrix d K) (mem : A ∈ F.matrices)
    (live : (binaryFourier A).trace ≠ 0) : IsTiedProductDiagonal group (binaryFourier A) := by
  rw [binaryFourier_trace] at live
  exact (F.component _).mp (matrixAllOnesComponent_absorb_of_trace_ne_zero _ _
    F.closed F.cone F.series F.entrywise F.identity_mem_component A mem live)

end TiedBinaryFrame
end SymPlGH.IsingProbes
