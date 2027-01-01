module

public import SymPlGH.Problem.Tied.TiedFrameDiagonalTest
public import SymPlGH.Problem.Tied.TiedGridProductMaps
public import SymPlGH.Problem.Tied.TiedTwoWeightFourier
public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import SymPlGH.Core.MonoidCharacterClassTransfer
public import Mathlib.Algebra.Star.BigOperators
public import SymPlGH.Core.SignedPermutationMatrix

/-!
# Colour and Fourier coordinates for a tied binary frame

The same groups determine both the physical difference kernels
and the unary product on the Fourier diagonal. The frame
contains the pointwise reciprocal and support mask of each
member by closure of the positive powers of that member.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube xor)
open SymPlGH.TwoSorted SymPlGH SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {K G : Type} [Field K] {d : ℕ}
variable {group : Fin d → G}

/-- Read the tied colour kernel and the tied Fourier diagonal
in the same coordinates. -/
theorem isTiedProductDiagonal_binaryFourier_iff [NeZero (2 : K)] (group : Fin d → G)
    (A : CubeMatrix d K) :
    IsTiedProductDiagonal group (binaryFourier A) ↔
      ∃ (c : K) (weight : G × Bool → K), ∀ x y, A x y = c * tiedBinaryWeight group weight x y := by
  constructor
  · intro shape
    obtain ⟨c,w,rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group A shape
    exact ⟨c,w,fun _ _ => rfl⟩
  · rintro ⟨c,w,read⟩
    have same : A = tiedTwoWeightMatrix group c w := Matrix.ext read
    rw [same]
    exact isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix group c w

namespace TiedBinaryFrame

variable (F : TiedBinaryFrame group K)

/-- The scaled tied binary kernel lies in the all-ones component. -/
theorem kernel_mem_component [NeZero (2 : K)] (c : K) (w : G × Bool → K) :
    (fun x y => c * tiedBinaryWeight group w x y) ∈ matrixAllOnesComponent F.matrices F.ones :=
  (F.component _).mpr ((isTiedProductDiagonal_binaryFourier_iff group _).mpr ⟨c,w,fun _ _ => rfl⟩)

/-- The scaled tied binary kernel lies in the frame. -/
theorem kernel_mem [NeZero (2 : K)] (c : K) (w : G × Bool → K) :
    (fun x y => c * tiedBinaryWeight group w x y) ∈ F.matrices :=
  matrixAllOnesComponent_subset _ _ (F.kernel_mem_component c w)

end TiedBinaryFrame

/-- XOR with a fixed cube point is an involution. -/
theorem cube_xor_involutive (p : Cube d) : Function.Involutive (fun x => xor x p) := by
  intro x
  funext i
  change ((x i).xor (p i)).xor (p i) = x i
  cases x i <;> cases p i <;> rfl

/-- Translating a cube point twice by the same vector returns it. -/
@[simp] theorem cube_xor_twice (x p : Cube d) : xor (xor x p) p = x :=
  cube_xor_involutive p x

end SymPlGH.IsingProbes
