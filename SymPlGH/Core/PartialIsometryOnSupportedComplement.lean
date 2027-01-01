module

public import SymPlGH.Core.PartialIsometryOnKernelComplement

/-!
# Orthogonal balance within a support projection

A map supported on a self-adjoint projection vanishes on the
complement of that projection. Its initial space is therefore
the complement of the supported kernel inside the supported
source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- The orthogonal complement of the kernel of `A` is the complement of the supported kernel
    intersected with the range of `P`. -/
theorem supportedKernel_complement
    (A : E →ₗ[ℂ] F) (P : E →ₗ[ℂ] E) (adj : P.adjoint = P)
    (square : P ∘ₗ P = P) (support : A ∘ₗ P = A) :
    A.kerᗮ = (A.ker ⊓ P.range)ᗮ ⊓ P.range := by
  have lands : P ∘ₗ A.adjoint = A.adjoint := by
    simpa only [LinearMap.adjoint_comp, adj] using congrArg LinearMap.adjoint support
  refine le_antisymm (le_inf (Submodule.orthogonal_le inf_le_left) ?_) ?_
  · rw [A.orthogonal_ker]
    rintro v ⟨w, rfl⟩
    exact ⟨A.adjoint w, LinearMap.congr_fun lands w⟩
  · rintro v ⟨ortho, ⟨w, rfl⟩⟩
    refine (A.ker.mem_orthogonal _).2 fun x hx => ?_
    have tested : P x ∈ A.ker ⊓ P.range := by
      refine ⟨?_, ⟨x, rfl⟩⟩
      exact LinearMap.mem_ker.2 ((LinearMap.congr_fun support x).trans (LinearMap.mem_ker.1 hx))
    have zero := (A.ker ⊓ P.range).inner_right_of_mem_orthogonal tested ortho
    have idem : P (P w) = P w := LinearMap.congr_fun square w
    rw [← LinearMap.adjoint_inner_right, adj, idem] at zero
    exact zero

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A coisometric supported matrix gives a unitary from the
orthogonal complement of its supported kernel onto its target
projection. The map in these coordinates is the tensorator itself. -/
def matrixIsometryOfSupportedKernel
    (source : OrthonormalBasis I ℂ E) (target : OrthonormalBasis J ℂ F)
    (A : Matrix J I ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (adj : Pᴴ = P) (square : P * P = P) (support : A * P = A)
    (coiso : A * Aᴴ = Q) (targetSupport : Q * A = A)
    (B : Submodule ℂ E)
    (defect : (A.toLin source.toBasis target.toBasis).ker ⊓ (P.toLin source.toBasis source.toBasis).range = B) :
    let balanced : Submodule ℂ E := Bᗮ ⊓ (P.toLin source.toBasis source.toBasis).range
    balanced ≃ₗᵢ[ℂ]
      (Q.toLin target.toBasis target.toBasis).range := by
  let L := A.toLin source.toBasis target.toBasis
  let M := P.toLin source.toBasis source.toBasis
  let N := Q.toLin target.toBasis target.toBasis
  have hermitian : M.adjoint = M :=
    (Matrix.toLin_conjTranspose source source P).symm.trans
      (congrArg (Matrix.toLin source.toBasis source.toBasis) adj)
  have idempotent : M ∘ₗ M = M := by
    dsimp only [M]
    rw [← Matrix.toLin_mul, square]
  have keepsInput : L ∘ₗ M = L := by
    dsimp only [L, M]
    rw [← Matrix.toLin_mul, support]
  have coisoL : L ∘ₗ L.adjoint = N := by
    dsimp only [L, N]
    rw [← Matrix.toLin_conjTranspose source target A, ← Matrix.toLin_mul, coiso]
  have targetL : N ∘ₗ L = L := by
    dsimp only [N, L]
    rw [← Matrix.toLin_mul, targetSupport]
  have copyLaw : L ∘ₗ L.adjoint ∘ₗ L = L := by
    rw [← LinearMap.comp_assoc, coisoL, targetL]
  have sourceEq : L.kerᗮ = Bᗮ ⊓ M.range := by
    rw [supportedKernel_complement L M hermitian idempotent keepsInput, defect]
  have targetEq : L.range = N.range := by rw [← L.range_self_comp_adjoint, coisoL]
  exact (LinearIsometryEquiv.ofEq _ _ sourceEq.symm).trans
    ((partialIsometryOnKernelComplement L copyLaw).trans (LinearIsometryEquiv.ofEq _ _ targetEq))

/-- The isometry built from a supported kernel acts on `x` as the matrix of `A` in the given bases. -/
@[simp] theorem matrixIsometryOfSupportedKernel_apply
    (source : OrthonormalBasis I ℂ E) (target : OrthonormalBasis J ℂ F)
    (A : Matrix J I ℂ) (P : Matrix I I ℂ) (Q : Matrix J J ℂ)
    (adj : Pᴴ = P) (square : P * P = P) (support : A * P = A)
    (coiso : A * Aᴴ = Q) (targetSupport : Q * A = A)
    (B : Submodule ℂ E)
    (defect : (A.toLin source.toBasis target.toBasis).ker ⊓ (P.toLin source.toBasis source.toBasis).range = B)
    (x : ↥(Bᗮ ⊓ (P.toLin source.toBasis source.toBasis).range : Submodule ℂ E)) :
    (matrixIsometryOfSupportedKernel source target A P Q adj square support coiso targetSupport B defect x : F) =
      A.toLin source.toBasis target.toBasis x :=
  rfl

end SymPlGH.CopyPartition
