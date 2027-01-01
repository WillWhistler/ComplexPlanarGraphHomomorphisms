module

public import SymPlGH.Problem.Dressed.DressedComponentTensor
public import SymPlGH.Problem.ComponentTensorOrthogonality
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Hadamard factor of the dressed core grid

The fixed-charge multiplicity is uniform on the column classes.
At one common row site the physical Gram orthogonality therefore
gives the orthogonality of the component factor. Normalizing
its common entry modulus makes it a complex Hadamard matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexNorm qbarComplexNorm_embed)
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable (G : D.DressedCoreGridFrame)
local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- The component factor has orthogonal rows. -/
theorem component_offDiagonal
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (left : Dom 0 → Qbarˣ) (right : Dom 1 → Qbarˣ) (rightOrder : ∀ y, IsOfFinOrder (right y))
    (component : Fin G.count → Fin G.count → Qbarˣ)
    (factor : ∀ x y, G.top (x,y) = left x * component (G.leftChart.component x) (G.rightChart.component y) * right y)
    (a a' : Fin G.count) (different : a ≠ a') :
    let A : Matrix (Fin G.count) (Fin G.count) ℂ := fun a b => qbarComplexEmbedding (component a b : Qbar)
    (A * Aᴴ) a a' = 0 := by
  let M := (D.dressedCrossTable G.seed).map qbarComplexEmbedding
  let A : Matrix (Fin G.count) (Fin G.count) ℂ := fun a b => qbarComplexEmbedding (component a b : Qbar)
  change (A * Aᴴ) a a' = 0
  obtain ⟨c,β,shape⟩ := G.dressedGrid G.seed G.seedRelations
  let kernel (s t : Cube G.dimension) := G.baseKernel s t * (c * cubeCoordinateProduct β s t)
  let W : Matrix (Cube G.dimension) (Cube G.dimension) ℂ :=
    fun s t => qbarComplexEmbedding (kernel s t : Qbar)
  have rowLive (s : Cube G.dimension) : W s ≠ 0 := by
    intro dead
    let t : Cube G.dimension := fun _ => false
    exact (map_ne_zero qbarComplexEmbedding).mpr (kernel s t).ne_zero (congrFun dead t)
  have rightUnit (y : Dom 1) :
      qbarComplexEmbedding (right y : Qbar) * star (qbarComplexEmbedding (right y : Qbar)) = 1 := by
    have norm := congrArg qbarComplexEmbedding (norm_eq_one_of_finiteOrder _ (rightOrder y))
    rw [qbarComplexNorm_embed,map_one] at norm
    have normReal : ‖qbarComplexEmbedding (right y : Qbar)‖ = 1 :=
      Complex.ofReal_injective (norm.trans Complex.ofReal_one.symm)
    rw [Complex.star_def,Complex.mul_conj',normReal,Complex.ofReal_one,one_pow]
  have reads (x : Dom 0) (y : Dom 1) :
      M x y = qbarComplexEmbedding (left x : Qbar) *
        A (G.leftCoordinate x).1 (G.rightCoordinate y).1 *
        W (G.leftCoordinate x).2 (G.rightCoordinate y).2 * qbarComplexEmbedding (right y : Qbar) := by
    have same (z : Dom 0 × Dom 1 → Qbarˣ) :
        D.dressedCrossTable z x y = D.dressedCrossTable 1 x y * (z (x,y) : Qbar) := by
      simp only [dressedCrossTable,Matrix.of_apply,Pi.one_apply,Units.val_one,mul_one]
    have seedRead : G.seed (x,y) =
      c * cubeCoordinateProduct β (G.leftCoordinate x).2 (G.rightCoordinate y).2 := by
      apply Units.ext
      change (G.seed (x,y) : Qbar) = (c : Qbar) *
        (Units.coeHom Qbar) (cubeCoordinateProduct β (G.leftCoordinate x).2 (G.rightCoordinate y).2)
      rw [map_cubeCoordinateProduct]
      exact shape x y
    dsimp only [M,A,W,kernel,Matrix.map_apply]
    rw [same, G.original_read left right component factor,seedRead]
    simp only [Units.val_mul,map_mul]
    ring
  have orthogonal (x x' : Dom 0) (disjoint : (G.leftCoordinate x).1 ≠ (G.leftCoordinate x').1) :
      (M * Mᴴ) x x' = 0 := by
    apply not_ne_iff.mp
    intro live
    apply disjoint
    rw [leftCoordinate,G.leftComponent,leftCoordinate,G.leftComponent]
    apply (G.leftChart.support x x').mp
    rwa [Matrix.map_mul,exactCrossAdjoint_complex]
  let i := D.quotientClass (Classical.choice (inferInstance : Nonempty (Dom 0))).val
  obtain ⟨width,positive,fibres⟩ := D.exists_uniform_quotientClass_fibres reduced zeroFree
    (Nat.zero_lt_of_lt i.isLt) notHard 1
  have widthRead (b : Fin G.count × Cube G.dimension) : Nat.card {y : Dom 1 // G.rightCoordinate y = b} = width := by
    let e : {y : Dom 1 // G.rightCoordinate y = b} ≃
        {y : Dom 1 // D.quotientClass y.val = G.rightClass.symm b} :=
      Equiv.subtypeEquivRight (fun y => (G.rightClass.eq_symm_apply (x := b) (y := D.quotientClass y.val)).symm)
    exact (Nat.card_congr e).trans (fibres (G.rightClass.symm b))
  exact componentTensor_inner_zero M G.leftCoordinate G.rightCoordinate (G.leftCoordinate_surjective reduced)
    width positive widthRead (fun x => qbarComplexEmbedding (left x : Qbar))
    (fun y => qbarComplexEmbedding (right y : Qbar))
    (fun x => (map_ne_zero qbarComplexEmbedding).mpr (left x).ne_zero) rightUnit A W
    rowLive reads orthogonal a a' different

private theorem unit_mem_unitary_of_norm_one {z : ℂ} (norm : ‖z‖ = 1) : z ∈ unitary ℂ := by
  have h : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj',norm,Complex.ofReal_one,one_pow]
  exact ⟨by simpa only [mul_comm] using h,h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The normalized component is a Hadamard matrix. -/
theorem componentNormalized_isHadamard
    [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (left : Dom 0 → Qbarˣ) (right : Dom 1 → Qbarˣ)
    (leftOrder : ∀ x, IsOfFinOrder (left x)) (rightOrder : ∀ y, IsOfFinOrder (right y))
    (component : Fin G.count → Fin G.count → Qbarˣ)
    (factor : ∀ x y, G.top (x,y) = left x * component (G.leftChart.component x) (G.rightChart.component y) * right y)
    (a₀ b₀ : Fin G.count) :
    Matrix.IsHadamard (fun a b => qbarComplexEmbedding ((component a b / component a₀ b₀ : Qbarˣ) : Qbar)) := by
  let A : Matrix (Fin G.count) (Fin G.count) ℂ := fun a b => qbarComplexEmbedding (component a b : Qbar)
  let C : Matrix (Fin G.count) (Fin G.count) ℂ :=
    fun a b => qbarComplexEmbedding ((component a b / component a₀ b₀ : Qbarˣ) : Qbar)
  have norm (a b : Fin G.count) : ‖A a b‖ = ‖A a₀ b₀‖ :=
    Complex.ofReal_injective (by
      simpa only [qbarComplexNorm_embed] using congrArg qbarComplexEmbedding
        (G.component_constantNorm reduced zeroFree left right leftOrder rightOrder component factor a a₀ b b₀))
  have refLive : A a₀ b₀ ≠ 0 := (map_ne_zero qbarComplexEmbedding).mpr (component a₀ b₀).ne_zero
  have normalized (a b : Fin G.count) : C a b = A a b / A a₀ b₀ := by
    dsimp only [C,A]
    rw [Units.val_div_eq_div_val,map_div₀]
  have unit (a b : Fin G.count) : C a b ∈ unitary ℂ := by
    apply unit_mem_unitary_of_norm_one
    rw [normalized,norm_div,norm,div_self (norm_ne_zero_iff.mpr refLive)]
  have rank : C * Cᴴ = (Fintype.card (Fin G.count) : ℂ) • (1 : Matrix (Fin G.count) (Fin G.count) ℂ) := by
    ext a a'
    by_cases same : a = a'
    · subst a'
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,ite_true,smul_eq_mul,mul_one]
      simp only [fun b => (unit a b).2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    · have off := G.component_offDiagonal reduced zeroFree notHard left right rightOrder component factor a a' same
      change (A * Aᴴ) a a' = 0 at off
      simp only [Matrix.smul_apply,Matrix.one_apply,same,ite_false,smul_zero,Matrix.mul_apply,Matrix.conjTranspose_apply]
      have entry (b : Fin G.count) : C a b * star (C a' b) =
          (A a b * star (A a' b)) * (A a₀ b₀ * star (A a₀ b₀))⁻¹ := by
        have starDiv (x y : ℂ) : star (x / y) = star x / star y :=
          map_div₀ (starRingEnd ℂ) x y
        rw [normalized a b,normalized a' b,starDiv (A a' b) (A a₀ b₀),div_mul_div_comm,div_eq_mul_inv]
      rw [Finset.sum_congr rfl (fun b _ => entry b),← Finset.sum_mul]
      change (A * Aᴴ) a a' * _ = 0
      rw [off,zero_mul]
  have cardLive : (Fintype.card (Fin G.count) : ℂ) ≠ 0 := by
    let _ : Nonempty (Fin G.count) := ⟨a₀⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Matrix.IsHadamard.of_mul_conjTranspose unit rank (IsRegular.of_ne_zero cardLive)

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
