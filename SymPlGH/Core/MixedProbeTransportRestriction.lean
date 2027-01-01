module

public import SymPlGH.Core.MixedProbeTransportRank
public import SymPlGH.Core.TwoCurrentChartRestriction

/-!
# Restrict the mixed cable to its two actual current ranges

The two ranges are read in their occupied charts, an old-carrier
slice at a time. The tensor order is the original physical order
at each end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {I D G : Type*} [Fintype I] [Fintype D] [Fintype G] [DecidableEq D]

omit [Fintype I] in
private theorem inputChart_mulVec_slice (J : Matrix (I × I) G ℂ)
    (v : D × G → ℂ) (i : D) :
    (fun p => (((1 : Matrix D D ℂ) ⊗ₖ J) *ᵥ v) (i,p)) =
      J *ᵥ (fun a => v (i,a)) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_const_zero,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel]

omit [Fintype I] in
private theorem outputChart_mulVec_slice (K : Matrix (I × I) G ℂ)
    (v : G × D → ℂ) (i : D) :
    (fun p => ((K ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v) (p,i)) =
      K *ᵥ (fun a => v (a,i)) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable [DecidableEq I] [DecidableEq G]

/-- A unitary cable and the exact input and output current spans
produce the current transport with its original adjoint inverse. -/
theorem restrictBetweenCurrentCharts_of_mixedImage
    (A B : Matrix (I × D) (D × I) ℂ)
    (J K : Matrix (I × I) G ℂ) (jIso : Jᴴ*J = 1) (kIso : Kᴴ*K = 1)
    (S T : Submodule ℂ ((I × I) → ℂ))
    (source : ∀ v, v ∈ S ↔ ∃ w, J *ᵥ w = v)
    (target : ∀ v, v ∈ T ↔ ∃ w, K *ᵥ w = v)
    (iso : (mixedProbePassage A B)ᴴ * mixedProbePassage A B = 1)
    (image : (mixedProbePassage A B *ᵥ ·) '' (probeCurrent (D := D) S : Set (D × (I × I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ T}) :
    let V := mixedProbePassage A B
    let beta := restrictBetweenCurrentCharts J K V
    V * ((1 : Matrix D D ℂ) ⊗ₖ J) = (K ⊗ₖ (1 : Matrix D D ℂ)) * beta ∧
      betaᴴ * beta = 1 ∧ beta * betaᴴ = 1 ∧
      Vᴴ * (K ⊗ₖ (1 : Matrix D D ℂ)) = ((1 : Matrix D D ℂ) ⊗ₖ J) * betaᴴ := by
  apply restrictBetweenCurrentCharts_unitary J K jIso kIso _ iso
  intro v
  let s := ((1 : Matrix D D ℂ) ⊗ₖ J) *ᵥ v
  have inS : s ∈ probeCurrent (D := D) S := by
    intro i
    exact (source _).mpr ⟨_,(inputChart_mulVec_slice J v i).symm⟩
  let t := mixedProbePassage A B *ᵥ s
  have inT : t ∈ {v | ∀ j, (fun p => v (p,j)) ∈ T} := by
    rw [← image]
    exact ⟨s,inS,rfl⟩
  choose w hw using fun j => (target _).mp (inT j)
  refine ⟨fun a => w a.2 a.1,?_⟩
  funext ⟨p,j⟩
  exact (congrFun (hw j) p).symm.trans
    (congrFun (outputChart_mulVec_slice K (fun a => w a.2 a.1) j) p).symm

end SymPlGH.CopyPartition
