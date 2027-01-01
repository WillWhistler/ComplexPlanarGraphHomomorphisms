module

public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.MixedProbeCableMultiplication
public import SymPlGH.Core.MixedProbeCablePoint
public import SymPlGH.Problem.Native.NativeSaturatedReader

/-!
# Naturality of matrix-host multiplication

The probe passes each of the two multiplied hosts consecutively.
The tied intermediate probe labels are precisely the contraction
in the mixed cable product law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

local notation "H" => I×I
local notation "μ" => (matrixHostProductMatrix : Matrix H (H×H) ℂ)

omit [Fintype I] in
private theorem matrixHostPairEntries_single (u v : H) :
    matrixHostPairEntries (Matrix.single u.1 u.2 (1 : ℂ)) (Matrix.single v.1 v.2 1) =
      Pi.single (u,v) 1 := by
  funext ⟨x,y⟩
  rcases u with ⟨u₁,u₂⟩
  rcases v with ⟨v₁,v₂⟩
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp only [matrixHostPairEntries,Matrix.single,Matrix.of_apply,Pi.single_apply,Prod.mk.injEq]
  split_ifs <;> simp_all [eq_comm]

/-- The original ambient multiplication intertwines the
mixed passages with an exact resolution of their middle rails. -/
theorem matrixHostProduct_naturalOf_middleCompanion
    (A B C E : Matrix (I×D) (D×I) ℂ)
    (resolve : ∀ k m, (∑ j, passageBlock B k j * passageBlock C m j) = if k = m then 1 else 0) :
    mixedProbePassage A E * ((1 : Matrix D D ℂ) ⊗ₖ μ) =
      (μ ⊗ₖ (1 : Matrix D D ℂ)) *
        successiveCarrierPassage (mixedProbePassage A B) (mixedProbePassage C E) := by
  rw [matrixCarrierNaturality_iff_block]
  intro out input
  let U := mixedProbePassage A B
  let V := mixedProbePassage C E
  let T := mixedProbePassage A E
  have product (X Y : Matrix I I ℂ) :
      (passageBlock T out input * μ) *ᵥ matrixHostPairEntries X Y =
        (μ * passageBlock (successiveCarrierPassage U V) out input) *ᵥ matrixHostPairEntries X Y := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,matrixHostProductMatrix_mulVec,
      mixedProbePassage_block_mulVec,passageBlock_successiveCarrierPassage,Matrix.sum_mulVec,Matrix.mulVec_sum]
    have pair (h : D) :
        (passageBlock U h input ⊗ₖ passageBlock V out h) *ᵥ matrixHostPairEntries X Y =
          matrixHostPairEntries (mixedProbeBlock A B input h X) (mixedProbeBlock C E h out Y) := by
      rw [kronecker_mulVec_matrixHostPairEntries,mixedProbePassage_block_mulVec,mixedProbePassage_block_mulVec]
      rfl
    simp only [pair,matrixHostProductMatrix_mulVec]
    have read := congrArg entries (mixedProbeBlock_mul_of_companion A B C E resolve input out X Y).symm
    funext p
    simpa only [entries,Matrix.sum_apply,Finset.sum_apply] using congrFun read p
  ext p ⟨u,v⟩
  have row := congrFun (product (Matrix.single u.1 u.2 1) (Matrix.single v.1 v.2 1)) p
  simpa only [matrixHostPairEntries_single,Matrix.mulVec_single_one,Matrix.col_apply] using row

/-- The same middle passage can supply both of the contracted
rails of the matrix host. -/
theorem matrixHostProduct_naturalOf_mixedProbe
    (A B C : Matrix (I×D) (D×I) ℂ)
    (resolve : ∀ k m, (∑ j, passageBlock B k j * passageBlock B m j) = if k = m then 1 else 0) :
    mixedProbePassage A C * ((1 : Matrix D D ℂ) ⊗ₖ μ) =
      (μ ⊗ₖ (1 : Matrix D D ℂ)) *
        successiveCarrierPassage (mixedProbePassage A B) (mixedProbePassage B C) :=
  matrixHostProduct_naturalOf_middleCompanion A B B C resolve

end SymPlGH.TwoSorted
