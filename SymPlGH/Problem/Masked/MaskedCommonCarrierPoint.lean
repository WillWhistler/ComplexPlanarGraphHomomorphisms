module

public import SymPlGH.Core.CyclicCarrierHalfBraid
public import SymPlGH.Problem.Masked.MaskedAnchorCap
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# The common charged carrier point of the two masks

The original mask fixes every vector on its support. The
relative source square at the reverse grade brings the other
mask's image back to the same vector by the Hadamard Gram law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S T : Finset I}
  (A : MaskedHadamardClassNumbering H S)

local notation "RightCode" => Fin (Fintype.card I / S.card)
local notation "LeftCode" => Fin (Fintype.card I / T.card)

/-- Every vector on the original mask is transparent through
the powered charged passage of that mask's class code. -/
theorem poweredPassage_fixesMaskState (F : MaskedDoubleHadamardForm A) (hadamard : H.IsHadamard)
    (v : I → ℂ) (outside : ∀ b ∉ S, v b = 0) (n : ℕ) (j i : RightCode) :
    passageBlock (carrierPowerPassage A.chargedPassage n) j i *ᵥ v = if j = i then v else 0 := by
  apply carrierPowerPassage_fixedSupport A.chargedPassage (S : Set I) _ v outside n j i
  intro b inside a
  ext k l
  change passageBlock A.chargedPassage k l a b = _
  rw [A.chargedPassage_at_mask F hadamard l k a b inside]
  by_cases first : a = b <;> by_cases last : k = l <;> simp [first,last,Matrix.one_apply]

omit [Fintype I] [DecidableEq I] in
/-- At the inverse grade the transposed source power reads the
literal adjoint of the original Hadamard. -/
theorem transposePower_atReverse (N : ℕ) (positive : 0 < N) (period : ∀ a b, H a b ^ N = 1) :
    Hᵀ.map (fun z => z^(N-1)) = Hᴴ := by
  ext a b
  exact (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ N positive (period b a)).symm

/-- The two outer code passages have the same carrier point at
the grade of the right charged rectangle. The opposite code uses
the reverse power of its transported rectangle. -/
theorem common_right_carrier_point (B : MaskedHadamardClassNumbering Hᵀ T)
    (Aform : MaskedDoubleHadamardForm A) (Bform : MaskedDoubleHadamardForm B)
    (hadamard : H.IsHadamard) (N : ℕ) (positive : 0 < N) (period : ∀ a b, H a b ^ N = 1)
    (v : I → ℂ) (own : ∀ a ∉ S, v a = 0) (other : ∀ b ∉ T, (H *ᵥ v) b = 0)
    (source : let Q := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ) B.chargedPassage
      (∀ n : ℕ, let U := Hᵀ.map (fun z => z^n)
        carrierPowerPassage Q n * ((1 : Matrix LeftCode LeftCode ℂ) ⊗ₖ U) =
          (U ⊗ₖ (1 : Matrix LeftCode LeftCode ℂ)) * carrierPowerPassage B.chargedPassage n)) :
    let Q := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource Hᵀ) B.chargedPassage
    (∀ i : RightCode, passageBlock (carrierPowerPassage A.chargedPassage 1) i i *ᵥ v = v) ∧
    (∀ i : LeftCode, passageBlock (carrierPowerPassage Q (N-1)) i i *ᵥ v = v) := by
  intro Q
  refine ⟨fun i => ?_,fun i => ?_⟩
  · simpa using A.poweredPassage_fixesMaskState Aform hadamard v own 1 i i
  · have reverse := source (N-1)
    dsimp only at reverse
    rw [transposePower_atReverse N positive period] at reverse
    have compare := (matrixCarrierNaturality_iff_block _ _ Hᴴ).mp reverse i i
    have fixed : passageBlock (carrierPowerPassage B.chargedPassage (N-1)) i i *ᵥ (H *ᵥ v) = H *ᵥ v := by
      simpa using B.poweredPassage_fixesMaskState Bform hadamard.transpose (H *ᵥ v) other (N-1) i i
    have recover : Hᴴ *ᵥ (H *ᵥ v) = (Fintype.card I : ℂ) • v := by
      rw [Matrix.mulVec_mulVec,hadamard.conjTranspose_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    have transported := congrArg (fun M : Matrix I I ℂ => M *ᵥ (H *ᵥ v)) compare
    simp only [← Matrix.mulVec_mulVec,fixed,recover,Matrix.mulVec_smul] at transported
    have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨A.anchor.val⟩).ne'
    exact (smul_right_injective (M := I → ℂ) live) transported

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
