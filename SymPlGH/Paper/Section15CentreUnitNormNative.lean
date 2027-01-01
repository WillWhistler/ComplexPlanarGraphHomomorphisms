module

public import SymPlGH.Paper.Section15CentreUnitNorm
public import SymPlGH.Paper.Section15CentreStandardForm

/-!
# The number of summands of the native centre from the norm of the vacuum unit

At a fine cut `c` the native vacuum unit is `k′ (1 ⊗ 1)`, of squared norm `|Lab_R| |Lab_L| / (s_R s_L)`
(`FineCut.natUnit_normSq`). In the standard form of the centre the squared norm of its unit is the number of its
coordinates (the centre is in the standard form, `FineCut.z_std`), and it is the norm of the vacuum unit divided by
`d_B` (`FineCut.zUnit_normSq`). Hence:

* `zDim_mul_dB`: **`zDim · d_B = ‖natUnit‖²`**;
* `zDim_mul_dB_eq`: **`zDim · d_B = |Lab_R| |Lab_L| / (s_R s_L)`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The number of summands of the centre times the block dimension is the squared norm of the vacuum unit.** -/
theorem zDim_mul_dB : (zDim c : ℂ) * ((vacBlocks c).dB : ℂ) = ((natUnit c)ᴴ * natUnit c) () () := by
  have h := unitNorm_of_std (z_laws c) (z_std c)
  rw [Fintype.card_fin, zUnit_normSq, Matrix.smul_apply, smul_eq_mul] at h
  have hd : ((vacBlocks c).dB : ℂ) ≠ 0 := by exact_mod_cast (vacBlocks c).dB_pos.ne'
  rw [← h]
  field_simp

/-- **The number of summands of the centre times the block dimension**: `zDim · d_B = |Lab_R| |Lab_L| / (s_R s_L)`. -/
theorem zDim_mul_dB_eq : (zDim c : ℂ) * ((vacBlocks c).dB : ℂ) =
      ((Fintype.card (FineProbeLabel S T true) : ℂ) * (Fintype.card (FineProbeLabel S T false) : ℂ)) *
        ((c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ))⁻¹ := by
  rw [zDim_mul_dB c, natUnit_normSq]

end FineCut

end SymPlGH.Paper.Section15
