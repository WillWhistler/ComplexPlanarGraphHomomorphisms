module

public import SymPlGH.Paper.Section15NativeCentre
public import SymPlGH.Paper.Section15FrobeniusTraceForm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The unit norm of the native centre and the number of its points

At a fine cut `c`, the unit of the native centre is the native vacuum unit compressed to the centre and divided by
`d_B^(1/2)` (`zUnit_eq`). Since the vacuum unit lies in the range of the centre projection:

* `zUnit_normSq`: **`‖zUnit‖² = ‖natUnit‖² / d_B`**; so when `‖natUnit‖² = r d_B` (the unit norm of the vacuum
  read in its super fibre, `centreUnit_norm_of_reading`, with `r` the number of points of the centre),
  `zUnit_normSq_of_vacuum` gives `‖zUnit‖² = r`;
* `zDim_eq_of_std`: **in the standard form the number of points is the dimension of the centre**, `r = zDim`
  (`unitNorm_of_std`).
-/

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

/-- **The squared norm of the unit of the centre** is that of the vacuum unit divided by `d_B`. -/
theorem zUnit_normSq : (zUnit c)ᴴ * zUnit c =
    (((vacBlocks c).dB : ℂ))⁻¹ • ((natUnit c)ᴴ * natUnit c) := by
  have hs : ((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ) * ((Real.sqrt (vacBlocks c).dB : ℝ) : ℂ) =
      ((vacBlocks c).dB : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have hp : (natUnit c)ᴴ * (zEmb c * (zEmb c)ᴴ) * natUnit c = (natUnit c)ᴴ * natUnit c := by
    rw [zEmb_proj, Matrix.mul_assoc, natUnit_natZ]
  rw [zUnit_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  rw [show (natUnit c)ᴴ * zEmb c * ((zEmb c)ᴴ * natUnit c) = (natUnit c)ᴴ * natUnit c by
    rw [← hp]; simp only [Matrix.mul_assoc]]
  congr 1
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, hs]

/-- **The squared norm of the unit of the centre is the number of points**, from the unit norm of the vacuum
`‖natUnit‖² = r d_B`. -/
theorem zUnit_normSq_of_vacuum {r : ℕ}
    (hU : ((natUnit c)ᴴ * natUnit c) () () = (r : ℂ) * ((vacBlocks c).dB : ℂ)) :
    ((zUnit c)ᴴ * zUnit c) () () = r := by
  rw [zUnit_normSq, Matrix.smul_apply, hU, smul_eq_mul]
  have : ((vacBlocks c).dB : ℂ) ≠ 0 := by exact_mod_cast (vacBlocks c).dB_pos.ne'
  field_simp

/-- **In the standard form the number of points of the centre is its dimension.** -/
theorem zDim_eq_of_std (z_std : ∀ a, ((zUnit c)ᴴ * a) () () = (frobeniusLeftAction (zMul c) a).trace)
    {r : ℕ} (hr : ((zUnit c)ᴴ * zUnit c) () () = r) : r = zDim c := by
  have h := unitNorm_of_std (z_laws c) z_std
  rw [hr, Fintype.card_fin] at h
  exact_mod_cast h

end FineCut

end SymPlGH.Paper.Section15
