module

public import SymPlGH.Paper.Section15NativeCentre
public import SymPlGH.Evaluation.Odd.Fine.PassesSubCarrier
public import SymPlGH.Evaluation.Odd.Fine.TensorPassing

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine corner passes the passage of the centre through the fine reference

The passage `zRef` of the centre through the fine reference is the compression, along the isometry
`zEmb` onto the centre, of the compressed passage `hostRef` of the host of the cut (the tensor carrier
of the two fine strands): `zRef = (zEmbᴴ ⊗ 1) hostRef (1 ⊗ zEmb)` (`FineCut.zRef_eq`). Since `hostRef`
commutes with the centre projection `zEmb zEmbᴴ`, `zEmb` is a natural isometry from the centre into the
host (`FineCut.hostRef_zEmb`, `FineCut.hostRef_adj_zEmb`), and the fine corner, which passes both strands and
so the host, passes the centre (`FineCut.zRef_passes`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The passage of the centre through the fine reference is the compression of that of the host.** -/
theorem zRef_eq : zRef c = ((zEmb c)ᴴ ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * hostRef c *
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zEmb c) := by
  show Coord.mat (Coord.dagger.adjoint (compressPass (D := Coord.dagger) (hostRefPass c) (zIso c))) = _
  unfold compressPass
  simp only [mat_dagger_adjoint, Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one]
  rfl

theorem zEmb_natZ : natZ c * zEmb c = zEmb c := by
  rw [← zEmb_proj, Matrix.mul_assoc, zEmb_iso, Matrix.mul_one]

theorem zEmbAdj_natZ : (zEmb c)ᴴ * natZ c = (zEmb c)ᴴ := by
  rw [← zEmb_proj, ← Matrix.mul_assoc, zEmb_iso, Matrix.one_mul]

/-- The passage of the fine reference through the host, cut to the centre. -/
theorem hostRef_zEmb : hostRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zEmb c) =
    (zEmb c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * zRef c := by
  rw [zRef_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, zEmb_proj c,
    ← hostRef_natZ, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, zEmb_natZ]

/-- The adjoint passage of the fine reference through the host, cut to the centre. -/
theorem hostRef_adj_zEmb : (hostRef c)ᴴ * (zEmb c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) =
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zEmb c) * (zRef c)ᴴ := by
  have hn := congrArg conjTranspose (hostRef_natZ c)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at hn
  rw [natZ_herm c] at hn
  rw [zRef_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, zEmb_proj c, hn, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, zEmb_natZ]

/-- **The fine corner passes the passage of the centre through the fine reference.** -/
theorem zRef_passes :
    PassesCarrier (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol (zRef c) (c.V * c.Vᴴ) := by
  have hH : PassesCarrier (d.codeFamily.compMulOf c.sort c.R.ι) c.R.unitCol (hostRef c) (c.V * c.Vᴴ) :=
    passesCarrier_tensor c.R c.hV c.hp _ _ (c.pass true) (c.pass false)
  refine passesCarrier_of_isometry _ _ (zEmb c) (zEmb_iso c) ?_ ?_ hH
  · calc hostRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zEmb c)
        = hostRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ natZ c) *
            ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zEmb c) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, zEmb_natZ]
      _ = (natZ c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * hostRef c *
            ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ zEmb c) := by rw [hostRef_natZ]
      _ = (zEmb c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * zRef c := by
          rw [zRef_eq, ← zEmb_proj]
          simp only [← Matrix.mul_assoc]
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · calc zRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (zEmb c)ᴴ)
        = ((zEmb c)ᴴ ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * (hostRef c *
            ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ natZ c)) := by
          rw [zRef_eq, ← zEmb_proj, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.mul_assoc]
      _ = ((zEmb c)ᴴ ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * (natZ c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) *
            hostRef c := by rw [hostRef_natZ, Matrix.mul_assoc]
      _ = ((zEmb c)ᴴ ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * hostRef c := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, zEmbAdj_natZ]

end FineCut

end SymPlGH.Paper.Section15
