module

public import SymPlGH.Hardness.Ordinary.ChartInterface
public import SymPlGH.Structure.Rectangular.JointInsertion
public import SymPlGH.Structure.Rectangular.BinaryColumnSums
public import SymPlGH.Structure.Rectangular.QuotientInvertible
public import SymPlGH.Structure.Cross.OrdinaryTranslation

/-!
# Pumps on classes are singular

Corollary 31.5 (pumps in the even closure are singular), as used in Section 34 (with Theorem 34.5):
`h = 1` would give rank `q` for an even pump, which Corollary 31.5 excludes.

`classActualPump_not_isUnit`: at a nonhard lift with normalized diagonal, a
class actual pump is not invertible. The argument of
`res_not_isUnit_of_pump`, at the class matrix of an even binary of the
library: an invertible class matrix lies with all its powers on finitely
many lines (`evenMonoid_finite_lines`, with binary torsion from the closed
inputs of Theorem 30.1), so a power is scalar, and then the nonzero eigenvalues of the
pump agree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

/-- **Class actual pumps are singular.** -/
theorem classActualPump_not_isUnit (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActualPump P L X) : ¬ IsUnit X := by
  intro hunitX
  have tors := binaryTorsion_of L Structure.Rectangular.scalarInsertion
    Structure.Rectangular.p96Binary p97 SymPlGH.Assembly.gridStructure nh
  have hZ := evenInFlat_of_torsion (L := L) tors
  obtain ⟨F, hF⟩ := evenMonoid_finite_lines hdiag hZ
  obtain ⟨hpump, T, hT, c, hc, hTX⟩ := hX
  -- the class matrix is invertible
  have hdetX : X.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det X).mp hunitX |>.ne_zero
  have hunitR : IsUnit (res P L T) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have e1 : P.field.complexEmbedding (res P L T).det =
        ((res P L T).map P.field.complexEmbedding).det := RingHom.map_det _ _
    have hX' : (X.map Complex.ofRealHom).det = (X.det : ℂ) := (RingHom.map_det Complex.ofRealHom X).symm
    rw [hTX, Matrix.det_smul, hX', h0, map_zero] at e1
    have this := e1.symm
    have : c ^ Fintype.card (Fin L.order) * (X.det : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hc) (by exact_mod_cast hdetX)
    contradiction
  have ht0 : (L.rowSize : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have hpow : ∀ k : ℕ, ∃ G ∈ F, res P L T ^ (k + 1) ∈ scalarLine G := by
    intro k
    apply hF
    · refine ⟨T ^ (k + 1), pow_mem_lib hT k, ((L.rowSize : P.field.K) ^ k)⁻¹, ?_⟩
      rw [res_pow hT k, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht0), one_smul]
    · exact hunitR.pow _
  obtain ⟨m, hm, d, hd⟩ := exists_pow_eq_smul_one hunitR F hpow
  have hres : res P L T ^ (m + 1) = d • res P L T := by
    rw [pow_succ, hd, Matrix.smul_mul, Matrix.one_mul]
  obtain ⟨-, psd, i, j, hi, hj, hij⟩ := hpump
  have h1 : ((res P L T).map P.field.complexEmbedding) ^ (m + 1) =
      P.field.complexEmbedding d • (res P L T).map P.field.complexEmbedding := by
    rw [← Matrix.map_pow, hres]
    ext a b
    simp
  rw [hTX, smul_pow] at h1
  have hcm : c ^ (m + 1) ≠ 0 := pow_ne_zero _ hc
  have hNe : (X.map Complex.ofRealHom) ^ (m + 1) =
      (P.field.complexEmbedding d / c ^ m) • X.map Complex.ofRealHom := by
    calc (X.map Complex.ofRealHom) ^ (m + 1)
        = (c ^ (m + 1))⁻¹ • (c ^ (m + 1) • (X.map Complex.ofRealHom) ^ (m + 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hcm, one_smul]
      _ = (c ^ (m + 1))⁻¹ • (P.field.complexEmbedding d • c • X.map Complex.ofRealHom) := by
          rw [h1]
      _ = _ := by
          rw [smul_smul, smul_smul]
          first | refine congrArg (fun t => t • _) ?_ | congr 1
          field_simp
          ring
  have ei := eigen_pow_of_pow_succ psd.isHermitian hNe i hi.ne'
  have ej := eigen_pow_of_pow_succ psd.isHermitian hNe j hj.ne'
  have e' : (psd.isHermitian.eigenvalues i) ^ m = (psd.isHermitian.eigenvalues j) ^ m := by
    exact_mod_cast ei.trans ej.symm
  exact hij ((pow_left_inj₀ hi.le hj.le hm.ne').mp e')

/-- A class actual pump has rank less than the order. -/
theorem classActualPump_rank_lt (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : ClassActualPump P L X) : X.rank < L.order := by
  have hle := X.rank_le_card_width
  rw [Fintype.card_fin] at hle
  refine lt_of_le_of_ne hle fun heq => classActualPump_not_isUnit hdiag nh hX ?_
  rw [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card, heq,
    Fintype.card_fin]

end SymPlGH.Hardness.Ordinary
