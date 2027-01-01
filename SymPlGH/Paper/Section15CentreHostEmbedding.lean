module

public import SymPlGH.Paper.Section15CentreTowerAt
public import SymPlGH.Paper.Section15CentreWireMarks
public import SymPlGH.Paper.Section15CentreRefPasses
public import SymPlGH.Evaluation.Odd.Record.FineCutLetterBend
public import SymPlGH.Evaluation.Odd.Structure.RangeCentreClosed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The embedding of the native centre into the host

The multiplicative embedding `φ = k √d_B · zEmb` of the native centre of a component of the fine opening into the
host `(Lab × Lab, d.hostProductMat, η ⊗ η)`:

* `FineCut.mat_cHostMul`, `FineCut.mat_cHostUnit`: the host product and unit on the carriers are the fine host
  product and the tensor of the columns of ones;
* `FineCut.host_closed`: the range of the vacuum projection is closed under the host product;
* `FineCut.centre_closed`: the range of the native centre projection is closed under the vacuum product;
* `FineCut.host_zEmb`: so the host product of two points of the centre is `(k √d_B)⁻¹` times their product;
* `FineCut.centreHostEmb_mul`, `centreHostEmb_unit`, `centreHostEmb_iso`: `φ` is multiplicative and unital, and
  `φᴴ φ = |k √d_B|²`.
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

attribute [local instance] StrandComponent.positionGroup

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

theorem mat_cHostUnit : PassedCarrier.mat c.cHostUnit = FineCodeData.hostLabelUnit (S := S) (T := T) := by
  have hm : PassedCarrier.mat c.cHostUnit = ((onesCol (FineProbeLabel S T true)) ⊗ₖ
      (onesCol (FineProbeLabel S T false))) * Coord.permMatrix (Equiv.punitProd Unit).symm := rfl
  rw [hm, Coord.mul_permMatrix]
  ext ⟨a, b⟩ u
  simp [onesCol, columnTensor_apply, Matrix.kroneckerMap_apply]

theorem mat_cHostMul : PassedCarrier.mat c.cHostMul = d.hostProductMat := by
  have e : PassedCarrier.mat c.cHostMul = ((coordinateCopy (C := FineProbeLabel S T true))ᴴ ⊗ₖ
      (coordinateCopy (C := FineProbeLabel S T false))ᴴ) * twistMid (d.exch false true) := by
    rw [← c.cTwist_mat]; rfl
  rw [e]
  ext ⟨a, b⟩ ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩
  rw [FineCodeData.hostProductMat_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, FineCodeData.copyAdj_apply, twistMid,
    Matrix.submatrix_apply, twistRegroupR, twistRegroupH, Equiv.coe_fn_mk, Matrix.one_apply]
  simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h1 : a = a₁ <;> by_cases h2 : b = b₂ <;> simp [h1, h2]

/-- The scale `k √d_B` of the embedding of the centre into the host. -/
abbrev embScale : ℂ := (c.vacuum.k : ℂ) * ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ)

theorem k_ne_zero : (c.vacuum.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one c.vacuum.k_mul

theorem sqrt_dB_ne_zero : ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < (FineCut.vacBlocks c).dB := by
    rw [← FineCut.vacuum_dB_eq c]; exact c.vacuum.V.dB_pos
  exact_mod_cast (Real.sqrt_pos.mpr h).ne'

theorem embScale_ne_zero : embScale c ≠ 0 := mul_ne_zero (k_ne_zero c) (sqrt_dB_ne_zero c)

theorem natUnit_eq : FineCut.natUnit c = c.vacuum.k' • FineCodeData.hostLabelUnit (S := S) (T := T) := by
  rw [← mat_cHostUnit c]
  rfl

theorem natMul_eq : FineCut.natMul c =
    (c.vacuum.k : ℂ) • (FineCut.natE c * d.hostProductMat * (FineCut.natE c ⊗ₖ FineCut.natE c)) := by
  rw [← mat_cHostMul c]
  rfl

/-- **The range of the vacuum projection is closed under the host product.** -/
theorem host_closed : FineCut.natE c * d.hostProductMat * (FineCut.natE c ⊗ₖ FineCut.natE c) =
    d.hostProductMat * (FineCut.natE c ⊗ₖ FineCut.natE c) := by
  have hv := c.vacuum.vac_mul_proj 0
  rw [← c.vacuum.e_proj_zero] at hv
  have h1 := (c.opens_vacE.tensor c.opens_vacE).comp (c.opens_hostMul.comp c.opens_vacE)
  have h2 := (c.opens_vacE.tensor c.opens_vacE).comp c.opens_hostMul
  have hh := congrArg PassedCarrier.mat (Opens.eq c.r_pos h1 h2 hv)
  have e1 : PassedCarrier.mat ((c.cVacE ⊗ₘ c.cVacE) ≫ c.cHostMul ≫ c.cVacE) =
      FineCut.natE c * d.hostProductMat * (FineCut.natE c ⊗ₖ FineCut.natE c) := by
    rw [← mat_cHostMul c]; rfl
  have e2 : PassedCarrier.mat ((c.cVacE ⊗ₘ c.cVacE) ≫ c.cHostMul) =
      d.hostProductMat * (FineCut.natE c ⊗ₖ FineCut.natE c) := by
    rw [← mat_cHostMul c]; rfl
  rw [← e1, ← e2]
  exact hh

/-- **The range of the native centre projection is closed under the vacuum product.** -/
theorem centre_closed : FineCut.natZ c * FineCut.natMul c * (FineCut.natZ c ⊗ₖ FineCut.natZ c) =
    FineCut.natMul c * (FineCut.natZ c ⊗ₖ FineCut.natZ c) :=
  congrArg Coord.mat (FineCut.natRC c).toRangePassage.tensor_sepMorW_mul

theorem natZ_zEmb : FineCut.natZ c * FineCut.zEmb c = FineCut.zEmb c := by
  rw [← FineCut.zEmb_proj c, Matrix.mul_assoc, FineCut.zEmb_iso c, Matrix.mul_one]

theorem natE_zEmb : FineCut.natE c * FineCut.zEmb c = FineCut.zEmb c := by
  rw [← natZ_zEmb c, ← Matrix.mul_assoc, FineCut.natE_natZ c]

theorem natMul_zEmb : FineCut.natMul c * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) =
    (c.vacuum.k : ℂ) • (d.hostProductMat * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c)) := by
  have hE : (FineCut.natE c ⊗ₖ FineCut.natE c) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) =
      FineCut.zEmb c ⊗ₖ FineCut.zEmb c := by
    rw [← Matrix.mul_kronecker_mul, natE_zEmb]
  have hA : ∀ M : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
      (Fin (FineCut.zDim c) × Fin (FineCut.zDim c)) ℂ,
      FineCut.natE c * d.hostProductMat * (FineCut.natE c ⊗ₖ FineCut.natE c) * M =
        d.hostProductMat * ((FineCut.natE c ⊗ₖ FineCut.natE c) * M) := fun M => by
    rw [host_closed c, Matrix.mul_assoc]
  rw [natMul_eq, Matrix.smul_mul, hA, hE]

theorem zEmb_zMul : FineCut.zEmb c * FineCut.zMul c =
    ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ) • (FineCut.natMul c * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c)) := by
  have hZ : (FineCut.natZ c ⊗ₖ FineCut.natZ c) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) =
      FineCut.zEmb c ⊗ₖ FineCut.zEmb c := by
    rw [← Matrix.mul_kronecker_mul, natZ_zEmb]
  rw [FineCut.zMul_eq c, Matrix.mul_smul]
  congr 1
  calc FineCut.zEmb c * ((FineCut.zEmb c)ᴴ * FineCut.natMul c * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c))
      = FineCut.natZ c * (FineCut.natMul c * ((FineCut.natZ c ⊗ₖ FineCut.natZ c) *
          (FineCut.zEmb c ⊗ₖ FineCut.zEmb c))) := by
        rw [hZ, ← FineCut.zEmb_proj c]; simp only [Matrix.mul_assoc]
    _ = FineCut.natMul c * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) := by
        rw [show FineCut.natZ c * (FineCut.natMul c * ((FineCut.natZ c ⊗ₖ FineCut.natZ c) *
            (FineCut.zEmb c ⊗ₖ FineCut.zEmb c))) = FineCut.natZ c * FineCut.natMul c *
            (FineCut.natZ c ⊗ₖ FineCut.natZ c) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) by
          simp only [Matrix.mul_assoc], centre_closed c, Matrix.mul_assoc, hZ]

/-- **The host product of two points of the centre** is `(k √d_B)⁻¹` times their product in the centre. -/
theorem host_zEmb : d.hostProductMat * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) =
    (embScale c)⁻¹ • (FineCut.zEmb c * FineCut.zMul c) := by
  rw [zEmb_zMul, natMul_zEmb, smul_smul, smul_smul, embScale]
  rw [show ((c.vacuum.k : ℂ) * ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ))⁻¹ *
      ((Real.sqrt (FineCut.vacBlocks c).dB : ℝ) : ℂ) * (c.vacuum.k : ℂ) = 1 by
    field_simp [k_ne_zero c, sqrt_dB_ne_zero c], one_smul]

/-- **The embedding of the centre into the host is multiplicative.** -/
theorem centreHostEmb_mul : d.hostProductMat * (FineCut.centreHostEmb c ⊗ₖ FineCut.centreHostEmb c) =
    FineCut.centreHostEmb c * FineCut.zMul c := by
  show d.hostProductMat * ((embScale c • FineCut.zEmb c) ⊗ₖ (embScale c • FineCut.zEmb c)) =
    (embScale c • FineCut.zEmb c) * FineCut.zMul c
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul, host_zEmb, smul_smul,
    Matrix.smul_mul]
  congr 1
  field_simp [embScale_ne_zero c]

/-- **The embedding of the centre into the host is unital.** -/
theorem centreHostEmb_unit :
    FineCut.centreHostEmb c * FineCut.zUnit c = FineCodeData.hostLabelUnit (S := S) (T := T) := by
  show (embScale c • FineCut.zEmb c) * FineCut.zUnit c = _
  rw [FineCut.zUnit_eq c, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, FineCut.zEmb_proj c,
    FineCut.natUnit_natZ c, natUnit_eq, smul_smul]
  have hk := c.vacuum.k_mul
  refine (congrArg (· • FineCodeData.hostLabelUnit (S := S) (T := T)) ?_).trans (one_smul ℂ _)
  simp only [embScale]
  field_simp [sqrt_dB_ne_zero c]
  linear_combination hk

/-- `φᴴ φ = |k √d_B|²`. -/
theorem centreHostEmb_iso : (FineCut.centreHostEmb c)ᴴ * FineCut.centreHostEmb c =
    (star (embScale c) * embScale c) • (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) := by
  show (embScale c • FineCut.zEmb c)ᴴ * (embScale c • FineCut.zEmb c) = _
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, FineCut.zEmb_iso c, smul_smul]

/-- **The host algebra is in the standard form.** -/
theorem host_std (a : Matrix (FineCodeData.HostLabel S T) Unit ℂ) :
    ((FineCodeData.hostLabelUnit (S := S) (T := T))ᴴ * a) () () = (frobeniusLeftAction d.hostProductMat a).trace :=
  frobeniusUnitValue_eq_leftTrace d.labelHost_laws Matrix.conjTranspose_one (Matrix.one_mul _)
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
    (Matrix.one_mul _) (by
      rw [columnTensor_unitNormSq, onesCol_unitNormSq, onesCol_unitNormSq, Matrix.trace_one, Fintype.card_prod,
        Nat.cast_mul]) a (Matrix.one_mul _)

theorem hostRef_centreHostEmb : hostRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ FineCut.centreHostEmb c) =
    (FineCut.centreHostEmb c ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * zRef c := by
  show hostRef c * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ (embScale c • FineCut.zEmb c)) =
    ((embScale c • FineCut.zEmb c) ⊗ₖ (1 : Matrix (Fin c.k) (Fin c.k) ℂ)) * zRef c
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, hostRef_zEmb]

/-- **The embedding of the native centre into the host of a centre wire**, given the passage of the centre through
the fine reference (`zRef`) and the passage of the host through the centre restricted to the centre. -/
def hostEmbedding (P : FineCentreWireRest c) (href : P.ref = zRef c)
    (hself : P.hostStrand * ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ
        FineCut.centreHostEmb c) =
      (FineCut.centreHostEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) * FineCut.zSelf c) :
    (FineCut.centreWireOf c P).towerData.HostEmbedding where
  κ := star (embScale c) * embScale c
  ref := by
    have h := hostRef_centreHostEmb c
    rw [← href] at h
    exact h
  self := hself
  mul := centreHostEmb_mul c
  unit := centreHostEmb_unit c
  iso := centreHostEmb_iso c
  stdH := host_std

/-- **The relations of the numbered centre at the centre wire of a component**. -/
def wireRelations (P : FineCentreWireRest c) (href : P.ref = zRef c)
    (hself : P.hostStrand * ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ
        FineCut.centreHostEmb c) =
      (FineCut.centreHostEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) * FineCut.zSelf c)
    (R₀ : CentreTowerData.StageRelations (FineCut.centreWireOf c P).towerData (FineCut.centreWireOf c P).centreRef)
    (R₁ : CentreTowerData.StageRelations (FineCut.centreWireOf c P).towerData
      ((FineCut.centreWireOf c P).towerData.stage ((FineCut.centreWireOf c P).z + 1))) :
    CentreWireRelations (FineCut.centreWireOf c P) :=
  (FineCut.centreWireOf c P).wireRelations (hostEmbedding c P href hself) R₀ R₁

end FineCut

end SymPlGH.Paper.Section15
