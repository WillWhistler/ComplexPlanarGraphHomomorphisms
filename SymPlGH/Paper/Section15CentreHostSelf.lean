module

public import SymPlGH.Paper.Section15CentreWireHostPass
public import SymPlGH.Paper.Section15HostCableCentre
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagPoint
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassCov

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the host through the centre, restricted to the centre, is the self-passage

* `FineCut.mat_cHostCable`: the native host cable is the cable of the two strand passages through the host;
* `FineCut.hostStrand_eq`: the passage of the host through the centre is the inverse host cable cut to the centre
  on its passed leg, `t = (1 ⊗ zEmbᴴ) Cᴴ (zEmb ⊗ 1)`;
* `FineCut.centreSelfLaw`: **`t (1 ⊗ φ) = (φ ⊗ 1) s`**, from the passing law of the centre projection through the
  host cable (`FineCut.cHostCable_passing_cZ`) and the self-adjointness of the native self-passage.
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

/-- **The native host cable is the cable of the two strand passages through the host.** -/
theorem mat_cHostCable : PassedCarrier.mat c.cHostCable =
    successiveCablePassage (PassedCarrier.mat (c.cPass true FineCut.hw)) (PassedCarrier.mat (c.cPass false FineCut.hw)) :=
  coord_cable (U := labCoord c true) (V := labCoord c false) (Y := hostCoord c) (strandHost c true)
    (strandHost c false)

/-- The passage of a fine strand through the host, as a matrix. -/
abbrev strandMat (p : Bool) : Matrix (FineCodeData.HostLabel S T × FineProbeLabel S T p)
    (FineProbeLabel S T p × FineCodeData.HostLabel S T) ℂ := PassedCarrier.mat (c.cPass p FineCut.hw)

/-- The native host cable as a matrix. -/
abbrev cableMat : Matrix (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T)
    (FineCodeData.HostLabel S T × FineCodeData.HostLabel S T) ℂ := PassedCarrier.mat c.cHostCable

theorem strandMat_natZ (p : Bool) : strandMat c p * ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ
    FineCut.natZ c) = (FineCut.natZ c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * strandMat c p :=
  congrArg PassedCarrier.mat (FineCut.cPass_natZ c p)

theorem zStrand_eq (p : Bool) : FineCut.zStrand c p =
    ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) * (strandMat c p)ᴴ *
      (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) := rfl

/-- **A strand passing the host, restricted to the centre on the far side, is the strand passing the centre.** -/
theorem strandMat_zEmb (p : Bool) : strandMat c p *
    ((1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ) ⊗ₖ FineCut.zEmb c) =
      (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineProbeLabel S T p) (FineProbeLabel S T p) ℂ)) * (FineCut.zStrand c p)ᴴ := by
  rw [zStrand_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, FineCut.zEmb_proj c, ← strandMat_natZ,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, natZ_zEmb]

theorem cable_zEmb : cableMat c * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
    FineCut.zEmb c) = (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
      ((FineCut.centreRest c (FineCut.centreLast c)).hostStrand)ᴴ := by
  rw [show cableMat c = successiveCablePassage (strandMat c true) (strandMat c false) from mat_cHostCable c,
    FineCentreWireRest.hostStrand, successiveCarrierPassage_adjoint]
  exact successiveCablePassage_carrierNaturality _ _ _ _ (FineCut.zEmb c) (strandMat_zEmb c true)
    (strandMat_zEmb c false)

/-- **The passage of the host through the centre is the inverse host cable cut to the centre on its passed leg.** -/
theorem hostStrand_eq : (FineCut.centreRest c (FineCut.centreLast c)).hostStrand =
    ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) *
      (cableMat c)ᴴ * (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
  have h := congrArg Matrix.conjTranspose (cable_zEmb c)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one] at h
  rw [h, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, FineCut.zEmb_iso c, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.mul_one]

theorem cable_natZ : cableMat c * (FineCut.natZ c ⊗ₖ
    (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natZ c) * cableMat c :=
  congrArg PassedCarrier.mat (FineCut.cHostCable_passing_cZ c)

theorem natZ_cableAdj : (FineCut.natZ c ⊗ₖ
    (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) * (cableMat c)ᴴ =
      (cableMat c)ᴴ * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natZ c) := by
  have h := congrArg Matrix.conjTranspose (cable_natZ c)
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    FineCut.natZ_herm c] at h
  exact h

theorem natSelf_eq : FineCut.natSelf c = (FineCut.natE c ⊗ₖ FineCut.natE c) * cableMat c *
    (FineCut.natE c ⊗ₖ FineCut.natE c) := rfl

theorem natSelf_herm : (FineCut.natSelf c)ᴴ = FineCut.natSelf c :=
  congrArg Coord.mat (FineCut.natRC c).self_adjoint

theorem zEmb_adj_natE : (FineCut.zEmb c)ᴴ * FineCut.natE c = (FineCut.zEmb c)ᴴ := by
  rw [← FineCut.natE_herm c, ← conjTranspose_mul, natE_zEmb]

/-- `t (1 ⊗ zEmb) = (zEmb ⊗ 1) s`. -/
theorem hostStrand_zEmb : (FineCut.centreRest c (FineCut.centreLast c)).hostStrand *
    ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ FineCut.zEmb c) =
      (FineCut.zEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) * FineCut.zSelf c := by
  rw [hostStrand_eq, FineCut.zSelf_eq c, ← natSelf_herm, natSelf_eq, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_kronecker, FineCut.natE_herm c]
  have l1 : ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) *
      (cableMat c)ᴴ * (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
      ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ FineCut.zEmb c) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) *
      (cableMat c)ᴴ * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) := by
    rw [Matrix.mul_assoc _ (FineCut.zEmb c ⊗ₖ _), ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [l1]
  have r1 : (FineCut.zEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) *
      (((FineCut.zEmb c)ᴴ ⊗ₖ (FineCut.zEmb c)ᴴ) * ((FineCut.natE c ⊗ₖ FineCut.natE c) * ((cableMat c)ᴴ *
        (FineCut.natE c ⊗ₖ FineCut.natE c))) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c)) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) *
        ((FineCut.natZ c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
          (cableMat c)ᴴ) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) := by
    have e1 : (FineCut.zEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) *
        ((FineCut.zEmb c)ᴴ ⊗ₖ (FineCut.zEmb c)ᴴ) * (FineCut.natE c ⊗ₖ FineCut.natE c) =
        ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (FineCut.zEmb c)ᴴ) *
          (FineCut.natZ c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        FineCut.zEmb_proj c, FineCut.natZ_natE c, zEmb_adj_natE, Matrix.mul_one, Matrix.one_mul]
    have e2 : (FineCut.natE c ⊗ₖ FineCut.natE c) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c) =
        FineCut.zEmb c ⊗ₖ FineCut.zEmb c := by
      rw [← Matrix.mul_kronecker_mul, natE_zEmb]
    calc _ = (FineCut.zEmb c ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) *
          ((FineCut.zEmb c)ᴴ ⊗ₖ (FineCut.zEmb c)ᴴ) * (FineCut.natE c ⊗ₖ FineCut.natE c) * (cableMat c)ᴴ *
          ((FineCut.natE c ⊗ₖ FineCut.natE c) * (FineCut.zEmb c ⊗ₖ FineCut.zEmb c)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, e2]; simp only [Matrix.mul_assoc]
  rw [r1, natZ_cableAdj]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, natZ_zEmb]

/-- **The passage of the host through the centre, restricted to the centre, is the self-passage of the centre.** -/
theorem centreSelfLaw : CentreSelfLaw c := by
  show (FineCut.centreRest c (FineCut.centreLast c)).hostStrand *
      ((1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ) ⊗ₖ (embScale c • FineCut.zEmb c)) =
    ((embScale c • FineCut.zEmb c) ⊗ₖ (1 : Matrix (Fin (FineCut.zDim c)) (Fin (FineCut.zDim c)) ℂ)) * FineCut.zSelf c
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, hostStrand_zEmb]

theorem strandMat_unitary (p : Bool) : (strandMat c p)ᴴ * strandMat c p = 1 ∧ strandMat c p * (strandMat c p)ᴴ = 1 :=
  ⟨congrArg PassedCarrier.mat (FineCut.cPass_unitary c p).2, congrArg PassedCarrier.mat (FineCut.cPass_unitary c p).1⟩

theorem cable_unitary : (cableMat c)ᴴ * cableMat c = 1 ∧ cableMat c * (cableMat c)ᴴ = 1 := by
  rw [show cableMat c = successiveCablePassage (strandMat c true) (strandMat c false) from mat_cHostCable c]
  exact ⟨(successiveCablePassage_unitary _ _ (strandMat_unitary c true).1 (strandMat_unitary c true).2
      (strandMat_unitary c false).1 (strandMat_unitary c false).2).1,
    (successiveCablePassage_unitary _ _ (strandMat_unitary c true).1 (strandMat_unitary c true).2
      (strandMat_unitary c false).1 (strandMat_unitary c false).2).2⟩

/-- The host cable is natural for the centre projection on its passed leg. -/
theorem cable_natZ_passed : cableMat c * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
    FineCut.natZ c) = (FineCut.natZ c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
      cableMat c := by
  rw [show cableMat c = successiveCablePassage (strandMat c true) (strandMat c false) from mat_cHostCable c]
  exact successiveCablePassage_carrierNaturality _ _ _ _ (FineCut.natZ c) (strandMat_natZ c true)
    (strandMat_natZ c false)

/-- The host cable is natural for the vacuum projection on its passing leg. -/
theorem cable_natE : cableMat c * (FineCut.natE c ⊗ₖ
    (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natE c) * cableMat c := by
  have h := congrArg PassedCarrier.mat c.cHostCable_passing_cVacE
  exact h

/-- **The vacuum of the host has trivial monodromy with the host**, on the matrices: `C C (1 ⊗ P₀) = 1 ⊗ P₀`. -/
theorem cable_vac_monodromy : cableMat c * cableMat c * ((1 : Matrix (FineCodeData.HostLabel S T)
    (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natE c) =
      (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natE c := by
  have hn := c.vacuum.vac_monodromy
  have h1 := (c.opens_vacE.whiskerLeft c.strands.hostObj).comp (c.opens_hostCable.comp c.opens_hostCable)
  have h2 := c.opens_vacE.whiskerLeft c.strands.hostObj
  exact congrArg PassedCarrier.mat (Opens.eq c.r_pos h1 h2 hn)

/-- **The host cable is symmetric on the vacuum of its passing leg**: `C (P₀ ⊗ 1) = Cᴴ (P₀ ⊗ 1)`. -/
theorem cable_symm_vac : cableMat c * (FineCut.natE c ⊗ₖ
    (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
      (cableMat c)ᴴ * (FineCut.natE c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
  obtain ⟨u, u'⟩ := cable_unitary c
  have hE : (cableMat c)ᴴ * (((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
      FineCut.natE c) * cableMat c) =
      FineCut.natE c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) := by
    rw [← cable_natE, ← Matrix.mul_assoc, u, Matrix.one_mul]
  have hX : (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natE c =
      (cableMat c)ᴴ * ((cableMat c)ᴴ * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
        FineCut.natE c)) := by
    conv_rhs => rw [← cable_vac_monodromy]
    rw [Matrix.mul_assoc (cableMat c), ← Matrix.mul_assoc (cableMat c)ᴴ (cableMat c), u, Matrix.one_mul,
      ← Matrix.mul_assoc, u, Matrix.one_mul]
  calc cableMat c * (FineCut.natE c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ))
      = ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natE c) * cableMat c :=
        cable_natE c
    _ = (cableMat c)ᴴ * ((cableMat c)ᴴ * ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
          FineCut.natE c)) * cableMat c := by rw [← hX]
    _ = (cableMat c)ᴴ * ((cableMat c)ᴴ * (((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ
          FineCut.natE c) * cableMat c)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE]

/-- **The host cable carries the passage of the host through the centre along the embedding of the centre.** -/
theorem cable_zEmb_pass : cableMat c * (FineCut.zEmb c ⊗ₖ
    (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.zEmb c) *
        (FineCut.centreRest c (FineCut.centreLast c)).hostStrand := by
  have hE : FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) =
      (FineCut.natE c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, natE_zEmb, Matrix.one_mul]
  have hZ : FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) =
      (FineCut.natZ c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, natZ_zEmb, Matrix.one_mul]
  have hadj : ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.natZ c) *
      (cableMat c)ᴴ = (cableMat c)ᴴ * (FineCut.natZ c ⊗ₖ
        (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
    have h := congrArg Matrix.conjTranspose (cable_natZ_passed c)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      FineCut.natZ_herm c] at h
    exact h
  rw [hostStrand_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    FineCut.zEmb_proj c, hadj, Matrix.mul_assoc, ← hZ, hE, ← Matrix.mul_assoc, cable_symm_vac, Matrix.mul_assoc,
    ← hE]

/-- **The host cable law at the centre wire of a component.** -/
theorem centreCableLaw : CentreCableLaw c := by
  show cableMat c * ((embScale c • FineCut.zEmb c) ⊗ₖ
      (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
    ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (embScale c • FineCut.zEmb c)) *
      (FineCut.centreRest c (FineCut.centreLast c)).hostStrand
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, cable_zEmb_pass]

/-- **The matrix form of a state carried by a passage from its first leg to its second**: for a passage `C` of `H`
through `H` (an arrow `H ⊗ H → H ⊗ H`) and a column `x`, `λ⁻¹ (x ⊗ 1) C = ρ⁻¹ (1 ⊗ x)` is the matrix passage law
`C (x ⊗ 1) = (1 ⊗ x) u`. -/
theorem carry_iff_passNatural {Y : Type} [Fintype Y] [DecidableEq Y] (C : Matrix (Y × Y) (Y × Y) ℂ)
    (x : Matrix Y Unit ℂ) :
    C * (x ⊗ₖ (1 : Matrix Y Y ℂ)) * Coord.permMatrix (Equiv.punitProd Y).symm =
        ((1 : Matrix Y Y ℂ) ⊗ₖ x) * Coord.permMatrix (Equiv.prodPUnit Y).symm ↔
      MatrixPassNatural unitCarrierPassage C x := by
  have hu : Coord.permMatrix (Equiv.prodPUnit Y).symm * Coord.permMatrix (Equiv.punitProd Y) =
      unitCarrierPassage (H := Y) := coord_unitPassage ⟨Y⟩
  unfold MatrixPassNatural
  constructor
  · intro h
    calc C * (x ⊗ₖ (1 : Matrix Y Y ℂ)) = C * (x ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (Coord.permMatrix (Equiv.punitProd Y).symm * Coord.permMatrix (Equiv.punitProd Y)) := by
          rw [Coord.permMatrix_symm_mul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, hu]
  · intro h
    rw [h, ← hu, Matrix.mul_assoc, Matrix.mul_assoc, Coord.permMatrix_mul_symm, Matrix.mul_one]

/-- **15.summandpass on the carriers is the matrix passage law of the host cable**: a state of the host carried by
the native host cable from its first leg to its second, `λ⁻¹ (x ⊗ 1) c = ρ⁻¹ (1 ⊗ x)`, is exactly the matrix law
`MatrixPassNatural unitCarrierPassage (mat c) (mat x)`. -/
theorem summandpass_iff (x : 𝟙_ (PassedCarrier c.R c.hV c.hp) ⟶ c.cHost) :
    (λ_ c.cHost).inv ≫ (x ▷ c.cHost) ≫ c.cHostCable = (ρ_ c.cHost).inv ≫ (c.cHost ◁ x) ↔
      MatrixPassNatural unitCarrierPassage (cableMat c)
        (PassedCarrier.mat x : Matrix (FineCodeData.HostLabel S T) Unit ℂ) := by
  refine Iff.trans ?_ (carry_iff_passNatural (cableMat c)
    (PassedCarrier.mat x : Matrix (FineCodeData.HostLabel S T) Unit ℂ))
  exact ⟨fun h => congrArg PassedCarrier.mat h, fun h => PassedCarrier.mat_injective h⟩

theorem cableAdj_zEmb_pass : (cableMat c)ᴴ * (FineCut.zEmb c ⊗ₖ
    (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
      ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ FineCut.zEmb c) *
        (FineCut.centreRest c (FineCut.centreLast c)).hostStrand := by
  have hE : FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) =
      (FineCut.natE c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) *
        (FineCut.zEmb c ⊗ₖ (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, natE_zEmb, Matrix.one_mul]
  rw [← cable_zEmb_pass, hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cable_symm_vac]

theorem cableAdj_law : MatrixPassNatural (FineCut.centreRest c (FineCut.centreLast c)).hostStrand (cableMat c)ᴴ
    (FineCut.centreHostEmb c) := by
  show (cableMat c)ᴴ * ((embScale c • FineCut.zEmb c) ⊗ₖ
      (1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ)) =
    ((1 : Matrix (FineCodeData.HostLabel S T) (FineCodeData.HostLabel S T) ℂ) ⊗ₖ (embScale c • FineCut.zEmb c)) *
      (FineCut.centreRest c (FineCut.centreLast c)).hostStrand
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, cableAdj_zEmb_pass]

/-- **The embedding of the native centre into the host of the centre wire of a component.** -/
def centreHostEmbeddingOf : (FineCut.centreWire c).towerData.HostEmbedding :=
  centreHostEmbedding c (centreSelfLaw c)

/-- **The relations of the numbered centre at the centre wire of a component**, from the relations of the equality
elements at the centre-refined reference and one copy further. -/
def centreWireRelationsOf
    (R₀ : CentreTowerData.StageRelations (FineCut.centreWire c).towerData (FineCut.centreWire c).centreRef)
    (R₁ : CentreTowerData.StageRelations (FineCut.centreWire c).towerData
      ((FineCut.centreWire c).towerData.stage ((FineCut.centreWire c).z + 1))) :
    CentreWireRelations (FineCut.centreWire c) :=
  centreWireRelationsOfSelf c (centreSelfLaw c) R₀ R₁

/-- **15.summandpass at the centre wire of a component**: the summand column of every copy is carried literally by
the host passing the centre-refined reference and the native host cable. -/
theorem centre_summandpass (i : Fin (FineCut.centreWire c).z) :
    MatrixPassNatural unitCarrierPassage
      (successiveCablePassage ((FineCut.centreWire c).centreRef.c none) (PassedCarrier.mat c.cHostCable))
      ((FineCut.centreWire c).summandCol i) :=
  centre_hpass c (centreSelfLaw c) (centreCableLaw c) i

/-- The orientation of the passed leg: the summand column of every copy is also carried literally by the host
passing the centre-refined reference and the inverse host cable. -/
theorem centre_summandpass_inv (i : Fin (FineCut.centreWire c).z) :
    MatrixPassNatural unitCarrierPassage
      (successiveCablePassage ((FineCut.centreWire c).centreRef.c none) (cableMat c)ᴴ)
      ((FineCut.centreWire c).summandCol i) := by
  exact (centreHostEmbeddingOf c).summand_hostPass (cableMat c)ᴴ (cableAdj_law c) _ i

end FineCut

end SymPlGH.Paper.Section15
