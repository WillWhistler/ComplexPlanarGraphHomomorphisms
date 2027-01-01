module

public import SymPlGH.Paper.Section15CentreCorner
public import SymPlGH.Paper.Section15CentreRefinement
public import SymPlGH.Paper.Section15CentreMarks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Central projections of the tower act centrally on the marks (Lemma 15.17(b), step 15.p.4)

At a stage of the tower, a central projection `Q` of the reference that the host letter passes acts on the algebra of
the marks (the stage opened by the host) as `Q ⊗ 1`, both as the left and as the right multiplication by its value at
the unit (`CentreStage.markMul_leftAction_kron`, `CentreStage.markMul_frobRight_kron`), so it commutes with every left
multiplication of the marks (`CentreStage.kron_comm_markLeft`).

At the corner `V'` of the numbered centre-refined reference of a component, the range projection `Q = U Uᴴ` of
`U = ι V'` is such a projection (`FineCut.CentreCorner.towerProj_central`, `towerProj_passes_host`), which gives the two
hypotheses of `CentreWireRelations.mark_product` (`FineCut.CentreCorner.towerProj_markLeft`,
`FineCut.CentreCorner.towerProj_comm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker

namespace CentreStage

variable {D : CentreTowerData} {n : ℕ} (A : CentreStage D n) {Q : Matrix A.X A.X ℂ}

theorem markUnit_kron (Q : Matrix A.X A.X ℂ) :
    (Q ⊗ₖ (1 : Matrix D.H D.H ℂ)) * A.markUnit = columnTensor (Q * A.η) (D.ℓ₀ D.host).v := by
  unfold markUnit
  rw [kronecker_mul_columnTensor, Matrix.one_mul]

/-- **A projection of the regular algebra acts on the marks as the left multiplication by its value.** -/
theorem markMul_leftAction_kron (hQ : Q ∈ regularAlg A.m A.laws) :
    frobeniusLeftAction A.markMul ((Q ⊗ₖ (1 : Matrix D.H D.H ℂ)) * A.markUnit) = Q ⊗ₖ (1 : Matrix D.H D.H ℂ) := by
  rw [markUnit_kron]
  change frobeniusLeftAction (openedMul A.m (A.letter D.host).cᴴ (A.letter D.host).μ)
    (columnTensor (Q * A.η) (A.letter D.host).v) = _
  rw [(A.letter D.host).opened_leftAction_columnTensor, PassedAlgebra.leftAction_of_mem hQ]
  rfl

/-- **A projection passed by the host acts on the marks as the right multiplication by its value.** -/
theorem markMul_frobRight_kron (hpass : PassesCarrier A.m A.η (A.c D.host) Q) :
    frobRight A.markMul ((Q ⊗ₖ (1 : Matrix D.H D.H ℂ)) * A.markUnit) = Q ⊗ₖ (1 : Matrix D.H D.H ℂ) := by
  rw [markUnit_kron]
  change frobRight (openedMul A.m (A.letter D.host).cᴴ (A.letter D.host).μ)
    (columnTensor (Q * A.η) (A.letter D.host).v) = _
  rw [(A.letter D.host).opened_frobRight_columnTensor, ← hpass]
  exact (openedRight_eq_rightActM (A.letter D.host).cu (A.letter D.host).cu' (A.letter D.host).passMul_apply Q).symm

/-- **A central projection passed by the host commutes with every left multiplication of the marks.** -/
theorem kron_comm_markLeft (hpass : PassesCarrier A.m A.η (A.c D.host) Q)
    (x : Matrix (A.X × D.H) Unit ℂ) :
    (Q ⊗ₖ (1 : Matrix D.H D.H ℂ)) * frobeniusLeftAction A.markMul x =
      frobeniusLeftAction A.markMul x * (Q ⊗ₖ (1 : Matrix D.H D.H ℂ)) := by
  rw [← A.markMul_frobRight_kron hpass]
  exact (leftAction_mul_frobRight A.markMul_laws _ _).symm

end CentreStage

section Back

variable {Xg : Type} [Fintype Xg] [DecidableEq Xg] {k' : ℕ} {ι : Matrix Xg (Fin k') ℂ}
  (iso : ιᴴ * ι = 1) (iso' : ι * ιᴴ = 1) {m : Matrix Xg (Xg × Xg) ℂ} {η : Matrix Xg Unit ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

include iso iso' in
/-- A projection whose conjugate passes a numbered letter passes the letter. -/
theorem passesCarrier_of_numbered {c : Matrix (Y × Xg) (Xg × Y) ℂ} {p : Matrix Xg Xg ℂ}
    (h : PassesCarrier (numberedMul ι m) (numberedUnit ι η) (numberedPass ι c) (ιᴴ * p * ι)) :
    PassesCarrier m η c p := by
  unfold PassesCarrier at h ⊢
  rw [openedRight_numbered iso iso'] at h
  have e : openedRight m η c p = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
      openedRight m η c p * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, iso', Matrix.one_mul, one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, iso', Matrix.one_mul, one_kronecker_one, Matrix.mul_one]
  rw [e, h, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso', Matrix.one_mul, Matrix.mul_assoc, iso', Matrix.mul_one]

end Back

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

/-- The corner read in the coordinates of the centre-refined reference: `U = ι V'`. -/
abbrev towerCorner : Matrix (FineCut.centreWire c).centreRef.X (Fin K.r') ℂ :=
  (FineCut.centreWire c).refNumbering * K.V'

/-- The range projection of the corner in the coordinates of the centre-refined reference. -/
abbrev towerProj : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ :=
  K.towerCorner * K.towerCornerᴴ

theorem towerCorner_iso : K.towerCornerᴴ * K.towerCorner = 1 := by
  unfold towerCorner
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (FineCut.centreWire c).refNumbering,
    finNumbering_iso, Matrix.one_mul, K.hV.iso]

theorem towerProj_eq : K.towerProj = (FineCut.centreWire c).refNumbering * (K.V' * K.V'ᴴ) *
    (FineCut.centreWire c).refNumberingᴴ := by
  unfold towerProj towerCorner
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem towerProj_conj : (FineCut.centreWire c).refNumberingᴴ * K.towerProj * (FineCut.centreWire c).refNumbering =
    K.V' * K.V'ᴴ := by
  rw [towerProj_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, finNumbering_iso, Matrix.one_mul, Matrix.mul_assoc,
    finNumbering_iso, Matrix.mul_one]

theorem towerProj_mem : K.towerProj ∈ regularAlg (FineCut.centreWire c).centreRef.m
    (FineCut.centreWire c).centreRef.laws := by
  rw [towerProj_eq]
  exact regularAlg_of_numbered (laws := (FineCut.centreWire c).centreRef.laws) finNumbering_iso finNumbering_iso'
    K.passing.mem

theorem towerProj_central (T : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ)
    (hT : T ∈ regularAlg (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.laws) :
    K.towerProj * T = T * K.towerProj := by
  have hT' := numbered_mem_regularAlg (laws := (FineCut.centreWire c).centreRef.laws) finNumbering_iso
    finNumbering_iso' hT
  have hc := K.passing.central _ hT'
  have ι' := finNumbering_iso' (X := (FineCut.centreWire c).centreRef.X)
  rw [towerProj_eq]
  calc (FineCut.centreWire c).refNumbering * (K.V' * K.V'ᴴ) * (FineCut.centreWire c).refNumberingᴴ * T
      = (FineCut.centreWire c).refNumbering * (K.V' * K.V'ᴴ * ((FineCut.centreWire c).refNumberingᴴ * T *
          (FineCut.centreWire c).refNumbering)) * (FineCut.centreWire c).refNumberingᴴ := by
        simp only [Matrix.mul_assoc]; rw [ι', Matrix.mul_one]
    _ = (FineCut.centreWire c).refNumbering * (((FineCut.centreWire c).refNumberingᴴ * T *
          (FineCut.centreWire c).refNumbering) * (K.V' * K.V'ᴴ)) * (FineCut.centreWire c).refNumberingᴴ := by
        rw [hc]
    _ = T * ((FineCut.centreWire c).refNumbering * (K.V' * K.V'ᴴ) * (FineCut.centreWire c).refNumberingᴴ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (FineCut.centreWire c).refNumbering, ι', Matrix.one_mul]

theorem towerProj_passes_strand (p : Bool) :
    PassesCarrier (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.η
      ((FineCut.centreWire c).centreRef.c (some p)) K.towerProj := by
  refine passesCarrier_of_numbered finNumbering_iso finNumbering_iso' ?_
  rw [towerProj_conj]
  exact K.passing.pass p

theorem towerProj_frobRight : frobRight (FineCut.centreWire c).centreRef.m
    (K.towerProj * (FineCut.centreWire c).centreRef.η) = K.towerProj :=
  (eq_frobRight_of_comm (FineCut.centreWire c).centreRef.laws K.towerProj fun a =>
    K.towerProj_central _ (frobeniusLeftAction_intertwines _ a (FineCut.centreWire c).centreRef.laws.assoc)).symm

/-- **The range projection of the corner passes the host letter of the tower.** -/
theorem towerProj_passes_host :
    PassesCarrier (FineCut.centreWire c).centreRef.m (FineCut.centreWire c).centreRef.η
      ((FineCut.centreWire c).centreRef.c none) K.towerProj := by
  have hn : ∀ p : Bool, MatrixPassNatural ((FineCut.centreWire c).centreRef.c (some p))
      ((FineCut.centreWire c).centreRef.c (some p)) K.towerProj := fun p =>
    (ReferenceLetter.passesCarrier_iff_natural ((FineCut.centreWire c).centreRef.cu (some p))
      ((FineCut.centreWire c).centreRef.cu' (some p)) K.towerProj_frobRight).1 (K.towerProj_passes_strand p)
  have hnat : MatrixPassNatural (successiveCarrierPassage ((FineCut.centreWire c).centreRef.c (some true))
      ((FineCut.centreWire c).centreRef.c (some false)))
      (successiveCarrierPassage ((FineCut.centreWire c).centreRef.c (some true))
        ((FineCut.centreWire c).centreRef.c (some false))) K.towerProj :=
    successiveCarrierPassage_baseNatural _ _ K.towerProj (by
      unfold towerProj; rw [conjTranspose_mul, conjTranspose_conjTranspose]) (hn true) (hn false)
  have hu := successiveCarrierPassage_unitary _ _ ((FineCut.centreWire c).centreRef.cu (some true))
    ((FineCut.centreWire c).centreRef.cu' (some true)) ((FineCut.centreWire c).centreRef.cu (some false))
    ((FineCut.centreWire c).centreRef.cu' (some false))
  have hs := (ReferenceLetter.passesCarrier_iff_natural hu.1 hu.2 K.towerProj_frobRight).2 hnat
  have e : (FineCut.centreWire c).centreRef.c none = successiveCarrierPassage
      ((FineCut.centreWire c).centreRef.c (some true)) ((FineCut.centreWire c).centreRef.c (some false)) :=
    FineCentreWire.stage_host_successive (c := c) (FineCut.centreWire c).z
  unfold PassesCarrier at hs ⊢
  unfold openedRight at hs ⊢
  exact (congrArg (fun C => Cᴴ * ((1 : Matrix ((FineCut.centreWire c).towerData.ℓ₀ none).Y
    ((FineCut.centreWire c).towerData.ℓ₀ none).Y ℂ) ⊗ₖ frobRight (FineCut.centreWire c).centreRef.m
    (K.towerProj * (FineCut.centreWire c).centreRef.η)) * C) e).trans hs

/-- The range projection of the corner acts on the marks as a left multiplication. -/
theorem towerProj_markLeft :
    frobeniusLeftAction (FineCut.centreWire c).markMul
      (CentreWireRelations.rangeProj K.towerCorner * (FineCut.centreWire c).markUnit) =
      CentreWireRelations.rangeProj K.towerCorner :=
  (FineCut.centreWire c).centreRef.markMul_leftAction_kron K.towerProj_mem

/-- The range projection of the corner commutes with the marks. -/
theorem towerProj_comm (i : Fin (FineCut.centreWire c).z) :
    CentreWireRelations.rangeProj K.towerCorner * towerMark (FineCut.centreWire c) i =
      towerMark (FineCut.centreWire c) i * CentreWireRelations.rangeProj K.towerCorner :=
  (FineCut.centreWire c).centreRef.kron_comm_markLeft K.towerProj_passes_host _

theorem towerCorner_numbering :
    K.towerCorner * K.towerCornerᴴ * (FineCut.centreWire c).numbering = K.towerCorner * K.towerCornerᴴ := by
  have h := K.numbered
  have ι' := finNumbering_iso' (X := (FineCut.centreWire c).centreRef.X)
  change K.towerProj * (FineCut.centreWire c).numbering = K.towerProj
  rw [towerProj_eq]
  calc (FineCut.centreWire c).refNumbering * (K.V' * K.V'ᴴ) * (FineCut.centreWire c).refNumberingᴴ *
        (FineCut.centreWire c).numbering
      = (FineCut.centreWire c).refNumbering * (K.V' * K.V'ᴴ * ((FineCut.centreWire c).refNumberingᴴ *
          (FineCut.centreWire c).numbering * (FineCut.centreWire c).refNumbering)) *
          (FineCut.centreWire c).refNumberingᴴ := by
        simp only [Matrix.mul_assoc]; rw [ι', Matrix.mul_one]
    _ = _ := by rw [h]

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
