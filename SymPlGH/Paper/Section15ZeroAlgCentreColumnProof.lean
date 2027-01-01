module

public import SymPlGH.Paper.Section15ZeroAlgCentreColumn

/-!
# The column of the centre of the grade-zero algebra, proved (Lemma 15.63, *Equal dimensions*)

At a fine cut, the grade-zero algebra `𝔄` is the vacuum of the cut read through an isometry onto its range, with the
product and the unit rescaled by `t` and `t⁻¹`, `|t| = 1`, and with the restricted passage of the host; the vacuum, a
range vacuum with its centre projection on the native coordinates (`FineCut.natRC`), has the column `d_B⁻¹`.

* `split_column_mat`, `split_special_mat`: the column and the special relation of the vacuum split along an isometry;
* `column_of_split_scaled`: the column of the rescaled split vacuum;
* `scaled_mul_eq`, `scaled_unit_eq`, `scaled_self_eq`: the product, the unit and the passage of `𝔄` read on the
  native coordinates of a fine cut;
* `zeroAlg_centre_column`: **the column of the centre of `𝔄`**, `m₀ (1 ⊗ Z) m₀^* = d⁻¹ · 1`.

Paper: Lemma 15.63 (Step 3, *The centre*; *Equal dimensions*); Lemma 15.72 (Step 8).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-! ### The column, from the vacuum of a fine cut -/

section Proof

open SymPlGH.Paper.Section15

/-- The vacuum of a fine cut, read on the native coordinates, split along an isometry onto its range: the column of
its centre. -/
theorem split_column_mat {H : Coord} {Xo : Type} [Fintype Xo] [DecidableEq Xo] (B : RangeCentre Coord.dagger H)
    (κ : Matrix H.ι Xo ℂ) (iso : κᴴ * κ = 1) (proj : κ * κᴴ = Coord.mat B.e) :
    (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Coord.mat (sepMorW Coord.dagger
        (X := (⟨Xo⟩ : Coord)) (Coord.ofMat (X := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ)))
        (Coord.ofMat (X := 𝟙_ Coord) (Y := (⟨Xo⟩ : Coord)) (κᴴ * Coord.mat B.unit))
        (Coord.ofMat (X := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) (Y := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩)
          ((κᴴ ⊗ₖ κᴴ) * Coord.mat B.self * (κ ⊗ₖ κ))))) *
      (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ))ᴴ = ((B.dB : ℂ))⁻¹ • 1 := by
  have h := congrArg Coord.mat (splitCentreOf B (Coord.ofMat (X := (⟨Xo⟩ : Coord)) (Y := H) κ)
    (Coord.hom_ext (by change κᴴ * κ = 1; exact iso))
    (Coord.hom_ext (by change κ * κᴴ = Coord.mat B.e; exact proj))).centre_column
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_smul, Coord.mat_id, mat_dagger_adjoint] at h
  exact h

/-- The product of the split vacuum is special. -/
theorem split_special_mat {H : Coord} {Xo : Type} [Fintype Xo] [DecidableEq Xo] (B : RangeCentre Coord.dagger H)
    (κ : Matrix H.ι Xo ℂ) (iso : κᴴ * κ = 1) (proj : κ * κᴴ = Coord.mat B.e) :
    (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ)) * (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ))ᴴ = 1 := by
  have h := congrArg Coord.mat (splitCentreOf B (Coord.ofMat (X := (⟨Xo⟩ : Coord)) (Y := H) κ)
    (Coord.hom_ext (by change κᴴ * κ = 1; exact iso))
    (Coord.hom_ext (by change κ * κᴴ = Coord.mat B.e; exact proj))).special
  simp only [Coord.mat_comp, Coord.mat_id, mat_dagger_adjoint] at h
  exact h

/-- **The column of a vacuum read through an isometry, with the product and the unit rescaled**: if
`m₀ = t (κ^* μ (κ ⊗ κ))`, `u₀ = t⁻¹ κ^* η`, `c₀ = (κ ⊗ κ)^* s (κ ⊗ κ)` and `m₀` is special, then the column of
the separability diagram of `(m₀, u₀, c₀)` is the column `d_B⁻¹` of the vacuum. -/
theorem column_of_split_scaled {H : Coord} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (B : RangeCentre Coord.dagger H) (κ : Matrix H.ι Xo ℂ) (iso : κᴴ * κ = 1) (proj : κ * κᴴ = Coord.mat B.e)
    (m₀ : Matrix Xo (Xo × Xo) ℂ) (u₀ : Matrix Xo PUnit ℂ) (c₀ : Matrix (Xo × Xo) (Xo × Xo) ℂ) (t : ℂ) (ht0 : t ≠ 0)
    (hm : m₀ = t • (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ))) (hu : u₀ = t⁻¹ • (κᴴ * Coord.mat B.unit))
    (hs : c₀ = (κᴴ ⊗ₖ κᴴ) * Coord.mat B.self * (κ ⊗ₖ κ)) (hsp : m₀ * m₀ᴴ = 1) :
    m₀ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Coord.mat (sepMorW Coord.dagger (X := (⟨Xo⟩ : Coord))
        (Coord.ofMat (X := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) m₀) (Coord.ofMat (X := 𝟙_ Coord) (Y := (⟨Xo⟩ : Coord)) u₀)
        (Coord.ofMat (X := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) (Y := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) c₀))) * m₀ᴴ =
      ((B.dB : ℂ))⁻¹ • 1 := by
  by_cases hne : IsEmpty Xo
  · ext i
    exact isEmptyElim i
  rw [not_isEmpty_iff] at hne
  obtain ⟨x⟩ := hne
  have hsp' := split_special_mat B κ iso proj
  have htt : t * star t = 1 := by
    rw [hm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsp'] at hsp
    have := congrFun (congrFun hsp x) x
    simpa using this
  have e1 : Coord.ofMat (X := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) (Y := (⟨Xo⟩ : Coord)) m₀ =
      t • Coord.ofMat (X := (⟨Xo⟩ : Coord) ⊗ ⟨Xo⟩) (Y := (⟨Xo⟩ : Coord)) (κᴴ * Coord.mat B.mul * (κ ⊗ₖ κ)) := by
    rw [hm]; rfl
  have e2 : Coord.ofMat (X := 𝟙_ Coord) (Y := (⟨Xo⟩ : Coord)) u₀ =
      t⁻¹ • Coord.ofMat (X := 𝟙_ Coord) (Y := (⟨Xo⟩ : Coord)) (κᴴ * Coord.mat B.unit) := by
    rw [hu]; rfl
  have hc : t⁻¹ * (starRingEnd ℂ) t * t * t = 1 := by
    have : (starRingEnd ℂ) t = star t := rfl
    rw [this, mul_assoc, mul_assoc, ← mul_assoc (star t), mul_comm (star t) t, htt, one_mul,
      inv_mul_cancel₀ ht0]
  rw [e1, e2, hs, SymPlGH.Evaluation.Odd.Chains.sepMorW_smul_smul, Coord.mat_smul, hc, one_smul]
  have hcol := split_column_mat B κ iso proj
  rw [hm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, htt, one_smul]
  exact hcol

/-- The product read along a reindexing and an isometry onto the range of `E`. -/
theorem scaled_mul_eq {Sw Y Xo : Type} [Fintype Sw] [DecidableEq Sw] [Fintype Y] [DecidableEq Y] [Fintype Xo]
    [DecidableEq Xo] (ι : Matrix Sw Xo ℂ) (κ : Matrix Y Xo ℂ) (e : Sw ≃ Y) (hικ : ι = κ.submatrix e id)
    (E : Matrix Y Y ℂ) (hkE : κᴴ * E = κᴴ) (hEk : E * κ = κ) (Hm : Matrix Y (Y × Y) ℂ) (s k k' : ℂ)
    (hkk : k * k' = 1) :
    s • (ιᴴ * Hm.submatrix e (Prod.map e e) * (ι ⊗ₖ ι)) = (s * k') • (κᴴ * (k • (E * Hm * (E ⊗ₖ E))) * (κ ⊗ₖ κ)) := by
  have hkr : κ.submatrix e id ⊗ₖ κ.submatrix e id = (κ ⊗ₖ κ).submatrix (e.prodCongr e) id := by
    ext a b
    rfl
  have h1 : ιᴴ * Hm.submatrix e (Prod.map e e) * (ι ⊗ₖ ι) = κᴴ * Hm * (κ ⊗ₖ κ) := by
    rw [hικ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hkr]
    exact Matrix.submatrix_mul_equiv _ _ _ (e.prodCongr e) _
  have hEE : (E ⊗ₖ E) * (κ ⊗ₖ κ) = κ ⊗ₖ κ := by rw [← Matrix.mul_kronecker_mul, hEk]
  have h2 : κᴴ * (k • (E * Hm * (E ⊗ₖ E))) * (κ ⊗ₖ κ) = k • (κᴴ * Hm * (κ ⊗ₖ κ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_assoc _ _ (κ ⊗ₖ κ), Matrix.mul_assoc _ _ (κ ⊗ₖ κ), hEE, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hkE]
  rw [h1, h2, smul_smul, mul_assoc, mul_comm k' k, hkk, mul_one]

/-- The unit read along a reindexing and an isometry. -/
theorem scaled_unit_eq {Sw Y Xo : Type} [Fintype Sw] [DecidableEq Sw] [Fintype Y] [DecidableEq Y] [Fintype Xo]
    [DecidableEq Xo] (ι : Matrix Sw Xo ℂ) (κ : Matrix Y Xo ℂ) (e : Sw ≃ Y) (hικ : ι = κ.submatrix e id)
    (U : Matrix Y Unit ℂ) (s k' : ℂ) (hs : s ≠ 0) (hk' : k' ≠ 0) :
    s⁻¹ • (ιᴴ * U.submatrix e id) = (s * k')⁻¹ • (κᴴ * (k' • U)) := by
  have h1 : ιᴴ * U.submatrix e id = κᴴ * U := by
    rw [hικ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  rw [h1, Matrix.mul_smul, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hk', mul_one]

/-- The passage read along a reindexing and an isometry onto the range of `E`. -/
theorem scaled_self_eq {Sw Y Xo : Type} [Fintype Sw] [DecidableEq Sw] [Fintype Y] [DecidableEq Y] [Fintype Xo]
    [DecidableEq Xo] (ι : Matrix Sw Xo ℂ) (κ : Matrix Y Xo ℂ) (e : Sw ≃ Y) (hικ : ι = κ.submatrix e id)
    (E : Matrix Y Y ℂ) (hkE : κᴴ * E = κᴴ) (hEk : E * κ = κ) (Cab : Matrix (Y × Y) (Y × Y) ℂ) :
    (ιᴴ ⊗ₖ ιᴴ) * Cab.submatrix (Prod.map e e) (Prod.map e e) * (ι ⊗ₖ ι) =
      (κᴴ ⊗ₖ κᴴ) * ((E ⊗ₖ E) * (Cab * (E ⊗ₖ E))) * (κ ⊗ₖ κ) := by
  have hkr : κ.submatrix e id ⊗ₖ κ.submatrix e id = (κ ⊗ₖ κ).submatrix (e.prodCongr e) id := by
    ext a b
    rfl
  have hkrH : (κᴴ).submatrix id e ⊗ₖ (κᴴ).submatrix id e = (κᴴ ⊗ₖ κᴴ).submatrix id (e.prodCongr e) := by
    ext a b
    rfl
  have hEE : (E ⊗ₖ E) * (κ ⊗ₖ κ) = κ ⊗ₖ κ := by rw [← Matrix.mul_kronecker_mul, hEk]
  have hEE' : (κᴴ ⊗ₖ κᴴ) * (E ⊗ₖ E) = κᴴ ⊗ₖ κᴴ := by rw [← Matrix.mul_kronecker_mul, hkE]
  have h1 : (ιᴴ ⊗ₖ ιᴴ) * Cab.submatrix (Prod.map e e) (Prod.map e e) * (ι ⊗ₖ ι) = (κᴴ ⊗ₖ κᴴ) * Cab * (κ ⊗ₖ κ) := by
    rw [hικ, Matrix.conjTranspose_submatrix, hkrH, hkr]
    erw [Matrix.submatrix_mul_equiv (κᴴ ⊗ₖ κᴴ) Cab id (e.prodCongr e) (e.prodCongr e),
      Matrix.submatrix_mul_equiv ((κᴴ ⊗ₖ κᴴ) * Cab) (κ ⊗ₖ κ) id (e.prodCongr e) id]
    rfl
  rw [h1]
  simp only [← Matrix.mul_assoc]
  rw [hEE', Matrix.mul_assoc ((κᴴ ⊗ₖ κᴴ) * Cab), hEE]

/-- **The column of the centre of `𝔄`** (Lemma 15.63, *Equal dimensions*): `m₀ (1 ⊗ Z) m₀^* = d⁻¹ · 1` for the
separability diagram `Z` of the product, the unit and the restricted self-passage of `𝔄`, `d` the dimension of the
vacuum of any fine cut. -/
theorem zeroAlg_centre_column : zeroAlgCentreColumnStatement M xfer roots conj keep positive d hpc := by
  intro c
  obtain ⟨Y, hY⟩ : ∃ Y : Type, Y = (Section15.FineCut.hostCoord c).ι := ⟨_, rfl⟩
  subst hY
  obtain ⟨ι, hι0⟩ : ∃ ι : Matrix (stringWire d (loopWord true)) (BA).X.Xo ℂ, ι = (BA).X.incl := ⟨_, rfl⟩
  have hι : ιᴴ * ι = 1 := by rw [hι0]; exact (BA).X.iso
  have hp : ι * ιᴴ = gradeZeroProj d (loopWord true) := by
    rw [hι0]; exact zeroAlgBundle_range M xfer roots conj keep positive d hpc
  obtain ⟨e, he⟩ : ∃ e : stringWire d (loopWord true) ≃ (Section15.FineCut.hostCoord c).ι, e = hostEquiv d :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Section15.FineCut.hostCoord c).ι (Section15.FineCut.hostCoord c).ι ℂ,
      E = Coord.mat (Section15.FineCut.natRC c).e := ⟨_, rfl⟩
  obtain ⟨Hm, hHm⟩ : ∃ Hm : Matrix (Section15.FineCut.hostCoord c).ι
      ((Section15.FineCut.hostCoord c).ι × (Section15.FineCut.hostCoord c).ι) ℂ,
      Hm = PassedCarrier.mat c.cHostMul := ⟨_, rfl⟩
  obtain ⟨Cab, hCab⟩ : ∃ Cab : Matrix ((Section15.FineCut.hostCoord c).ι × (Section15.FineCut.hostCoord c).ι)
      ((Section15.FineCut.hostCoord c).ι × (Section15.FineCut.hostCoord c).ι) ℂ,
      Cab = PassedCarrier.mat c.cHostCable := ⟨_, rfl⟩
  obtain ⟨HU, hHU⟩ : ∃ HU : Matrix (Section15.FineCut.hostCoord c).ι Unit ℂ, HU = hUnit c := ⟨_, rfl⟩
  -- the readings on the native coordinates
  have rP : gradeZeroProj d (loopWord true) = E.submatrix e e := by
    rw [hE, he]; exact gradeZeroProj_eq_cVacE c
  have rM : loopMul d true = Hm.submatrix e (Prod.map e e) := by
    rw [hHm, he]; exact loopMul_eq_cHostMul c
  have rU : loopOnes d true = HU.submatrix e id := by
    rw [hHU, he]; exact loopOnes_eq_cHostUnit c
  have rC : loopCross d true = Cab.submatrix (Prod.map e e) (Prod.map e e) := by
    rw [hCab, he]; exact loopCross_eq_cHostCable c
  have nM : Coord.mat (Section15.FineCut.natRC c).mul = (c.vacuum.k : ℂ) • (E * Hm * (E ⊗ₖ E)) := by
    rw [hE, hHm]; exact mat_cVMul c
  have nU : Coord.mat (Section15.FineCut.natRC c).unit = c.vacuum.k' • HU := by
    rw [hHU]
    show PassedCarrier.mat c.cVUnit = _
    unfold SymPlGH.Evaluation.Odd.Fine.FineCut.cVUnit
    rw [PassedCarrier.mat_smul]
  have nS : Coord.mat (Section15.FineCut.natRC c).self = (E ⊗ₖ E) * (Cab * (E ⊗ₖ E)) := by
    rw [hE, hCab]
    show PassedCarrier.mat c.cSelf = _
    unfold SymPlGH.Evaluation.Odd.Fine.FineCut.cSelf
    simp only [PassedCarrier.mat_comp, PassedCarrier.mat_tensorHom]
    rw [Matrix.mul_assoc]
    rfl
  -- the isometry onto the vacuum
  obtain ⟨κ, hκdef⟩ : ∃ κ : Matrix (Section15.FineCut.hostCoord c).ι (BA).X.Xo ℂ, κ = ι.submatrix e.symm id :=
    ⟨_, rfl⟩
  have hικ : ι = κ.submatrix e id := by
    rw [hκdef, Matrix.submatrix_submatrix]
    ext a b
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, id]
  have hκ : κᴴ * κ = 1 := by
    rw [hκdef, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hι]
    rfl
  have hκp : κ * κᴴ = E := by
    have h1 := hp
    rw [rP, hικ, Matrix.conjTranspose_submatrix] at h1
    erw [Matrix.submatrix_mul_equiv κ κᴴ e (Equiv.refl _) e] at h1
    exact sub_inj e h1
  have hEk : E * κ = κ := by rw [← hκp, Matrix.mul_assoc, hκ, Matrix.mul_one]
  have hkE : κᴴ * E = κᴴ := by rw [← hκp, ← Matrix.mul_assoc, hκ, Matrix.one_mul]
  have hkk : (c.vacuum.k : ℂ) * c.vacuum.k' = 1 := c.vacuum.k_mul
  have hk'0 : c.vacuum.k' ≠ 0 := right_ne_zero_of_mul_eq_one hkk
  have ht0 : zeroAlgScale M d * c.vacuum.k' ≠ 0 := mul_ne_zero (zeroAlgScale_ne M d) hk'0
  have hm : zeroAlgMul M xfer roots conj keep positive d hpc = (zeroAlgScale M d * c.vacuum.k') •
      (κᴴ * Coord.mat (Section15.FineCut.natRC c).mul * (κ ⊗ₖ κ)) := by
    have h := scaled_mul_eq ι κ e hικ E hkE hEk Hm (zeroAlgScale M d) (c.vacuum.k : ℂ) c.vacuum.k' hkk
    rw [← rM, ← nM, hι0] at h
    exact h
  have hu : (zeroAlgUnit M xfer roots conj keep positive d hpc : Matrix (BA).X.Xo Unit ℂ) =
      (zeroAlgScale M d * c.vacuum.k')⁻¹ • (κᴴ * Coord.mat (Section15.FineCut.natRC c).unit) := by
    have h := scaled_unit_eq ι κ e hικ HU (zeroAlgScale M d) c.vacuum.k' (zeroAlgScale_ne M d) hk'0
    rw [← rU, ← nU, hι0] at h
    exact h
  have hs : zeroAlgSelf M xfer roots conj keep positive d hpc =
      (κᴴ ⊗ₖ κᴴ) * Coord.mat (Section15.FineCut.natRC c).self * (κ ⊗ₖ κ) := by
    have h := scaled_self_eq ι κ e hικ E hkE hEk Cab
    rw [← rC, ← nS, hι0] at h
    exact h
  have hsp := (zeroAlgBundle_laws M xfer roots conj keep positive d hpc).special
  exact column_of_split_scaled (Section15.FineCut.natRC c) κ hκ (hκp.trans hE) _ _ _ _ ht0 hm hu hs hsp

end Proof

end SymPlGH.Paper.Section15Steps
