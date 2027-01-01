module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreTrace

/-!
# The centre projection of the grade-zero algebra, lifted, and the numbered summands in its range (Lemma 15.72)

The projection `Z` onto the centre, read on the grade-zero algebra `𝔄`, is `Z_𝔄 = ι_𝔄^* Z ι_𝔄`. Since the range of
the inclusion `ι_Z` of the centre is `Z`, `Z_𝔄 = |s|² f f^*` for the normalised inclusion `f` of the centre
(`zeroAlgCentreProj_eq`), so its lift is `Ẑ = |s|² ι̲ ι̲^*` (`zeroAlgCentreProjL`, `zeroAlgCentreProjL_spec`), and `Ẑ`
fixes the lifted inclusion, `Ẑ ι̲ = ι̲` (`zeroAlgCentreProjL_inclL`), because `ι̲^* ι̲ = |s|^{-2}`.

A numbered summand applied to the unit beside `𝒩` is the lifted inclusion applied to the numbered label of the centre,
`𝔭_i (1 ⊗ u̲) = (1 ⊗ ι̲) w_i` with `w_i = Σ_h z_(h,i)^* ⊗ e_h` (`zeroAlgSummand_mul_unit`); so it lies in the range of
`1 ⊗ Ẑ` (`zeroAlgCentreProjL_summand_unit`). In the coordinates at a cut, where `Ẑ` is read as the projection onto the
even centre, this makes the reading of `𝔭_i` the multiplication by an even central element.

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the bundle of `Z` is read as the projection onto the span of the
units of the summands; the decomposition by the bundle of the centre at the wire numbered `i` is the multiplication by
a central even idempotent `𝔭_i`); Lemma 15.63.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- The scale `|s c_Z^{1/2}|²` inverse to the Gram scale of the inclusion of the centre. -/
abbrev zeroAlgCentreScale : ℂ :=
  star (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc) *
    (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc)

theorem zeroAlgCentreScale_mul_inclScale :
    zeroAlgCentreScale M xfer roots conj keep positive d hpc * zeroAlgInclScale M xfer roots conj keep positive d hpc =
      1 := by
  have hσ := zeroAlgScale_ne M d
  have hr := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have h0 : zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc ≠ 0 := mul_ne_zero hσ hr
  have h1 : star (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc) ≠ 0 := star_ne_zero.mpr h0
  simp only [zeroAlgCentreScale, zeroAlgInclScale, star_inv₀]
  field_simp

/-- **The centre projection read on the grade-zero algebra**: `Z_𝔄 = ι_𝔄^* Z ι_𝔄`. -/
def zeroAlgCentreProj : Matrix (BA).X.Xo (BA).X.Xo ℂ :=
  (zeroAlgIota M xfer roots conj keep positive d hpc)ᴴ * centreProj d true * zeroAlgIota M xfer roots conj keep positive d hpc

/-- **`Z_𝔄 = |s|² f f^*`** for the normalised inclusion `f` of the centre. -/
theorem zeroAlgCentreProj_eq :
    zeroAlgCentreProj M xfer roots conj keep positive d hpc =
      zeroAlgCentreScale M xfer roots conj keep positive d hpc •
        (zeroAlgIncl M xfer roots conj keep positive d hpc * (zeroAlgIncl M xfer roots conj keep positive d hpc)ᴴ) := by
  have hσ := zeroAlgScale_ne M d
  have hr := centreScale_sqrt_ne M xfer roots conj keep positive d hpc
  have h0 : zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc ≠ 0 := mul_ne_zero hσ hr
  rw [zeroAlgCentreProj, zeroAlgIncl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← centreIota_range M xfer roots conj keep positive d hpc, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hs : zeroAlgCentreScale M xfer roots conj keep positive d hpc *
      (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc)⁻¹ *
        star (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc)⁻¹ = 1 := by
    simp only [zeroAlgCentreScale, star_inv₀]
    have h1 : star (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc) ≠ 0 := star_ne_zero.mpr h0
    field_simp
  rw [smul_smul, hs, one_smul]
  simp only [Matrix.mul_assoc]

/-- **The lift of the centre projection of the grade-zero algebra**: `Ẑ = |s|² ι̲ ι̲^*`. -/
def zeroAlgCentreProjL : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
    (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ :=
  zeroAlgCentreScale M xfer roots conj keep positive d hpc •
    HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc) (zeroAlgInclL M xfer roots conj keep positive d hpc)ᴴ

/-- **`Ẑ` is the lift of `Z_𝔄`** (rule (L2)). -/
theorem zeroAlgCentreProjL_spec : IsLiftOf (BA).base (BA).base (zeroAlgCentreProj M xfer roots conj keep positive d hpc)
    (zeroAlgCentreProjL M xfer roots conj keep positive d hpc) := by
  have hf := zeroAlgInclL_spec M xfer roots conj keep positive d hpc
  rw [zeroAlgCentreProj_eq, zeroAlgCentreProjL]
  exact isLiftOf_smul_of (isLiftOf_comp_of (isLiftOf_adjoint hpc hf) hf) _

/-- **`Ẑ` fixes the lifted inclusion of the centre**: `Ẑ ι̲ = ι̲`. -/
theorem zeroAlgCentreProjL_inclL :
    HMul.hMul (zeroAlgCentreProjL M xfer roots conj keep positive d hpc) (zeroAlgInclL M xfer roots conj keep positive d hpc) =
      zeroAlgInclL M xfer roots conj keep positive d hpc := by
  rw [zeroAlgCentreProjL, Matrix.smul_mul, Matrix.mul_assoc, zeroAlgInclL_gram, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, zeroAlgCentreScale_mul_inclScale, one_smul]

/-- `Ẑ` is self-adjoint. -/
theorem zeroAlgCentreProjL_herm :
    (zeroAlgCentreProjL M xfer roots conj keep positive d hpc)ᴴ = zeroAlgCentreProjL M xfer roots conj keep positive d hpc := by
  rw [zeroAlgCentreProjL, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  congr 1
  simp only [zeroAlgCentreScale, star_mul', star_star]
  ring

/-- `Ẑ` is idempotent. -/
theorem zeroAlgCentreProjL_idem :
    zeroAlgCentreProjL M xfer roots conj keep positive d hpc * zeroAlgCentreProjL M xfer roots conj keep positive d hpc =
      zeroAlgCentreProjL M xfer roots conj keep positive d hpc := by
  have h := zeroAlgCentreProjL_inclL M xfer roots conj keep positive d hpc
  calc zeroAlgCentreProjL M xfer roots conj keep positive d hpc * zeroAlgCentreProjL M xfer roots conj keep positive d hpc
      = zeroAlgCentreProjL M xfer roots conj keep positive d hpc *
          (zeroAlgCentreScale M xfer roots conj keep positive d hpc •
            HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc)
              (zeroAlgInclL M xfer roots conj keep positive d hpc)ᴴ) := rfl
    _ = zeroAlgCentreScale M xfer roots conj keep positive d hpc •
          HMul.hMul (HMul.hMul (zeroAlgCentreProjL M xfer roots conj keep positive d hpc)
            (zeroAlgInclL M xfer roots conj keep positive d hpc)) (zeroAlgInclL M xfer roots conj keep positive d hpc)ᴴ := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = _ := by rw [h]; rfl

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered label of the centre** beside `𝒩`: `w_i = Σ_h z_(h,i)^* ⊗ e_h`, a map from `𝒩` to `𝒩 ⊗ Z̲`. -/
def centreLabelCol (i : Cs.X centreSortJ) : Matrix (Fin k × (ZW).code.H) (Fin k × Unit) ℂ :=
  ∑ h, (R.z centreSortJ h i)ᴴ ⊗ₖ Matrix.of fun (h' : (ZW).code.H) (_ : Unit) => if h' = h then (1 : ℂ) else 0

/-- A slice of the action of the centre applied to the unit is the lifted inclusion applied to a basis column. -/
theorem centreSlice_unit_eq (h : (ZW).code.H) :
    HMul.hMul (placeSlice (centreZeroAlgAct M xfer roots conj keep positive d hpc) h)
        (zeroAlgCode M xfer roots conj keep positive d hpc).η =
      HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc)
        (Matrix.of fun (h' : (ZW).code.H) (_ : Unit) => if h' = h then (1 : ℂ) else 0) := by
  ext a u
  rw [centreSlice_mul_unit, Matrix.mul_apply]
  simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

set_option maxHeartbeats 1000000 in
/-- **A numbered summand applied to the unit is the lifted inclusion applied to the numbered label**:
`𝔭_i (1 ⊗ u̲) = (1 ⊗ ι̲) w_i`. -/
theorem zeroAlgSummand_mul_unit (i : Cs.X centreSortJ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgInclL M xfer roots conj keep positive d hpc) * centreLabelCol M xfer roots
        conj keep positive d lxfer hpc R i := by
  rw [zeroAlgSummand, FrobCodeFamily.Coords.FrameResolution.openedProj, centreLabelCol, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [zeroAlgUnitBeside, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  exact congrArg _ (centreSlice_unit_eq M xfer roots conj keep positive d hpc h)

/-- **A numbered summand applied to the unit lies in the range of the lifted centre projection**:
`(1 ⊗ Ẑ) 𝔭_i (1 ⊗ u̲) = 𝔭_i (1 ⊗ u̲)`. -/
theorem zeroAlgCentreProjL_summand_unit (i : Cs.X centreSortJ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgCentreProjL M xfer roots conj keep positive d hpc) *
        (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
          zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k)) =
      zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k) := by
  rw [zeroAlgSummand_mul_unit, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    zeroAlgCentreProjL_inclL]

end SymPlGH.Paper.Section15Steps
