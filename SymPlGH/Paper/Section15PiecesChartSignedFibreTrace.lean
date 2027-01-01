module

public import SymPlGH.Paper.Section15PiecesChartDomainDagger
public import SymPlGH.Paper.Section15CentreInsertionGram

/-!
# The closure of a numbered summand against the unit (Lemma 15.72, Step 8)

The inclusion `ι̲` of the bundle of the centre in the bundle `𝔄̲` of the grade-zero algebra is a multiple of an
isometry, `ι̲^* ι̲ = c 1` with `c = (s c_Z)^{-1}` (`zeroAlgInclL_gram`), and it carries the unit to the unit, so
`ι̲^* u̲ = c u̲_Z`. The numbered summand `𝔭_i = Σ_h z_(h,i)^* ⊗ L_{ι̲ e_h}` closed against the unit of `𝔄̲` beside `𝒩` is
then `c Σ_h conj(u_Z,h) z_(h,i)^* = c 1` (the slot readers against the unit sum to `1`): every numbered summand has
the squared norm `c` over `𝒩` (`zeroAlgSummand_unit_closure`). In the coordinates at a cut this is the computation of
the dimension of the part of the bundle of `𝔄` at the summand numbered `i`.

* `zeroAlgIncl_gram`, `zeroAlgInclL_gram`: the Gram of the inclusion of the centre, and of its lift;
* `zeroAlgInclL_adj_unit`: `ι̲^* u̲ = c u̲_Z`;
* `centreSlice_mul_unit`: the slice `L_{ι̲ e_h}` of the action of the centre applied to the unit is the column `ι̲ e_h`;
* `zeroAlgSummand_unit_closure`: **`(1 ⊗ u̲)^* 𝔭_i (1 ⊗ u̲) = c 1`**.

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the dimension of the part at the summand numbered `i` is
`‖𝔭_i‖² / |G| = d`, `β_i β_i^* = 1`); Lemma 13.19.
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

/-- In a code on its whole space, a slice of the product applied to the unit is a basis column. -/
theorem frobCode_slice_mul_unit (K : FrobCode) (hP : K.P = 1) (a l : K.H) :
    (placeSlice K.m l * K.η) a () = if a = l then 1 else 0 := by
  have e := congrFun (congrFun K.frob.rightUnit a) l
  rw [hP, Matrix.one_apply] at e
  rw [← e]
  simp only [placeSlice, insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
    Fintype.sum_prod_type, Matrix.one_apply, Fintype.sum_unique]
  simp [ite_mul, mul_comm]

/-- The Gram scale of the inclusion of the centre, `(s c_Z)^{-1}` squared. -/
abbrev zeroAlgInclScale : ℂ :=
  star (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc)⁻¹ *
    (zeroAlgScale M d * centreRoot M xfer roots conj keep positive d hpc)⁻¹

/-- **The Gram of the inclusion of the centre**: `f^* f = c 1`. -/
theorem zeroAlgIncl_gram :
    (zeroAlgIncl M xfer roots conj keep positive d hpc)ᴴ * zeroAlgIncl M xfer roots conj keep positive d hpc =
      zeroAlgInclScale M xfer roots conj keep positive d hpc • 1 := by
  have hAZ := zeroAlg_centre_incl M xfer roots conj keep positive d hpc
  have hZ := centreIota_iso M xfer roots conj keep positive d hpc
  rw [zeroAlgIncl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hAZ, hZ]

/-- **The Gram of the lifted inclusion of the centre**: `ι̲^* ι̲ = c 1`. -/
theorem zeroAlgInclL_gram :
    HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc)ᴴ (zeroAlgInclL M xfer roots conj keep positive d hpc) =
      zeroAlgInclScale M xfer roots conj keep positive d hpc • 1 := by
  have hf := zeroAlgInclL_spec M xfer roots conj keep positive d hpc
  have h1 := isLiftOf_comp_of hf (isLiftOf_adjoint hpc hf)
  rw [zeroAlgIncl_gram] at h1
  exact isLiftOf_unique hpc h1 (isLiftOf_smul_of (isLiftOf_one_lift _) _)

/-- **The adjoint of the lifted inclusion carries the unit to a multiple of the unit**: `ι̲^* u̲ = c u̲_Z`. -/
theorem zeroAlgInclL_adj_unit :
    HMul.hMul (zeroAlgInclL M xfer roots conj keep positive d hpc)ᴴ (zeroAlgCode M xfer roots conj keep positive d hpc).η =
      zeroAlgInclScale M xfer roots conj keep positive d hpc • (ZW).code.η := by
  rw [← zeroAlgInclL_unit M xfer roots conj keep positive d hpc, ← Matrix.mul_assoc, zeroAlgInclL_gram,
    Matrix.smul_mul, Matrix.one_mul]

/-- **A slice of the action of the centre applied to the unit is a column of the inclusion**: `L_{ι̲ e_h} u̲ = ι̲ e_h`. -/
theorem centreSlice_mul_unit (h : (ZW).code.H) (a : (zeroAlgCode M xfer roots conj keep positive d hpc).H) :
    (placeSlice (centreZeroAlgAct M xfer roots conj keep positive d hpc) h *
        (zeroAlgCode M xfer roots conj keep positive d hpc).η) a () =
      zeroAlgInclL M xfer roots conj keep positive d hpc a h := by
  unfold centreZeroAlgAct
  rw [placeSlice_actionThrough, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hcol : ∀ l, (placeSlice (zeroAlgCode M xfer roots conj keep positive d hpc).m l *
      (zeroAlgCode M xfer roots conj keep positive d hpc).η) a () = if a = l then 1 else 0 :=
    fun l => frobCode_slice_mul_unit _ rfl a l
  simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- The unit of `𝔄̲` beside `𝒩`, `1 ⊗ u̲`. -/
abbrev zeroAlgUnitBeside : Matrix (Fin k × (zeroAlgCode M xfer roots conj keep positive d hpc).H) (Fin k × Unit) ℂ :=
  (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (zeroAlgCode M xfer roots conj keep positive d hpc).η

/-- **The closure of a numbered summand against the unit is a multiple of the identity of `𝒩`**:
`(1 ⊗ u̲)^* 𝔭_i (1 ⊗ u̲) = c 1` (Lemma 15.72, Step 8: the squared norm of `𝔭_i`). -/
theorem zeroAlgSummand_unit_closure (i : Cs.X centreSortJ) :
    (zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k))ᴴ *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        zeroAlgUnitBeside M xfer roots conj keep positive d hpc (k := k) =
      zeroAlgInclScale M xfer roots conj keep positive d hpc • 1 := by
  unfold zeroAlgSummand FrobCodeFamily.Coords.FrameResolution.openedProj
  simp only [Matrix.sum_mul, Matrix.mul_sum, zeroAlgUnitBeside, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hv : ∀ h, ((zeroAlgCode M xfer roots conj keep positive d hpc).ηᴴ *
      placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h *
        (zeroAlgCode M xfer roots conj keep positive d hpc).η) () () =
      zeroAlgInclScale M xfer roots conj keep positive d hpc * star ((ZW).code.η h ()) := by
    intro h
    have e := congrFun (congrFun (zeroAlgInclL_adj_unit M xfer roots conj keep positive d hpc) h) ()
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at e
    have hs : star (zeroAlgInclScale M xfer roots conj keep positive d hpc) =
        zeroAlgInclScale M xfer roots conj keep positive d hpc := by
      simp only [zeroAlgInclScale, star_mul', star_star]; ring
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    have hc := centreSlice_mul_unit M xfer roots conj keep positive d hpc h
    change ∑ a, star ((zeroAlgCode M xfer roots conj keep positive d hpc).η a ()) *
      (placeSlice (centreZeroAlgAct M xfer roots conj keep positive d hpc) h *
        (zeroAlgCode M xfer roots conj keep positive d hpc).η) a () = _
    simp only [hc]
    have e2 := congrArg star e
    rw [star_sum, star_mul', hs] at e2
    simp only [star_mul', star_star] at e2
    rw [← e2]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hz := R.sum_unit_smul_z centreSortJ i
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul]
  obtain ⟨⟩ := u
  obtain ⟨⟩ := v
  have e := congrFun (congrFun hz b) a
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at e
  rw [Matrix.one_apply]
  simp only [Prod.mk.injEq, and_true]
  calc _ = ∑ h, zeroAlgInclScale M xfer roots conj keep positive d hpc *
        star ((ZW).code.η h () * R.z centreSortJ h i b a) := Finset.sum_congr rfl fun h _ => by
          erw [hv h]
          rw [star_mul']
          ring
    _ = zeroAlgInclScale M xfer roots conj keep positive d hpc * star (if b = a then (1 : ℂ) else 0) := by
          rw [← e, star_sum, Finset.mul_sum]
          rfl
    _ = _ := by
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab, Ne.symm hab]

end SymPlGH.Paper.Section15Steps
