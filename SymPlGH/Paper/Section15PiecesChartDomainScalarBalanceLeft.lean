module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalance

/-!
# The numbered summands are left `𝒪`-linear when the numbered centre label is `𝒪`-central (Lemma 15.72, Step 8)

The left action of `α ∈ 𝒪` on `𝔄̲` is the left multiplication by `a(α)` (Lemma 15.58(vi)). The summand
`𝔭_j = Σ_h z_hᴴ ⊗ L_{ι̲ e_h}` then satisfies `𝔭_j (1 ⊗ l(α)) = Σ_y (Σ_h r_Z(α)_{y h} z_hᴴ) ⊗ L_{ι̲ e_y}` and
`(1 ⊗ l(α)) 𝔭_j = Σ_y (Σ_h l_Z(α)_{y h} z_hᴴ) ⊗ L_{ι̲ e_y}`, `l_Z`, `r_Z` the actions of `𝒪` on the bundle of the
centre (the lifted inclusion `ι̲` is a map of bimodules). So `𝔭_j` commutes with `1 ⊗ l(α)` when the label `j`,
`Σ_h z_hᴴ ⊗ e_h`, is `𝒪`-central: `Σ_h r_Z(α)_{y h} z_hᴴ = Σ_h l_Z(α)_{y h} z_hᴴ`.

* `lmulVecM`: the left multiplication by a vector; `lmulVecM_mul_lmulVecM`: `L_x L_a = L_{x a}`;
* `zeroAlg_bimL_eq`: `l(α) = L_{a(α)}`;
* `zeroAlgSummand_comm_bimL_of_central`: **`𝔭_j` commutes with `1 ⊗ l(α)`** for an `𝒪`-central label.

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: `𝔭_i` is a central idempotent); Lemma 15.58(vi).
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

open Matrix
open scoped Kronecker

/-- The left multiplication by a vector `x` for a product `m`: `y ↦ m (x ⊗ y)`. -/
def lmulVecM {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (x : H → ℂ) : Matrix H H ℂ :=
  ∑ l, x l • SymPlGH.Evaluation.Odd.Codes.placeSlice m l

theorem lmulVecM_apply {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (x : H → ℂ) (y z : H) :
    lmulVecM m x y z = ∑ l, x l * m y (l, z) := by
  simp only [lmulVecM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    SymPlGH.Evaluation.Odd.Codes.placeSlice, Matrix.submatrix_apply, id]

theorem lmulVecM_mulVec {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ) (x v : H → ℂ) :
    lmulVecM m x *ᵥ v = m *ᵥ (fun p => x p.1 * v p.2) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, lmulVecM_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem lmulVecM_add {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (x x' : H → ℂ) :
    lmulVecM m (x + x') = lmulVecM m x + lmulVecM m x' := by
  simp only [lmulVecM, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem lmulVecM_smul {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (c : ℂ) (x : H → ℂ) :
    lmulVecM m (c • x) = c • lmulVecM m x := by
  simp only [lmulVecM, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem lmulVecM_sum {H ι : Type} [Fintype H] [Fintype ι] (m : Matrix H (H × H) ℂ) (x : ι → H → ℂ) :
    lmulVecM m (∑ i, x i) = ∑ i, lmulVecM m (x i) := by
  simp only [lmulVecM, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- **`L_x L_a = L_{x a}`** for an associative product. -/
theorem lmulVecM_mul_lmulVecM {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ)
    (hassoc : m * SymPlGH.CopyPartition.multiplyFirstPair m = m * ((1 : Matrix H H ℂ) ⊗ₖ m)) (x a : H → ℂ) :
    lmulVecM m x * lmulVecM m a = lmulVecM m (m *ᵥ (fun p => x p.1 * a p.2)) := by
  ext y z
  simp only [Matrix.mul_apply, lmulVecM_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  have e : ∀ l l', ∑ y', m y (l, y') * m y' (l', z) = ∑ q, m y (q, z) * m q (l, l') := fun l l' =>
    (assoc_entry m hassoc y l l' z).symm
  have hL : ∑ y', ∑ l', ∑ l, x l * m y (l, y') * (a l' * m y' (l', z)) =
      ∑ l', ∑ l, x l * a l' * ∑ y', m y (l, y') * m y' (l', z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ q, ∑ l, ∑ l', m q (l, l') * (x l * a l') * m y (q, z) =
      ∑ l, ∑ l', x l * a l' * ∑ q, m y (q, z) * m q (l, l') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR, Finset.sum_comm]
  simp only [e]

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H


set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "mA" => (zeroAlgCode M xfer roots conj keep positive d hpc).m

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => centreWithProduct M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιL" => zeroAlgInclL M xfer roots conj keep positive d hpc

/-- The left action of `α ∈ 𝒪` on `𝔄̲`, on the coordinates of the code. -/
def zeroAlgBimL (α : (shoreFamily M).Tup bundleSort → ℂ) :
    Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ :=
  (BA).base.Λ.bim.l α

/-- The right action of `α ∈ 𝒪` on `𝔄̲`, on the coordinates of the code. -/
def zeroAlgBimR (α : (shoreFamily M).Tup bundleSort → ℂ) :
    Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ :=
  (BA).base.Λ.bim.r α

/-- The left action of `α ∈ 𝒪` on the bundle of the centre, on the coordinates of its code. -/
def centreBimL (α : (shoreFamily M).Tup bundleSort → ℂ) : Matrix ((ZW).code.H) ((ZW).code.H) ℂ :=
  (ZW).B.base.Λ.bim.l α

/-- The right action of `α ∈ 𝒪` on the bundle of the centre, on the coordinates of its code. -/
def centreBimR (α : (shoreFamily M).Tup bundleSort → ℂ) : Matrix ((ZW).code.H) ((ZW).code.H) ℂ :=
  (ZW).B.base.Λ.bim.r α

set_option maxHeartbeats 1600000 in
theorem inclL_bim (α : (shoreFamily M).Tup bundleSort → ℂ) :
    HMul.hMul ιL (centreBimL M xfer roots conj keep positive d hpc α) =
        HMul.hMul (zeroAlgBimL M xfer roots conj keep positive d hpc α) ιL ∧
    HMul.hMul ιL (centreBimR M xfer roots conj keep positive d hpc α) =
        HMul.hMul (zeroAlgBimR M xfer roots conj keep positive d hpc α) ιL :=
  by kernel_exact (zeroAlgInclL_spec M xfer roots conj keep positive d hpc).1 α

/-- **The left action of `α` on `𝔄̲` is the left multiplication by `a(α)`.** -/
theorem zeroAlg_bimL_eq (α : (shoreFamily M).Tup bundleSort → ℂ) :
    zeroAlgBimL M xfer roots conj keep positive d hpc α = lmulVecM mA (zeroAlgRel M xfer roots conj keep positive d hpc α) := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  rw [lmulVecM_mulVec]
  exact ((zeroAlg_unitMap_actions M xfer roots conj keep positive d hpc α x).1).symm

theorem zeroAlg_mul_rel (α : (shoreFamily M).Tup bundleSort → ℂ) (x : (zeroAlgCode M xfer roots conj keep positive d hpc).H → ℂ) :
    mA *ᵥ (fun p => x p.1 * zeroAlgRel M xfer roots conj keep positive d hpc α p.2) =
      zeroAlgBimR M xfer roots conj keep positive d hpc α *ᵥ x :=
  (zeroAlg_unitMap_actions M xfer roots conj keep positive d hpc α x).2

theorem zeroAlg_rel_mul (α : (shoreFamily M).Tup bundleSort → ℂ) (x : (zeroAlgCode M xfer roots conj keep positive d hpc).H → ℂ) :
    mA *ᵥ (fun p => zeroAlgRel M xfer roots conj keep positive d hpc α p.1 * x p.2) =
      zeroAlgBimL M xfer roots conj keep positive d hpc α *ᵥ x :=
  (zeroAlg_unitMap_actions M xfer roots conj keep positive d hpc α x).1

/-- The centre acts by the left multiplications by the columns of the lifted inclusion. -/
theorem centreZeroAlgActF_slice_eq (h : (ZW).code.H) :
    placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h =
      lmulVecM mA (ιL *ᵥ Pi.single h 1) := by
  have e : ιL *ᵥ Pi.single h 1 = fun l => ιL l h := by
    funext l; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [e]
  exact placeSlice_actionThrough (K := (ZW).code) (K' := zeroAlgCode M xfer roots conj keep positive d hpc) ιL mA h

theorem bim_col {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ι : Matrix A B ℂ)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) (hb : ι * Y = X * ι) (h : B) :
    X *ᵥ (ι *ᵥ Pi.single h 1) = ∑ y, Y y h • (ι *ᵥ Pi.single y 1) := by
  rw [Matrix.mulVec_mulVec, ← hb, ← Matrix.mulVec_mulVec]
  have e : Y *ᵥ Pi.single h 1 = ∑ y, Y y h • Pi.single y 1 := by
    funext y; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [e, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

/-- `ρ_h l(α) = Σ_y r_Z(α)_{y h} ρ_y`. -/
theorem centreSlice_mul_bimL (α : (shoreFamily M).Tup bundleSort → ℂ) (h : (ZW).code.H) :
    placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h * zeroAlgBimL M xfer roots conj keep positive d hpc α =
      ∑ y, (centreBimR M xfer roots conj keep positive d hpc α) y h •
        placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) y := by
  have hassoc := (zeroAlgCode M xfer roots conj keep positive d hpc).frob.assoc
  rw [centreZeroAlgActF_slice_eq, zeroAlg_bimL_eq, lmulVecM_mul_lmulVecM mA hassoc, zeroAlg_mul_rel,
    bim_col _ _ _ (inclL_bim M xfer roots conj keep positive d hpc α).2, lmulVecM_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lmulVecM_smul, centreZeroAlgActF_slice_eq]

/-- `l(α) ρ_h = Σ_y l_Z(α)_{y h} ρ_y`. -/
theorem bimL_mul_centreSlice (α : (shoreFamily M).Tup bundleSort → ℂ) (h : (ZW).code.H) :
    zeroAlgBimL M xfer roots conj keep positive d hpc α * placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h =
      ∑ y, (centreBimL M xfer roots conj keep positive d hpc α) y h •
        placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) y := by
  have hassoc := (zeroAlgCode M xfer roots conj keep positive d hpc).frob.assoc
  rw [centreZeroAlgActF_slice_eq, zeroAlg_bimL_eq, lmulVecM_mul_lmulVecM mA hassoc, zeroAlg_rel_mul,
    bim_col _ _ _ (inclL_bim M xfer roots conj keep positive d hpc α).1, lmulVecM_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lmulVecM_smul, centreZeroAlgActF_slice_eq]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered label `j` of the centre is `𝒪`-central**: `Σ_h r_Z(α)_{y h} z_hᴴ = Σ_h l_Z(α)_{y h} z_hᴴ`. -/
def CentreLabelOCentral (j : Cs.X centreSortJ) : Prop :=
  ∀ (α : (shoreFamily M).Tup bundleSort → ℂ) (y : (ZW).code.H),
    ∑ h, (centreBimR M xfer roots conj keep positive d hpc α) y h • (R.z centreSortJ h j)ᴴ =
      ∑ h, (centreBimL M xfer roots conj keep positive d hpc α) y h • (R.z centreSortJ h j)ᴴ

set_option maxHeartbeats 1600000 in
/-- **N2: the numbered summand `𝔭_j` commutes with the left action `1 ⊗ l(α)` of `𝒪`** when the label `j` is
`𝒪`-central. -/
theorem zeroAlgSummand_comm_bimL_of_central (j : Cs.X centreSortJ)
    (hj : CentreLabelOCentral M xfer roots conj keep positive d lxfer hpc R j) (α : (shoreFamily M).Tup bundleSort → ℂ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc α) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc α) *
        zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R j := by
  unfold zeroAlgSummand FrobCodeFamily.Coords.FrameResolution.openedProj
  rw [Finset.sum_mul, Finset.mul_sum]
  have e1 : ∀ h : (ZW).code.H, ((R.z centreSortJ h j)ᴴ ⊗ₖ placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc α) =
      ∑ y, (centreBimR M xfer roots conj keep positive d hpc α) y h •
        ((R.z centreSortJ h j)ᴴ ⊗ₖ placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) y) := by
    intro h
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, centreSlice_mul_bimL, gt_kron_sum]
    simp only [Matrix.kronecker_smul]
  have e2 : ∀ h : (ZW).code.H, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroAlgBimL M xfer roots conj keep positive d hpc α) *
      ((R.z centreSortJ h j)ᴴ ⊗ₖ placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h) =
      ∑ y, (centreBimL M xfer roots conj keep positive d hpc α) y h •
        ((R.z centreSortJ h j)ᴴ ⊗ₖ placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) y) := by
    intro h
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, bimL_mul_centreSlice, gt_kron_sum]
    simp only [Matrix.kronecker_smul]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e := congrArg (fun T => T ⊗ₖ placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) y) (hj α y)
  simp only [gt_sum_kron, Matrix.smul_kronecker] at e
  exact e

end Bundle

end SymPlGH.Paper.Section15Steps
