module

public import SymPlGH.Paper.Section15PiecesChartDomainScalarProj
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15BundlesProductsRealisable
public import SymPlGH.Paper.Section15StepsBundlesUnitObject

/-!
# The numbered summands are right `𝒪`-linear (Lemma 15.72, Step 8)

The right action of `α ∈ 𝒪` on the bundle `𝔄̲` of the grade-zero algebra is the right multiplication by
`a(α) = α · u̲` (Lemma 15.58(vi)); the centre acts by left multiplications (`centreZeroAlgAct`); left and right
multiplications commute by associativity. So every numbered summand `𝔭_i = Σ_h z_hᴴ ⊗ ρ_h` commutes with
`1 ⊗ r(α)` on `𝒩 ⊗ 𝔄̲`.

* `zeroAlg_unitMap_actions`: the two actions of `α` are the two multiplications by `a(α)`;
* `zeroAlgRMul`: the right multiplication by a vector; `zeroAlg_bimR_eq`: `r(α) = R_{a(α)}`;
* `placeSlice_comm_rmul_of_assoc`: a left multiplication commutes with a right multiplication;
* `zeroAlgSummand_comm_bimR`: **`𝔭_i` commutes with `1 ⊗ r(α)`**.

Paper: Lemma 15.72 (Step 8); Lemma 15.58(vi).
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

/-- The right multiplication by a vector `w` for a product `m`: `x ↦ m (x ⊗ w)`. -/
def rmulVecM {H : Type} [Fintype H] (m : Matrix H (H × H) ℂ) (w : H → ℂ) : Matrix H H ℂ :=
  Matrix.of fun y x => ∑ l, m y (x, l) * w l

theorem rmulVecM_mulVec {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ) (w x : H → ℂ) :
    rmulVecM m w *ᵥ x = m *ᵥ (fun p => x p.1 * w p.2) := by
  funext y
  simp only [rmulVecM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Associativity read on basis vectors: `m (m (e_l ⊗ x) ⊗ e_{l'}) = m (e_l ⊗ m (x ⊗ e_{l'}))`. -/
theorem assoc_entry {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ)
    (hassoc : m * SymPlGH.CopyPartition.multiplyFirstPair m = m * ((1 : Matrix H H ℂ) ⊗ₖ m))
    (y l x l' : H) : ∑ a, m y (a, l') * m a (l, x) = ∑ b, m y (l, b) * m b (x, l') := by
  have h := congrFun (congrFun hassoc y) (l, (x, l'))
  simp only [Matrix.mul_apply, SymPlGH.CopyPartition.multiplyFirstPair, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  rw [h, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- **A left multiplication commutes with a right multiplication** for an associative product. -/
theorem placeSlice_comm_rmul_of_assoc {H : Type} [Fintype H] [DecidableEq H] (m : Matrix H (H × H) ℂ)
    (hassoc : m * SymPlGH.CopyPartition.multiplyFirstPair m = m * ((1 : Matrix H H ℂ) ⊗ₖ m)) (l : H) (w : H → ℂ) :
    SymPlGH.Evaluation.Odd.Codes.placeSlice m l * rmulVecM m w =
      rmulVecM m w * SymPlGH.Evaluation.Odd.Codes.placeSlice m l := by
  ext y x
  simp only [Matrix.mul_apply, rmulVecM, SymPlGH.Evaluation.Odd.Codes.placeSlice, Matrix.of_apply,
    Matrix.submatrix_apply, id, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l' _ => ?_
  have e := assoc_entry m hassoc y l x l'
  calc ∑ b, m y (l, b) * (m b (x, l') * w l') = (∑ b, m y (l, b) * m b (x, l')) * w l' := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ a, m y (a, l') * m a (l, x)) * w l' := by rw [e]
    _ = ∑ a, m y (a, l') * w l' * m a (l, x) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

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

/-- The image `a(α) = α · u̲` of `α ∈ 𝒪` in the bundle of the grade-zero algebra. -/
def zeroAlgRel (α : (shoreFamily M).Tup bundleSort → ℂ) : (BA).L → ℂ :=
  (zeroAlgFl M xfer roots conj keep positive d hpc * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α

/-- **The two actions of `α ∈ 𝒪` on `𝔄̲` are the two multiplications by `a(α)`** (Lemma 15.58(vi)). -/
theorem zeroAlg_unitMap_actions (α : (shoreFamily M).Tup bundleSort → ℂ) (x : (BA).L → ℂ) :
    mA *ᵥ (fun p => zeroAlgRel M xfer roots conj keep positive d hpc α p.1 * x p.2) = (BA).base.Λ.bim.l α *ᵥ x ∧
    mA *ᵥ (fun p => x p.1 * zeroAlgRel M xfer roots conj keep positive d hpc α p.2) = (BA).base.Λ.bim.r α *ᵥ x := by
  have hu0 : IsLiftedVector (unitBundle M xfer roots conj keep positive d hpc).base
      ((unitBundle M xfer roots conj keep positive d hpc).X.inclᴴ *ᵥ fun _ => 1)
      (unitBundleLift M xfer roots conj keep positive d hpc) :=
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  rw [unitRange_incl_ones M xfer roots conj keep positive d hpc] at hu0
  have hul := liftedVector_of_lift (zeroAlgFl_spec M xfer roots conj keep positive d hpc) hu0
  have hL0 := (zeroAlgCode M xfer roots conj keep positive d hpc).supp.leftUnit
  have hR0 := (zeroAlgCode M xfer roots conj keep positive d hpc).supp.rightUnit
  have hLx : ∀ y : (BA).L → ℂ, (zeroAlgMl M xfer roots conj keep positive d hpc *
      (zeroAlgU M xfer roots conj keep positive d hpc)ᴴ) *ᵥ
      (fun p => ((zeroAlgFl M xfer roots conj keep positive d hpc * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        (shoreFamily M).frameUnit bundleSort) p.1 * y p.2) = y := by
    intro y
    rw [← insertLeftUnit_mulVec_vec, Matrix.mulVec_mulVec]
    exact (congrArg (fun A => A *ᵥ y) hL0).trans (Matrix.one_mulVec y)
  have hRx : ∀ y : (BA).L → ℂ, (zeroAlgMl M xfer roots conj keep positive d hpc *
      (zeroAlgU M xfer roots conj keep positive d hpc)ᴴ) *ᵥ
      (fun p => y p.1 * ((zeroAlgFl M xfer roots conj keep positive d hpc *
        unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ (shoreFamily M).frameUnit bundleSort) p.2) = y := by
    intro y
    rw [← insertRightUnit_mulVec_vec, Matrix.mulVec_mulVec]
    exact (congrArg (fun A => A *ᵥ y) hR0).trans (Matrix.one_mulVec y)
  exact unitMap_actions (zeroAlgMl M xfer roots conj keep positive d hpc) (zeroAlgU M xfer roots conj keep positive d hpc)
    (productLift_adj_left (zeroAlgU_spec M xfer roots conj keep positive d hpc))
    (productLift_adj_right (zeroAlgU_spec M xfer roots conj keep positive d hpc))
    (fun η => (zeroAlgMl_spec M xfer roots conj keep positive d hpc).1 η) _ hul.1 hLx hRx α x

/-- **The right action of `α` on `𝔄̲` is the right multiplication by `a(α)`.** -/
theorem zeroAlg_bimR_eq (α : (shoreFamily M).Tup bundleSort → ℂ) :
    (BA).base.Λ.bim.r α = rmulVecM mA (zeroAlgRel M xfer roots conj keep positive d hpc α) := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  rw [rmulVecM_mulVec]
  exact ((zeroAlg_unitMap_actions M xfer roots conj keep positive d hpc α x).2).symm

/-- The centre acts on `𝔄̲` by left multiplications, which commute with every right multiplication. -/
theorem centreZeroAlgActF_slice_comm_rmul (h : ((Fp).code centreSortJ).H) (w : (BA).L → ℂ) :
    placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h * rmulVecM mA w =
      rmulVecM mA w * placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h := by
  have hassoc := (zeroAlgCode M xfer roots conj keep positive d hpc).frob.assoc
  have e : placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h =
      ∑ l, zeroAlgInclL M xfer roots conj keep positive d hpc l h • placeSlice mA l :=
    placeSlice_actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
      (K' := zeroAlgCode M xfer roots conj keep positive d hpc) (zeroAlgInclL M xfer roots conj keep positive d hpc) mA h
  rw [e, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, placeSlice_comm_rmul_of_assoc mA hassoc l w]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered summand `𝔭_i` commutes with every right multiplication beside `𝒩`.** -/
theorem zeroAlgSummand_comm_rmul (i : Cs.X centreSortJ) (w : (BA).L → ℂ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rmulVecM mA w) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ rmulVecM mA w) * zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i := by
  unfold zeroAlgSummand FrobCodeFamily.Coords.FrameResolution.openedProj
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    centreZeroAlgActF_slice_comm_rmul M xfer roots conj keep positive d lxfer hpc h w]

/-- **N1: the numbered summand `𝔭_i` commutes with the right action `1 ⊗ r(α)` of `𝒪`.** -/
theorem zeroAlgSummand_comm_bimR (i : Cs.X centreSortJ) (α : (shoreFamily M).Tup bundleSort → ℂ) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          (show Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
            (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ from (BA).base.Λ.bim.r α)) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          (show Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H
            (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ from (BA).base.Λ.bim.r α)) * zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i := by
  have h := zeroAlgSummand_comm_rmul M xfer roots conj keep positive d lxfer hpc R i
    (zeroAlgRel M xfer roots conj keep positive d hpc α)
  rw [← zeroAlg_bimR_eq] at h
  exact h

end Bundle

end SymPlGH.Paper.Section15Steps
