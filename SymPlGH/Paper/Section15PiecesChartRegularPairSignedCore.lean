module

public import SymPlGH.Paper.Section15PiecesChartRegularPairWord
public import SymPlGH.Paper.Section15PiecesChartSummandDimCalc
public import SymPlGH.Paper.Section15PiecesLiftCrossWords

/-!
# Products of word maps read in signed coordinates

The cut of a tensor of two word maps is their product over the numbering.
This lets the signed reading evaluate compositions and tensors directly
on words, before making a choice of basis in a summand.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace ChartRegularPair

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => wordCrossB M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)
set_option quotPrecheck false in
set_option hygiene false in
local notation "IK" => (1 : Matrix (Fin k) (Fin k) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (ω : CutSignedCoords (CL e))
  (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List LO, Rt W e = Lf W e)
  {U V W U' V' : List LO}

include he in
private theorem comp_cut (f : Matrix (WL V) (WL U) ℂ) (g : Matrix (WL W) (WL V) ℂ) :
    COK e (g * f) = COK e g * COK e f := by
  unfold cutOneKron
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g),
    ← wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e g, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Lf W e), wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he,
    wordOneKron_mul_wordOneKron]

include he hc hC in
/-- Tensoring cut word maps is compatible with the cut of their tensor. -/
theorem tensor_cut (f : Matrix (WL U') (WL U) ℂ) (g : Matrix (WL V') (WL V) ℂ) :
    COK e (WT f g) = LWP (COK e f) (COK e g) := by
  have h := liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R he hc hC
    (U := U) (U' := U) (V := V) (V' := V) (g := 1) (g' := 1) (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, Matrix.mul_one, liftWordProd_one, Matrix.mul_one] at h
  unfold cutOneKron
  rw [wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e f,
    wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R e g,
    liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R _ _ _ _
      (fun w => wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U e w)
      (fun z => (wordLeft_one_kron_comm M xfer roots conj keep positive d lxfer hpc R z g).symm),
    liftWordProd_one_kron_both, h, wordLeft_one_kron_comm]

/-- A word map in the cut calculus, with its matrix in signed coordinates. -/
def Reads (f : Matrix (WL V) (WL U) ℂ) (a : Matrix (ω.S V) (ω.S U) ℂ) : Prop :=
  COK e f ∈ (CL e).maps U V ∧ ω.ω U V (COK e f) = a

variable {M xfer roots conj keep positive d lxfer hpc hper R ω}

/-- A map of the lifts up to nonzero scalar determines a signed reading. -/
theorem reads_of_smul (ω : CutSignedCoords (CL e)) (f : Matrix (WL V) (WL U) ℂ)
    (h : ∃ c : ℂ, c ≠ 0 ∧ IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R (IK ⊗ₖ (c • f))) :
    Reads M xfer roots conj keep positive d lxfer hpc hper R ω f (ω.ω U V (COK e f)) := by
  obtain ⟨c, hc, hm⟩ := h
  have hm' : COK e (c • f) ∈ (CL e).maps U V := Submodule.subset_span ⟨_, hm, rfl⟩
  have hx := Submodule.smul_mem _ c⁻¹ hm'
  unfold cutOneKron at hx
  rw [Matrix.kronecker_smul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at hx
  exact ⟨hx, rfl⟩

set_option quotPrecheck false in
set_option hygiene false in
local notation "Read" => Reads M xfer roots conj keep positive d lxfer hpc hper R ω

/-- The identity is read as the identity. -/
theorem reads_id (ω : CutSignedCoords (CL e)) (U : List LO) :
    Reads M xfer roots conj keep positive d lxfer hpc hper R ω
      (1 : Matrix (WL U) (WL U) ℂ) (1 : Matrix (ω.S U) (ω.S U) ℂ) := by
  have h : COK e (1 : Matrix (WL U) (WL U) ℂ) = (CL e).idm U := by
    rw [cutOneKron, Matrix.one_kronecker_one, Matrix.mul_one]
    rfl
  unfold Reads
  rw [h]
  exact ⟨cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e U, ω.id U⟩

/-- The crossing is read as the signed exchange. -/
theorem reads_cross (ω : CutSignedCoords (CL e)) (U V : List LO) :
    Reads M xfer roots conj keep positive d lxfer hpc hper R ω (WC U V)
      ((superSwap (ω.par U) (ω.par V)).submatrix (ω.split V U) (ω.split U V)) := by
  have hv : LWC U V = IK ⊗ₖ WC U V := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rfl
  have h : COK e (WC U V) = (CL e).cross U V := by
    rw [cutOneKron, ← hv]
    rfl
  unfold Reads
  rw [h]
  exact ⟨Submodule.subset_span ⟨_,
    isWordLiftMap_liftWordCross M xfer roots conj keep positive d lxfer hpc hper R U V, rfl⟩,
    ω.cross U V⟩

include he in
theorem Reads.comp {f : Matrix (WL V) (WL U) ℂ} {g : Matrix (WL W) (WL V) ℂ}
    {a : Matrix (ω.S V) (ω.S U) ℂ} {b : Matrix (ω.S W) (ω.S V) ℂ}
    (hg : Read g b) (hf : Read f a) : Read (g * f) (b * a) := by
  unfold Reads
  rw [comp_cut M xfer roots conj keep positive d lxfer hpc R he]
  refine ⟨cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R he hf.1 hg.1, ?_⟩
  rw [ω.comp _ _ hf.1 hg.1, hf.2, hg.2]

include he hc hC in
theorem Reads.tensor {f : Matrix (WL U') (WL U) ℂ} {g : Matrix (WL V') (WL V) ℂ}
    {a : Matrix (ω.S U') (ω.S U) ℂ} {b : Matrix (ω.S V') (ω.S V) ℂ}
    (hf : Read f a) (hg : Read g b) :
    Read (WT f g) ((a ⊗ₖ b).submatrix (ω.split U' V') (ω.split U V)) := by
  unfold Reads
  rw [tensor_cut M xfer roots conj keep positive d lxfer hpc R he hc hC]
  refine ⟨cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R he hc hC hf.1 hg.1, ?_⟩
  have h := ω.prod _ _ hf.1 hg.1
  rw [hf.2, hg.2] at h
  exact h

theorem Reads.eq {f g : Matrix (WL V) (WL U) ℂ} {a b : Matrix (ω.S V) (ω.S U) ℂ}
    (hf : Read f a) (hg : Read g b) (heq : f = g) : a = b :=
  hf.2.symm.trans ((congrArg (fun X => ω.ω U V (COK e X)) heq).trans hg.2)

end SymPlGH.Paper.Section15Steps.ChartRegularPair

