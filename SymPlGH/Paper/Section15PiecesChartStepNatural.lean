module

public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesChartStepCross
public import SymPlGH.Paper.Section15PiecesChartStepProd

/-!
# Naturality of the first crossing for a map of a cut

A map of the calculus at a cut passes a single bundle. For a generator the left
cut on the source side of the crossing is the right cut on its target side,
by agreement on words. The identity then extends by linearity to the span.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

/-- The crossing acts trivially on the numbering, so it intertwines the left actions. -/
private theorem chart_step_cross_left (U V : List Obj) (e : Fin k → ℂ) :
    liftWordCross M xfer roots conj keep positive d hpc (k := k) U V *
        wordLeft M xfer roots conj keep positive d lxfer hpc R (U ++ V) e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R (V ++ U) e *
        liftWordCross M xfer roots conj keep positive d hpc (k := k) U V := by
  unfold wordLeft
  rw [liftWordCross_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The crossing with a single bundle intertwines the maps of the calculus at a cut. -/
theorem chart_cutLiftCalc_pass (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (U U' : List Obj) (Z : Obj) (A : Matrix (LL U') (LL U) ℂ)
    (hA : A ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps U U') :
    liftWordCross M xfer roots conj keep positive d hpc U' [Z] *
        liftWordProd M xfer roots conj keep positive d lxfer hpc R A (1 : Matrix (LL [Z]) (LL [Z]) ℂ) =
      liftWordProd M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL [Z]) (LL [Z]) ℂ) A *
        liftWordCross M xfer roots conj keep positive d hpc U [Z] := by
  have he := chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, hg, rfl⟩ := h
    rw [liftWordProd_mul_one, liftWordProd_one_mul, ← wordLeft_append, ← he U', ← wordRight_append,
      he ([Z] ++ U'), ← Matrix.mul_assoc, chart_step_cross_left, Matrix.mul_assoc,
      hg.2.2.2 Z, Matrix.mul_assoc]
  | zero => rw [liftWordProd_zero_left, liftWordProd_zero_right, Matrix.mul_zero, Matrix.zero_mul]
  | add _ _ _ _ ha hb =>
    rw [liftWordProd_add_left, liftWordProd_add_right, Matrix.mul_add, Matrix.add_mul, ha, hb]
  | smul _ _ _ ha =>
    rw [liftWordProd_smul_left, liftWordProd_smul_right, Matrix.mul_smul, Matrix.smul_mul, ha]

local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "CP" => R.carrierPass (bundleJointCarrier lxfer Wc Z₀)

/-- In the coordinates of the first letter, the action after the letter is intertwined
with the action on the remaining word by the first crossing. -/
theorem chart_step_natural (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e) (n : ℕ)
    (A : Matrix (LL (zw n)) (LL (zw n)) ℂ)
    (hA : A ∈ (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw n) (zw n)) :
    chartStepAfter CP A * chartStepPass (Fin k) (XX n) =
      chartStepPass (Fin k) (XX n) * (A ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ)) := by
  rw [← chart_step_cross M xfer roots conj keep positive d hpc (k := k) n,
    ← chart_step_prod_output_one M xfer roots conj keep positive d lxfer hpc R n A,
    ← chart_step_prod_input M xfer roots conj keep positive d lxfer hpc R n A,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    chart_cutLiftCalc_pass M xfer roots conj keep positive d lxfer hpc hper R O hC (zw n) (zw n) Z₀ A hA]

include hper in
/-- The domain projection of the remaining string satisfies the first crossing equation. -/
theorem chart_step_natural_domain (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    chartStepAfter CP (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n p) *
        chartStepPass (Fin k) (XX n) =
      chartStepPass (Fin k) (XX n) *
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n p ⊗ₖ
          (1 : Matrix (Z₀).L (Z₀).L ℂ)) :=
  chart_step_natural M xfer roots conj keep positive d lxfer hpc hper R O hC n _
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p)

end SymPlGH.Paper.Section15Steps
