module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15ChartDomainCalc
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# The domain of a string in the calculus of the lifts

Naturality of multiplication by a cut in the numbered algebra passes from the individual
bundles to words. This gives the agreement needed for closure under balanced products.
The domain projection of a string is thus a map of the calculus and its signed reading
splits into the readings of the individual factors.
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
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

private theorem chart_passNil_natural (L : Matrix (Fin k) (Fin k) ℂ) :
    MatrixPassNatural (passNil (k := k)) passNil L := by
  unfold MatrixPassNatural
  ext ⟨⟨⟩,i⟩ ⟨j,⟨⟩⟩
  simp [passNil, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

/-- The actions of an element of the numbered algebra agree on the lift of every word. -/
theorem chart_word_agree_of_inNumberedC (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e) (W : List Obj) :
    wordRight M xfer roots conj keep positive d lxfer hpc R W e =
      wordLeft M xfer roots conj keep positive d lxfer hpc R W e := by
  obtain ⟨hc, hB⟩ := (inNumberedC_iff M xfer roots conj keep positive d lxfer Wc R O e).mp hC
  have hp : MatrixPassNatural (wordPass M xfer roots conj keep positive d lxfer hpc R W)
      (wordPass M xfer roots conj keep positive d lxfer hpc R W) (leftMulR (frobRegAlg R) e) := by
    induction W with
    | nil =>
      rw [wordPass_nil]
      exact chart_passNil_natural _
    | cons B W ih =>
      rw [wordPass_cons, passComp_eq_successive]
      exact MatrixPassNatural.successiveCarrier (hB B) ih
  exact (agree_iff_passNatural R (liftWordCarrier M xfer roots conj keep positive d lxfer hpc W) e hc).mpr hp

/-- The balanced product of the chart domains is a map of the calculus at the cut. -/
theorem stringDomainProj_mem_cutLiftCalc (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n p ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps (zw n) (zw n) := by
  induction n with
  | zero => exact cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []
  | succ n ih =>
    exact cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1
      (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC)
      (chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (p 0).1 (p 0).2)
      (ih fun t => p t.succ)

/-- The domain of the empty string reads as the identity. -/
theorem chart_string_domain_omega_nil {e : Fin k → ℂ}
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (p : Fin 0 → Cs.X centreSortJ × Cs.X centreSortJ) :
    ω.ω (zw 0) (zw 0) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e 0 p) = 1 :=
  ω.id []

/-- Signed coordinates carry the balanced product to the Kronecker product through the splitting. -/
theorem chart_string_domain_omega_succ (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (n : ℕ) (p : Fin (n + 1) → Cs.X centreSortJ × Cs.X centreSortJ) :
    ω.ω (zw (n + 1)) (zw (n + 1))
        (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e (n + 1) p) =
      (ω.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e (p 0).1 (p 0).2).submatrix
          (sL (Z₀)) (sL (Z₀))) ⊗ₖ
        ω.ω (zw n) (zw n) (stringDomainProj M xfer roots conj keep positive d lxfer hpc R e n fun t => p t.succ)).submatrix
        (ω.split [Z₀] (zw n)) (ω.split [Z₀] (zw n)) :=
  ω.prod (X := [Z₀]) (X' := [Z₀]) (Y := zw n) (Y' := zw n) _ _
    (chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (p 0).1 (p 0).2)
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n fun t => p t.succ)

end SymPlGH.Paper.Section15Steps
