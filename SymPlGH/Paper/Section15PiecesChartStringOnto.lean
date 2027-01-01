module

public import SymPlGH.Paper.Section15PiecesChartStringRangeBlock
public import SymPlGH.Paper.Section15PiecesChartStringAbsorb
public import SymPlGH.Paper.Section15PiecesChartStringCover
public import SymPlGH.Paper.Section15PiecesChartStringReady
public import SymPlGH.Paper.Section15PiecesChartStringOntoNil

/-!
# Lemma 15.75 · Surjectivity of a chart by induction on its string
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)


set_option quotPrecheck false in
set_option hygiene false in
local notation "SU" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qs" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cw" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pd" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cs₀" => stringCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sr" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ss" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "VV" => fun n => liftL M xfer roots conj keep positive d hpc k (Zw n) → ℂ

set_option quotPrecheck false in
set_option hygiene false in
local notation "EK" => fun (e : Fin k → ℂ) (n : ℕ) => leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GU" => fun x e => leftCut M xfer roots conj keep positive d lxfer hpc R e (Pr x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => R.carrierPass (V₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ku" => fun n j => SU n (Uw (Zw n) j)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GC" => fun x e n => (GU) x e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => fun x n => Pr x ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IT" => fun n => (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rp" => fun e xs => (EK) e (List.length xs) * Ps xs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vim" => chartSplitRange M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "FL" => fun (i : Fin k) => leftMulR (frobRegAlg R) (Pi.single i 1)

set_option quotPrecheck false in
set_option hygiene false in
local notation "RF" => fun B i => chartRightFactor (CC) B ((FL) i)

set_option quotPrecheck false in
set_option hygiene false in
local notation "AA" => fun n w => afterP (CC) (Pd (Zw n)) w ((Ku) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DL" => fun x e xs => (GC) x e (List.length xs) * AD (Ps xs)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ER" => fun x xs => (GG) x (List.length xs) * AD (Ps xs)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zc" => fun n => (Fin k × (Tn) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cb" => chartStringBlock (CC)

set_option maxHeartbeats 1600000 in
/-- Every operator supported on the cut and commuting with the right numbering
action comes from the chart, along any chain of onto one-letter charts. -/
theorem chart_range_onto (xs : List (Cs.X pieceSort)) {e : Fin k → ℂ} (hc : CP e)
    (h : ChartStringReady M xfer roots conj keep positive d lxfer hpc R xs e)
    (X : Matrix ((Zc) xs.length) ((Zc) xs.length) ℂ)
    (h1 : (Rp) e xs * X = X) (h2 : X * (Rp) e xs = X)
    (hr : ∀ z, X * Rt xs.length z = Rt xs.length z * X) :
    ∃ v, Sch e xs v = X := by
  induction xs generalizing e with
  | nil =>
    exact chart_string_onto_nil M xfer roots conj keep positive d lxfer hpc R e X h1 hr
  | cons x xs ih =>
    rw [ChartStringReady] at h
    obtain ⟨hon, f, ⟨hf, _, hee⟩, hready⟩ := h
    obtain ⟨ha,hb,ht⟩ := chart_string_absorb M xfer roots conj keep positive d lxfer hpc R x xs hc hf hee
    have h3 : X * Ps (x :: xs) = X := by
      calc
        _ = (X * (Rp) e (x :: xs)) * Ps (x :: xs) := by rw [h2]
        _ = X := by
          dsimp only
          rw [Matrix.mul_assoc X, Matrix.mul_assoc, chart_pieceString_idem]
          exact h2
    have hL := chart_split_left M xfer roots conj keep positive d lxfer hpc R e x xs
    rw [hL] at h1 h2
    have hm := chart_string_cover (CC) (R.carrierPass_unitary _)
      ((Rp) f xs) (Rt xs.length) (doubledSplit xs.length)
      (Vim e x xs) ((DL) x e xs) ((ER) x xs) ha hb
      (fun A K hK => by
        obtain ⟨v,rfl⟩ := ih hf hready K hK.1 hK.2.1 hK.2.2
        exact chart_range_block M xfer roots conj keep positive d lxfer hpc R x xs hc hf hee hon hb ht A v)
      X h1 h2 hr h3
    obtain ⟨v,hv⟩ := hm
    refine ⟨v,hv.trans ?_⟩
    ext a b
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

end SymPlGH.Paper.Section15Steps

