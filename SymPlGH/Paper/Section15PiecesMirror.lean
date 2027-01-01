module

public import SymPlGH.Paper.Section15PiecesMirrorMatch
public import SymPlGH.Paper.Section15PiecesMirrorTotals
public import SymPlGH.Paper.Section15PiecesMirrorDegree
public import SymPlGH.Paper.Section15PiecesEndRealisable

/-!
# The reverse transport of cuts from the forward transport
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
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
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

variable (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "InC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R O
set_option quotPrecheck false in
set_option hygiene false in
local notation "AtC" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit
set_option quotPrecheck false in
set_option hygiene false in
local notation "MulN" => regAlgProd (frobRegAlg R)

local notation "cP" => R.carrierPass V₀

include hper in
/-- In the printed family, the forward conclusion of 15.72(i) implies
the reverse one. The sum over labels of the two closures gives equal
degrees at every atom of 𝒞. -/
theorem rightLeftAt_of_leftRightAt (dd : ℂ) (hr : dd ≠ 0)
    (hR : ∀ x, Codes.ptrR (G₀ x) = dd • leftMulR (frobRegAlg R) (LE (G₀ x)))
    (hL : ∀ x, Codes.ptrL (cP * G₀ x * (cP)ᴴ) = dd • leftMulR (frobRegAlg R) (RE (G₀ x)))
    (hlr : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x) :
    ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x := by
  have hreal : ∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z → InC z :=
    fun z hz => realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
  have hlc := fun x => hreal _ (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hrc := fun x => hreal _ (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hs := mirror_totals M xfer roots conj keep positive d lxfer hpc R dd hr hR hL
  refine mirror_of_degrees M xfer roots conj keep positive d lxfer hpc R O hlr hrc ?_ ?_
  · intro i hi x hn
    rw [mirror_atom_left M xfer roots conj keep positive d lxfer hpc R O hi x (hlc x), ite_eq_right hn]
  · intro i hi
    exact mirror_degree M xfer roots conj keep positive d lxfer hpc R O hlc hrc hs hi
end SymPlGH.Paper.Section15Steps

