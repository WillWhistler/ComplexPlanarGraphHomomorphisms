module

public import SymPlGH.Paper.Section15PiecesChartDomainTransportCore
public import SymPlGH.Paper.Section15PiecesChartDomainTransportOne

/-!
# Lemma 15.75 · Transport of the chart domain along a string

The domain projection with fixed pair labels satisfies the word rule.
The inverse reading therefore takes the projection at the final cut
to the projection with the same labels at the initial cut.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "SR" => StrRelW M xfer roots conj keep positive d lxfer hpc R
local notation "InvT" => InvTransport M xfer roots conj keep positive d lxfer hpc hper R
local notation "InvW" => InvTransportW M xfer roots conj keep positive d lxfer hpc hper R

include hper in
/-- A domain with fixed pair labels satisfies the transport rule along every word chain. -/
theorem chart_domain_transport_rel (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (xs : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (n : ℕ) (p : Fin n → PA) : SR xs (zw n) (zw n) e (DP e n p) (DP f n p) :=
  chart_transport_rel_of_one M xfer roots conj keep positive d lxfer hpc hper R O
    (U := zw n) (V := zw n) (fun a => DP a n p)
    (fun {_} ha hA => stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
      O ha hA n p)
    (fun x {_ _} ha hA hb hB hr => chart_domain_transport_one M xfer roots conj keep positive d lxfer
      hpc hper R O x ha hA hb hB hr n p) xs hc hC hch

/-- The inverse reading keeps the pair labels of every string domain. -/
theorem chart_domain_transport (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ) (n : ℕ) (p : Fin n → PA) :
    τ.τ (zw n) (zw n) (DP f n p) = DP e n p :=
  chart_transport_eq_of_rule M xfer roots conj keep positive d lxfer hpc hper R O hc τ xs hch hinv hiw
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p)
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF n p)
    (chart_domain_transport_rel M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs hch n p)

/-- In the carried signed coordinates the final projection reads as the initial one. -/
theorem chart_domain_transport_omega (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f))
    (xs : List (Cs.X pieceSort)) (hch : WC O xs e f) (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ)
    (n : ℕ) (p : Fin n → PA) :
    (ω.carried τ).ω (zw n) (zw n) (DP f n p) = ω.ω (zw n) (zw n) (DP e n p) := by
  rw [carried_omega, chart_domain_transport M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF τ xs hch hinv hiw]

/-- In split coordinates the domain of the concatenation is the balanced product of the first
domain with the inverse reading of the second. -/
theorem chart_domain_append_transport (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ)
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) :
    (DP e (xs ++ ys).length (chartAppendPairs xs ys p p')).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ (zw ys.length) (zw ys.length) (DP f ys.length p')) := by
  rw [chart_domain_transport M xfer roots conj keep positive d lxfer hpc hper R O hc hC hf hF τ xs hch hinv hiw]
  exact chart_domain_append M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs ys p p'

end SymPlGH.Paper.Section15Steps
