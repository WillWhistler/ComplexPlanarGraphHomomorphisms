module

public import SymPlGH.Paper.Section15PiecesChartInsertChain
public import SymPlGH.Paper.Section15PiecesChartDomainAppend

/-!
# Lemma 15.75 · Carrying a family of maps along a word chain

A family satisfying the one-piece rule at the successive cuts also satisfies
the string rule. Surjectivity and uniqueness then identify its inverse image.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "SR" => StrRelW M xfer roots conj keep positive d lxfer hpc R
local notation "ORel" => OneRelW M xfer roots conj keep positive d lxfer hpc R
local notation "InvT" => InvTransport M xfer roots conj keep positive d lxfer hpc hper R
local notation "InvW" => InvTransportW M xfer roots conj keep positive d lxfer hpc hper R

/-- A family of maps compatible with transport through one piece is compatible along any chain of cuts. -/
theorem chart_transport_rel_of_one (O : OuterOpening (shoreFamily M)) {U V : List Obj}
    (G : (Fin k → ℂ) → Matrix (LL k V) (LL k U) ℂ)
    (hG : ∀ {e}, Cp e → NC O e → G e ∈ (Kc e).maps U V)
    (hone : ∀ (x : Cs.X pieceSort) {e f}, Cp e → NC O e → Cp f → NC O f →
      LC e (Pr x) = RC f (Pr x) → ORel x U V e (G e) (G f))
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    (hch : WC O xs e f) : SR xs U V e (G e) (G f) := by
  induction xs generalizing e with
  | nil =>
    have hfe : f = e := hch
    subst f
    exact strW_nil M xfer roots conj keep positive d lxfer hpc R e (G e)
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R hc (hG hc hC)).1
  | cons x xs ih =>
    obtain ⟨e',he',_,hcut,_,_,_,hA',htail⟩ := hch
    exact strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut
      (hG he' hA'.1) (hone x hc hC he' hA'.1 hcut) (ih he' hA'.1 htail)

/-- The inverse reading takes a transported map back to its given input. -/
theorem chart_transport_eq_of_rule (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (τ : CalcReading (Kc e) (Kc f)) (xs : List (Cs.X pieceSort))
    (hch : WC O xs e f) (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ)
    {U V : List Obj} {g b : Matrix (LL k V) (LL k U) ℂ}
    (hg : g ∈ (Kc e).maps U V) (hb : b ∈ (Kc f).maps U V)
    (hrel : SR xs U V e g b) : τ.τ U V b = g := by
  obtain ⟨b',hb',heq⟩ := hinv.2.1 U V g hg
  have hr := hiw U V b' hb'
  rw [heq] at hr
  have hbb := chart_insert_chain_unique M xfer roots conj keep positive d lxfer hpc hper R O
    hc hch hb hb' hrel hr
  exact (congrArg (τ.τ U V) hbb).trans heq

end SymPlGH.Paper.Section15Steps
