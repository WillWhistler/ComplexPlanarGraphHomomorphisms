module

public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem

/-!
# Testing a transported column on the fixed domain

Surjectivity gives a preimage of the proposed column. Injectivity and
preservation of composition show that this preimage is fixed by the
domain projection. Its difference from the given column is therefore
an admissible test.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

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
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "Q₁" => DP f ys.length p'

/-- A transported map from the unit in the domain is determined by
pairings against all transported maps in that domain. -/
theorem chart_close_ext (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hf : Cp f) (hF : NC O f) (τ : CalcReading (Kc e) (Kc f)) {xs : List (Cs.X pieceSort)}
    (hτ : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (ys : List (Cs.X pieceSort)) (p' : Fin ys.length → PA)
    (n t : Matrix (LL k V₁) (LL k []) ℂ)
    (hn : n ∈ (Kc f).maps [] V₁) (ht : t ∈ (Kc e).maps [] V₁)
    (hfn : Q₁ * n = n) (hft : τ.τ V₁ V₁ Q₁ * t = t)
    (hpair : ∀ b ∈ (Kc f).maps [] V₁, Q₁ * b = b →
      (τ.τ [] V₁ b)ᴴ * τ.τ [] V₁ n = (τ.τ [] V₁ b)ᴴ * t) :
    τ.τ [] V₁ n = t := by
  have hQ := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF
    ys.length p'
  obtain ⟨b, hb, hbt⟩ := hτ.2.1 [] V₁ t ht
  have hfix : Q₁ * b = b := by
    have hm := cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.1 hb hQ
    refine sub_eq_zero.mp (τ.inj _ (((Kc f).maps [] V₁).sub_mem hm hb) ?_)
    rw [map_sub, τ.comp _ _ hb hQ, hbt, hft, sub_self]
  have h := hpair (n - b) (((Kc f).maps [] V₁).sub_mem hn hb) (by rw [Matrix.mul_sub, hfn, hfix])
  rw [map_sub, hbt] at h
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.mul_sub, h, sub_self]

/-- The scalar inner products in signed coordinates suffice for the same comparison. -/
theorem chart_close_ext_signed (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) {xs : List (Cs.X pieceSort)}
    (hτ : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (ys : List (Cs.X pieceSort)) (p' : Fin ys.length → PA)
    (n t : Matrix (LL k V₁) (LL k []) ℂ)
    (hn : n ∈ (Kc f).maps [] V₁) (ht : t ∈ (Kc e).maps [] V₁)
    (hfn : Q₁ * n = n) (hft : τ.τ V₁ V₁ Q₁ * t = t)
    (hdot : ∀ b ∈ (Kc f).maps [] V₁, Q₁ * b = b →
      star (stringColOf (ω.ω [] V₁ (τ.τ [] V₁ b))) ⬝ᵥ stringColOf (ω.ω [] V₁ (τ.τ [] V₁ n)) =
        star (stringColOf (ω.ω [] V₁ (τ.τ [] V₁ b))) ⬝ᵥ stringColOf (ω.ω [] V₁ t)) :
    τ.τ [] V₁ n = t := by
  refine chart_close_ext M xfer roots conj keep positive d lxfer hpc hper R O hf hF τ hτ
    ys p' n t hn ht hfn hft ?_
  intro b hb hfb
  rw [chart_signed_column_form M xfer roots conj keep positive d lxfer hpc hper R hc ω
        (τ.maps b hb) (τ.maps n hn),
      chart_signed_column_form M xfer roots conj keep positive d lxfer hpc hper R hc ω
        (τ.maps b hb) ht, hdot b hb hfb]

end SymPlGH.Paper.Section15Steps
