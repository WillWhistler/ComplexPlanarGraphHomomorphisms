module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsExists

/-!
# Lemma 15.75 · Descent of the word rule along the chain of cuts

The chart of a piece is only needed at the cut reached by the chain.
At that cut the one-piece transport exists for maps of lifts of words.
Linear extension gives transport on the calculus. Uniqueness along
the whole chain identifies the prescribed output with that of the tail.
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

open SymPlGH.Evaluation.Odd.Codes (ptrL)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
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
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R O
set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => calcW M xfer roots conj keep positive d lxfer hpc hper R
set_option quotPrecheck false in
set_option hygiene false in
local notation "SR" => StrRelW M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "ORel" => OneRelW M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cut" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R O

variable {B B' : List LO}

/-- At fixed initial map, transport has at most one output in the final calculus. -/
theorem chart_insert_chain_unique {xs : List (Cs.X pieceSort)} {e f : Fin k → ℂ}
    (he : Cp e) (hch : WC xs e f) {g b b' : Matrix (LL B') (LL B) ℂ}
    (hb : b ∈ CW B B' f) (hb' : b' ∈ CW B B' f)
    (hr : SR xs B B' e g b) (hr' : SR xs B B' e g b') : b = b' := by
  have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R hr hr'
  rw [sub_self] at hs
  exact sub_eq_zero.mp (strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R xs he hch
    ((CW B B' f).sub_mem hb hb') hs)

/-- Transport along the empty chain is the identity. -/
theorem chart_insert_chain_nil {e f : Fin k → ℂ} (he : Cp e) (hch : WC [] e f)
    {g b : Matrix (LL B') (LL B) ℂ} (hg : g ∈ CW B B' e) (hb : b ∈ CW B B' f)
    (hr : SR [] B B' e g b) : g = b := by
  have hfe : f = e := hch
  subst f
  exact chart_insert_chain_unique M xfer roots conj keep positive d lxfer hpc hper R O (xs := []) he rfl hg hb
    (strW_nil M xfer roots conj keep positive d lxfer hpc R e g
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hg).1) hr

variable {dd : ℂ} (hdd : dd ≠ 0)
    (hcl : ∀ x : Cs.X pieceSort, ptrL (R.carrierPass (V₀) * Pr x * (R.carrierPass (V₀))ᴴ) =
      dd • leftMulR (frobRegAlg R) (RE (Pr x)))
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)

include hdd hcl honto

set_option maxHeartbeats 800000 in
/-- Existence through the first piece at a numbered cut below its left end. -/
theorem chart_insert_chain_one (x : Cs.X pieceSort) (U U' : List LO) {e e' : Fin k → ℂ}
    (he : Cp e) (he' : Cp e') (hsp : regAlgProd (frobRegAlg R) e' (RE (Pr x)) = e')
    (hcut : LC e (Pr x) = RC e' (Pr x)) (hle : regAlgProd (frobRegAlg R) e (LE (Pr x)) = e)
    (hA : Cut (frobRegAlg R).unit e) :
    OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x U U' e := by
  have hAe : Cut (LE (Pr x)) e := ⟨hA.1, hA.2.1, hA.2.2.1, hle, hA.2.2.2.2⟩
  have hne : LC e (Pr x) ≠ 0 := fun hz => hA.2.2.2.2.1
    ((leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (Pr x)).2.2 e he hle hz)
  intro g hg
  let X := RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U
  let X' := RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R U'
  have hd := isDatumLiftMap_of_isWordLiftMap hper hg
  obtain ⟨n, hT, hT₁, hD⟩ := datum_onePiece_transportRel_isDatumLiftMap
    (X := X.toLiftDatum) (X' := X'.toLiftDatum) x hd he he' hsp hcut (honto x e hAe hne) hdd (hcl x)
  have hR : DatumRealisable hper X X' (rightMulMat (frobRegAlg R) n) := by
    rw [hT₁]
    exact datumRealisable_smul hper X X' (datumRealisable_transport hper X X' x hg.1) _
  exact ⟨n, datum_onePieceRule (X := X.toTransportDatum) (X' := X'.toTransportDatum) x g n he
    hd.left hd.right hT, isWordLiftMap_of_isDatumLiftMap hper hR hD⟩

/-- The first piece moves a map into the calculus at the next cut. -/
theorem chart_insert_chain_first (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (he : Cp e) (hch : WC (x :: xs) e f)
    {g : Matrix (LL B') (LL B) ℂ} (hg : g ∈ CW B B' e) :
    ∃ e' g', Cp e' ∧ LC e (Pr x) = RC e' (Pr x) ∧ WC xs e' f ∧
      g' ∈ CW B B' e' ∧ ORel x B B' e g g' := by
  obtain ⟨e',he',hsp,hcut,_,hle,hA,_,htail⟩ := hch
  have hone := chart_insert_chain_one M xfer roots conj keep positive d lxfer hpc hper R O
    hdd hcl honto x B B' he he' hsp hcut hle hA
  obtain ⟨⟨⟨⟨g₀, _⟩, ⟨g', hg'⟩⟩, hrel⟩, hp⟩ :=
    tpGraphWFst_surjective M xfer roots conj keep positive d lxfer hpc hper R he he' hcut hone ⟨g, hg⟩
  have h₀ : g₀ = g := congrArg Subtype.val hp
  subst g₀
  exact ⟨e',g',he',hcut,htail,hg',hrel⟩

/-- Transport exists along the chain using the charts at its successive cuts. -/
theorem chart_insert_chain_exists (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (he : Cp e) (hch : WC xs e f) {g : Matrix (LL B') (LL B) ℂ} (hg : g ∈ CW B B' e) :
    ∃ b ∈ CW B B' f, SR xs B B' e g b := by
  induction xs generalizing e g with
  | nil =>
    have hfe : f = e := hch
    subst f
    exact ⟨g, hg, strW_nil M xfer roots conj keep positive d lxfer hpc R e g
      (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hg).1⟩
  | cons x xs ih =>
    obtain ⟨e',g',he',hcut,htail,hg',hrel⟩ :=
      chart_insert_chain_first M xfer roots conj keep positive d lxfer hpc hper R O
        hdd hcl honto x xs he hch hg
    obtain ⟨b,hb,hr⟩ := ih he' htail hg'
    exact ⟨b,hb,strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hg' hrel hr⟩

/-- Descent of the word transport rule with prescribed input and output. -/
theorem chart_insert_chain_step (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (he : Cp e) (hch : WC (x :: xs) e f)
    {g b : Matrix (LL B') (LL B) ℂ} (hg : g ∈ CW B B' e) (hb : b ∈ CW B B' f)
    (hr : SR (x :: xs) B B' e g b) :
    ∃ e' g', Cp e' ∧ LC e (Pr x) = RC e' (Pr x) ∧ WC xs e' f ∧
      g' ∈ CW B B' e' ∧ ORel x B B' e g g' ∧ SR xs B B' e' g' b := by
  obtain ⟨e',g',he',hcut,htail,hg',hrel⟩ :=
    chart_insert_chain_first M xfer roots conj keep positive d lxfer hpc hper R O
      hdd hcl honto x xs he hch hg
  obtain ⟨b',hb',hr'⟩ :=
    chart_insert_chain_exists M xfer roots conj keep positive d lxfer hpc hper R O
      hdd hcl honto xs he' htail hg'
  have htot := strW_cons M xfer roots conj keep positive d lxfer hpc hper R x xs he' hcut hg' hrel hr'
  have hbb := chart_insert_chain_unique M xfer roots conj keep positive d lxfer hpc hper R O
    he hch hb hb' hr htot
  subst b'
  exact ⟨e',g',he',hcut,htail,hg',hrel,hr'⟩

end SymPlGH.Paper.Section15Steps
