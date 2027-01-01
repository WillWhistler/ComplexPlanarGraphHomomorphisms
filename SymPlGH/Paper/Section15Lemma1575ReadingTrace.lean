module


public import SymPlGH.Paper.Section15Lemma1575ReadingOne
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTrace

/-!
# Lemma 15.75 (T2e): the transport along a string keeps the traces, on the maps of the calculus

At the lifts of words of bundles, for a map `h` of the calculus at `e` and its transport `h′` at the cut `ẽ` reached:
`tr(L_e) tr h′ = tr(L_ẽ) tr h`, through one piece by the two closures of the piece (Step 6) and along a string letter
by letter; and the trace of a nonzero central projection does not vanish.

* `oneRelW_trace`, `underChain_of_wordChain`, `strW_trace`, `trace_leftMulR_ne_zero`.

Paper: Lemma 15.75 (T2e), the proof, *the carried coordinates* (a closed diagram is its number); Lemma 15.17, Step 6.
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
local notation "DW" => strType q [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "OW" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => calcW M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "EN" => entriesOf M xfer roots conj keep positive d lxfer hpc R

/-- **The trace of a nonzero central projection does not vanish**: `L_e` is a nonzero orthogonal projection. -/
theorem trace_leftMulR_ne_zero {e : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (h0 : e ≠ 0) : Matrix.trace (LL e) ≠ 0 := by
  have hH : (LL e)ᴴ = LL e := by rw [frobRegAlg_leftMulR_adj, he.2.2]
  have hI : LL e * LL e = LL e := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  intro ht
  apply h0
  have hz : LL e = 0 := by
    have : Matrix.trace ((LL e)ᴴ * LL e) = 0 := by rw [hH, hI, ht]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp this
  rw [← StepsBimoduleMaps.leftMulR_mulVec_unit (frobRegAlg R) (frobRegAlg_mul_unit R) e, hz, Matrix.zero_mulVec]

variable {O : OuterOpening (shoreFamily M)}

variable {M xfer roots conj keep positive d lxfer hpc hper R} in
/-- The cuts of a chain of `𝒞` lie under the left end projections of their letters. -/
theorem underChain_of_wordChain : ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
    WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      UnderChain M xfer roots conj keep positive d lxfer hpc R xs e f
  | [], _, _, h => h
  | x :: xs, e, f, ⟨e', he', hsp, hcut, _, hle, _, _, h⟩ => ⟨hle, e', he', hsp, hcut, underChain_of_wordChain xs e' f h⟩

variable {M xfer roots conj keep positive d lxfer hpc hper R}

/-- **The transport through one piece keeps the traces** on the maps of the calculus: `tr(L_e) tr h₁ = tr(L_ẽ) tr h`. -/
theorem oneRelW_trace (x : Cs.X pieceSort) {r dd : ℂ} (hr : r ≠ 0) (hdd : dd ≠ 0)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) = r • LL (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (cP * (GX x) * (cP)ᴴ) =
      dd • LL (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    {B : List (LiftObj M xfer roots conj keep positive d hpc)} {e e' : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e)
    (hsp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) = rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x))
    {h h₁ : Matrix (Fin k × WL B) (Fin k × WL B) ℂ} (hh : h ∈ CW B B e) (hh₁ : h₁ ∈ CW B B e')
    (o : OneRelW M xfer roots conj keep positive d lxfer hpc R x B B e h h₁) :
    Matrix.trace (LL e) * Matrix.trace h₁ = Matrix.trace (LL e') * Matrix.trace h := by
  have hl₁ := (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he' hh₁).1
  have hr₁ := eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h₁ hl₁
  have o' : datumPiecePass (OW B) x * (h ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
          (rightMulMat (frobRegAlg R) (EN h₁)) * datumPiecePass (OW B) x *
        ((LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    rw [← hr₁]; exact o
  have T := datumPiece_trace (OW B) x hr hdd hR hL
    (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1 he he' hle hsp hcut h (EN h₁) o'
  have hc₁ : h₁ * (LL e' ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) = h₁ :=
    calcW_mul_cut M xfer roots conj keep positive d lxfer hpc hper R he' hh₁
  have hc : (LL e ⊗ₖ (1 : Matrix (WL B) (WL B) ℂ)) * h = h :=
    (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hh).2.2
  rw [rightMulMat_cut M xfer roots conj keep positive d lxfer hpc R (EN h₁) he'.1, ← hr₁, hc₁, hc] at T
  exact T

/-- **The transport along a string keeps the traces** on the maps of the calculus (letter by letter):
`tr(L_e) tr h′ = tr(L_ẽ) tr h`. -/
theorem strW_trace (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O) {r dd : ℂ} (hr : r ≠ 0)
    (hdd : dd ≠ 0)
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GX x) =
      r • LL (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hL : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (cP * (GX x) * (cP)ᴴ) =
      dd • LL (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    {B : List (LiftObj M xfer roots conj keep positive d hpc)} :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ), IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f →
      ∀ (h h' : Matrix (Fin k × WL B) (Fin k × WL B) ℂ), h ∈ CW B B e → h' ∈ CW B B f →
        StrRelW M xfer roots conj keep positive d lxfer hpc R xs B B e h h' →
        Matrix.trace (LL e) * Matrix.trace h' = Matrix.trace (LL f) * Matrix.trace h
  | [], e, f, he, hch, h, h', hh, hh', r => by
    have hfe : f = e := hch
    subst hfe
    rw [strW_nil_eq O he hh hh' r]
  | x :: xs, e, f, he, hch, h, h', hh, hh', r => by
    obtain ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩ := hch
    have hchF : WordChain M xfer roots conj keep positive d lxfer hpc R O (x :: xs) e f :=
      ⟨e', he', hsp, hcut, hC, hle, hA, hA', hch'⟩
    obtain ⟨k₁, hk₁, o1, s1⟩ := strW_decompose hone x xs he he' hA hle hsp hcut hchF hch' hh hh' r
    have one := oneRelW_trace x hr hdd (hR x) (hL x) he he' hle hsp hcut hh hk₁ o1
    have IH := strW_trace hone hr hdd hR hL xs e' f he' hch' k₁ h' hk₁ hh' s1
    by_cases h0 : Matrix.trace (LL e') = 0
    · have hct := piece_cutTrace x (hR x) (hL x)
        (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1
        (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).1.1 he'.1 hle hsp hcut
      have hf0 := underChain_trace_zero hr hdd hR hL xs e' f (underChain_of_wordChain xs e' f hch') h0
      rw [h0, mul_zero, mul_eq_zero] at hct
      rw [hct.resolve_left hr, hf0, zero_mul, zero_mul]
    · apply mul_left_cancel₀ h0
      linear_combination (Matrix.trace (LL e)) * IH + (Matrix.trace (LL f)) * one

end SymPlGH.Paper.Section15Steps
