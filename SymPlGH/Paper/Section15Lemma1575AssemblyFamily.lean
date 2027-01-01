module

public import SymPlGH.Paper.Section15Lemma1575AssemblyStubs
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent
public import SymPlGH.Paper.Section15PiecesT2_1572T2c
public import SymPlGH.Paper.Section15Lemma1575StringChartIso

/-!
# Lemma 15.75 (T2) at the family of Lemma 15.67(a), from the facts on the pieces

* `lemma_15_75_of_pieceInputs`: **Lemma 15.75 (T2)** from (15.leftright) at every piece, the closures of the pieces from
  the right and the charts of the cut pieces onto their algebras.

Paper: Lemma 15.75 (T2); Lemma 15.74 (T1).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-! ### Lemma 15.75 from the facts on the pieces -/

/-- **Lemma 15.75 (T2) at the family of Lemma 15.67(a)**, from the facts on the pieces: (15.leftright) from either end
at every piece, the closures of every piece from the right `d L_(sp′)` and from the left `d L_(sp)`, one `d > 0`, the chart of every cut piece
onto its algebra, an active pair of numbered summands at every nonzero cut of a piece with its domain projection and
Gram, and the reading of the algebra of every cut piece as `End(ℂ^{p|q})`, `p + q = d`, in every signed coordinates
(Lemma 15.72(ii)). Let `T₁` be a string of pieces running from a minimal realisable central projection `k₀`, and
`e T₁ = T₁ ẽ ≠ 0` for cuts `e ≤ k₀` and `ẽ` below the projection reached, as in (T1). Then (T2a) to (T2e) hold. -/
theorem lemma_15_75_of_pieceInputs (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    {r : ℕ} (hr : 0 < r)
    (htr : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GG x) =
      (r : ℂ) • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)))
    (hcl : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      (r : ℂ) • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hon : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (hread : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) b →
      leftCut M xfer roots conj keep positive d lxfer hpc R b (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R b i j,
          pieceChartN M xfer roots conj keep positive d lxfer hpc R b (GG x) a ≠ 0) →
        ∀ ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R b),
          CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R ω x b i j r)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀)
    (hL : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L.map fun p => (GG p.1, p.2))) :
    ∀ e f, IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        R O k₀ e →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        R O (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2))) f →
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) =
        pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst).length f →
      pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst).length f ≠ 0 →
      T2Clauses M xfer roots conj keep positive d lxfer hpc hper R O (L.map Prod.fst) k₀
        (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2))) e f := by
  intro e f he hf heq hne
  have hset : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f :=
    ⟨hleft, hright, ⟨(r : ℂ), Nat.cast_ne_zero.mpr hr.ne', fun x => ⟨htr x, hcl x⟩⟩, hon, hk₀, hL, he, hf, heq, hne⟩
  obtain ⟨τ, hτ, -⟩ := Lemma1575Stubs.transportReading_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L hset
  exact ⟨t2a_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L hset,
    Lemma1575Stubs.t2b_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L hset,
    t2c_printed_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L hset ⟨τ, hτ⟩,
    t2d_of_t2a M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) he
      (t2a_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L hset),
    ⟨⟨τ, hτ, fun ω _ _ h => carried_omega ω τ h⟩,
      fun L' hL' => stringChartIso_of_setting_proof M xfer roots conj keep positive d lxfer hpc hper R O L hset
        L' hL'⟩,
    Lemma1575Stubs.t2eCoords_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L hset hletter hr htr hcl
      hread⟩

end SymPlGH.Paper.Section15Steps
