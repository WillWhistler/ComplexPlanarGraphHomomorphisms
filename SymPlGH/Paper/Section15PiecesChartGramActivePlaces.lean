module

public import SymPlGH.Paper.Section15PiecesChartGramActive
public import SymPlGH.Paper.Section15PiecesChartSummandPhysical
public import SymPlGH.Paper.Section15PiecesChartOnActive

/-!
# One-letter Gram identities from active pairs

The chart of a nonzero cut is active on some pair of summands. The projection,
dimension, and scalar identities are used only on that pair. The two closures
supply surjectivity there, and commutation then determines the entire Gram.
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

section Family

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
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CutUnder" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

/-- The active-pair projection, dimension and scalar laws suffice for the
one-letter Gram data. Both closures use the same coefficient. -/
theorem chart_gram_active_letters (O : OuterOpening (shoreFamily M)) {dd : ℂ}
    (hclose : ∀ x : Cs.X pieceSort,
      ptrR (GG x) = dd • leftMulR (frobRegAlg R) (LE (GG x)) ∧
      ptrL (CP * GG x * (CP)ᴴ) = dd • leftMulR (frobRegAlg R) (RE (GG x)))
    (hproj : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
        Pm e i j * Pm e i j = Pm e i j ∧ (Pm e i j)ᴴ = Pm e i j)
    (hdim : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
        (Module.finrank ℂ (Dom e i j) : ℂ) = dd ^ 2 * Matrix.trace (leftMulR (frobRegAlg R) e))
    (hscalar : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), CutUnder O (LE (GG x)) e → LC e (GG x) ≠ 0 →
      ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, Ch e (GG x) a ≠ 0) →
        ∃ c : ℂ, ∀ a ∈ Dom e i j, star a ⬝ᵥ Gr x *ᵥ a = c * (star a ⬝ᵥ a)) :
    ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O := by
  intro x e he hne
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e :=
    ⟨he.1.1, he.2.2.1, he.2.1⟩
  obtain ⟨i, j, ha⟩ := pieceChartDomain_active M xfer roots conj keep positive d lxfer hpc R x hc he.1 hne
  have hp := hproj x e he hne i j ha
  have hd := hdim x e he hne i j ha
  have hs := hscalar x e he hne i j ha
  obtain ⟨-, -, hon, -⟩ := pieceChartN_bijOn_of_active M xfer roots conj keep positive d lxfer hpc R x hc he.1 i j
    (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GG x)).2.1
    (hclose x).1 (hclose x).2 he.2.2.2.1 hd hs ha
  have hcom := chart_gram_comm M xfer roots conj keep positive d lxfer hpc R O x e he hne i j ha hp
  exact ⟨i, j, hp, chart_step_single_of_comm M xfer roots conj keep positive d lxfer hpc R x hc he.1 i j
    hp hs ha hon hcom⟩

end Family

end SymPlGH.Paper.Section15Steps
