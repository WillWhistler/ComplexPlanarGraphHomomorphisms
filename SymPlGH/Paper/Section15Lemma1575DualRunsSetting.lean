module

public import SymPlGH.Paper.Section15PiecesChartDualRunAll
public import SymPlGH.Paper.Section15PiecesChartRegularStar

/-!
# Lemma 15.75 (T2e), clause (i): the reading laws along every run

In the setting of (T2), every string with a path of chosen pairs has a reading of its algebra in the signed
coordinates at its starting cut, with the product and unit of the chosen lifts and with trace density `δ`
(Lemma 15.75 (T2e)(i)). The one-letter readings come from the signed reading of the cut piece (Lemma 15.72(ii)).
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

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => (PL₀).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "ml₀" => (PL₀).choose_spec.choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((ml₀) * (U₀)ᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "FL₀" => chartUnitLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (FL₀).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "oneV" => fun (e : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) => StP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Agr" => chart_string_agreement M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1600000 in
/-- **Lemma 15.75 (T2e)(i), the reading laws along every run**: in the setting of (T2) at `O`, with the signed
reading of rank `r` of every cut piece at every cut below its left end on which it does not vanish, at every pair of
summands on which its chart does not vanish (Lemma 15.72(ii)), every string `L` from a cut `e` with a path of chosen
pairs `p` has a reading in every signed coordinates `ω` at `e`, with the product `μ₀ = ml Uᴴ` and the unit of the
chosen lifts, of trace density `δ` for the norm `r ^ |L|` of the unit. -/
theorem chart_dual_runs_setting (O : OuterOpening (shoreFamily M)) {r : ℕ}
    (hread : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) b →
      leftCut M xfer roots conj keep positive d lxfer hpc R b (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ≠ 0 →
      ∀ i j, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R b i j,
          pieceChartN M xfer roots conj keep positive d lxfer hpc R b
            (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a ≠ 0) →
        ∀ ω : CutSignedCoords (CL b), CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R ω x b i j r) :
    ∃ Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ,
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ₀
          (Sw (L.map Prod.fst).length) ((oneV) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length)
          S par Ξ (r : ℂ) δ := by
  obtain ⟨Sw, hSw⟩ := chart_regular_star M xfer roots conj keep positive d lxfer hpc
    (PL₀).choose_spec.choose_spec.1 (PL₀).choose_spec.choose_spec.2 (FL₀).choose_spec
  exact ⟨Sw, fun L kk c f h => chart_dual_run_all_of_setting M xfer roots conj keep positive d lxfer hpc hper R O Sw
    hSw hread (fun _ ω => ω.split_assoc) h⟩

end SymPlGH.Paper.Section15Steps
