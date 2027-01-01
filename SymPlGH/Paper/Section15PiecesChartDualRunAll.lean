module

public import SymPlGH.Paper.Section15PiecesChartDualRunBase
public import SymPlGH.Paper.Section15PiecesChartDualRunPhys
public import SymPlGH.Paper.Section15PiecesChartDualRunStep
public import SymPlGH.Paper.Section15PiecesT2_1572OnePieceOnto
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordProd
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordCross
public import SymPlGH.Paper.Section15Lemma1575ReadingSingle

/-!
# Dual reading of every chosen path in a run

The physical reading, the two initial cases, and the gluing identities use
the same lifts throughout the string. The dimension parameter comes from
the signed readings at the active pairs.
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
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Spm" => strProdMap M xfer roots conj keep positive d lxfer hpc R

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
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CoR" => CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1200000 in
/-- The dual reading with the canonical product and projected unit, for every run. -/
theorem chart_dual_run_all (O : OuterOpening (shoreFamily M))
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hlaws : ∀ (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ), TSe O [(x, k₁)] kk c c₁ →
      StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ)
    (hSw : ∀ n, (∀ w, (Sl n w)ᴴ = ∑ j, Sw n j w • Sl n j) ∧
      (∀ w, (placeSlice (MW μ₀ n) w)ᴴ = ∑ j, Sw n j w • placeSlice (MW μ₀ n) j))
    {r : ℕ}
    (hact : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ), CutUnder O (LE (GG x)) b → LC b (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom b i j, Ch b (GG x) a ≠ 0) →
        ∀ ω : CutSignedCoords (Kc b), CoR ω x b i j r)
    (hsplit : ∀ (c : Fin k → ℂ) (ω : CutSignedCoords (Kc c)), ChartSignedAppend.SplitAssoc ω) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (Kc c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        DRead c ω (L.map Prod.fst) p μ₀ (Sw (L.map Prod.fst).length)
          ((Uword) c (L.map Prod.fst).length p) (Spm c μ₀ (L.map Prod.fst).length) S par Ξ (r : ℂ) δ := by
  have Hphys := chart_dual_run_phys M xfer roots conj keep positive d lxfer hpc hper R O Sw hSw
  refine chart_dual_runs M xfer roots conj keep positive d lxfer hpc hper R (uF) (r : ℂ) O
    hone hsurj hlaws μ₀ Sw ?_
    (chart_dual_run_nil M xfer roots conj keep positive d lxfer hpc hper R O Sw Hphys (r : ℂ))
    (chart_dual_run_letter M xfer roots conj keep positive d lxfer hpc hper R O Sw Hphys hact)
    Hphys (chart_dual_run_step M xfer roots conj keep positive d lxfer hpc hper R O hsplit)
  intro L kk c f h
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  exact ⟨hc.2.1, hc.1⟩

/-- The three transport laws used at a step hold on every run in its given setting. -/
theorem chart_dual_transport_of_setting (O : OuterOpening (shoreFamily M))
    {L : List (Cs.X pieceSort × (Fin k → ℂ))} {kk c f : Fin k → ℂ} (h : TSe O L kk c f) :
    StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) c f ∧
    StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) c f ∧
    SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) c f := by
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hf := (isNumCentralProj_end_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h).1
  have hw := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  exact ⟨strRelWProdLaw_of_chain hper hc hw,
    strRelWCrossLaw_of_chain M xfer roots conj keep positive d lxfer hpc hper R hc hw,
    singleTransportLaw_of_chain M xfer roots conj keep positive d lxfer hpc hper R
      (onePieceAll_of_setting h) _ hc hf hw⟩

set_option maxHeartbeats 1200000 in
/-- The reading at the prescribed setting, using its own transport laws. -/
theorem chart_dual_run_all_of_setting (O : OuterOpening (shoreFamily M))
    (Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ)
    (hSw : ∀ n, (∀ w, (Sl n w)ᴴ = ∑ j, Sw n j w • Sl n j) ∧
      (∀ w, (placeSlice (MW μ₀ n) w)ᴴ = ∑ j, Sw n j w • placeSlice (MW μ₀ n) j))
    {r : ℕ}
    (hact : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ), CutUnder O (LE (GG x)) b → LC b (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom b i j, Ch b (GG x) a ≠ 0) →
        ∀ ω : CutSignedCoords (Kc b), CoR ω x b i j r)
    (hsplit : ∀ (c : Fin k → ℂ) (ω : CutSignedCoords (Kc c)), ChartSignedAppend.SplitAssoc ω)
    {L : List (Cs.X pieceSort × (Fin k → ℂ))} {kk c f : Fin k → ℂ} (h : TSe O L kk c f) :
      ∀ (ω : CutSignedCoords (Kc c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        DRead c ω (L.map Prod.fst) p μ₀ (Sw (L.map Prod.fst).length)
          ((Uword) c (L.map Prod.fst).length p) (Spm c μ₀ (L.map Prod.fst).length) S par Ξ (r : ℂ) δ := by
  exact chart_dual_run_all M xfer roots conj keep positive d lxfer hpc hper R O
    (onePieceAll_of_setting h) (onePieceOnto_of_setting h)
    (fun _ _ _ _ _ hs =>
      chart_dual_transport_of_setting M xfer roots conj keep positive d lxfer hpc hper R O hs)
    Sw hSw hact hsplit L kk c f h

end SymPlGH.Paper.Section15Steps
