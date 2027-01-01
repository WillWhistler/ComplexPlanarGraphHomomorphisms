module

public import SymPlGH.Paper.Section15PiecesChartDualRunAll
public import SymPlGH.Paper.Section15PiecesChartRegularStar
public import SymPlGH.Paper.Section15ChartDualRunAllIso
public import SymPlGH.Paper.Section15ChartDualRunsSettingIso
public import SymPlGH.Paper.Section15ReadingAdjointOfIso
public import SymPlGH.Paper.Section15PiecesChartDualReadingMetric
public import SymPlGH.Paper.Section15PiecesChartDualPathFacts
public import SymPlGH.Paper.Section15PiecesChartCloseCounts
public import SymPlGH.Paper.Section15PiecesChartStringTrace
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesChartStringIdem
public import SymPlGH.Paper.Section15KindHasVector


/-!
# Lemma 15.75 (T2e): along every run, a reading keeping adjoints

* `runs_star_of_iso`: **every run has a reading keeping adjoints** (`ReadingLawsStar`), from the isometric readings of
  the runs (`ChartDualReadingIso`), the domain projections idempotent, the trace of the identity of `eT`
  (`r^{|T|} tr L_e`), the identity of `eT` self-adjoint, and the vectors of the operators of the kind.

Paper: Lemma 15.75 (T2e); clause (AL4).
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
/-- **Along every run, a reading keeping adjoints** (Lemma 15.75 (T2e), clause (AL4)): the isometric reading of the
run reads the adjoint element as the adjoint matrix (`readingKeepsAdjoints_of_iso_at`), the physical metric coming
from the trace density (`chart_dual_reading_metric`). -/
theorem runs_star_of_iso (O : OuterOpening (shoreFamily M)) {r : ℕ}
    (Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ)
    (Hiso : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ₀
          (Sw (L.map Prod.fst).length) ((oneV) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length)
          S par Ξ (r : ℂ) δ)
    (hP : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ p : Fin (L.map Prod.fst).length → PA, PathG O (L.map Prod.fst) c f p →
      StP c (L.map Prod.fst).length p * StP c (L.map Prod.fst).length p = StP c (L.map Prod.fst).length p)
    (ht : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ((leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst)).trace =
        (r : ℂ) ^ (L.map Prod.fst).length * (leftMulR (frobRegAlg R) c).trace)
    (htr : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      (leftMulR (frobRegAlg R) c).trace ≠ 0)
    (hE : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ((leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst))ᴴ =
      (leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst))
    (hkind : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ p : Fin (L.map Prod.fst).length → PA, PathG O (L.map Prod.fst) c f p →
      KindHasVector M xfer roots conj keep positive d lxfer hpc hper R c (L.map Prod.fst) p) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw' : Matrix (WL (zw (L.map Prod.fst).length)) (WL (zw (L.map Prod.fst).length)) ℂ)
        (one : LL k (zw (L.map Prod.fst).length) → ℂ)
        (m : Matrix (LL k (zw (L.map Prod.fst).length)) (LL k ((zw (L.map Prod.fst).length) ++ (zw (L.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ Sw' one m S par Ξ := by
  intro L kk c f h ω p hp
  obtain ⟨S, i, j, par, Ξ, δ, DR, ν, hiso⟩ := Hiso L kk c f h ω p hp
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hC := h.2.2.2.2.2.2.1.1
  exact ⟨μ₀, Sw _, _, _, S, i, j, par, Ξ,
    readingKeepsAdjoints_of_iso_at M xfer roots conj keep positive d lxfer hpc hper R O c hc hC ω (L.map Prod.fst) p
      μ₀ (Sw _) _ _ S par Ξ DR.1 (hP L kk c f h p hp) hiso (chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p
      μ₀ (Sw (L.map Prod.fst).length) _ _ S par Ξ (r : ℂ) δ hc DR (ht L kk c f h)) (mul_ne_zero (htr L kk c f h) DR.2.1)
      (hE L kk c f h) (hkind L kk c f h p hp)⟩

set_option maxHeartbeats 1600000 in
/-- **Along every run, a reading keeping adjoints, in the setting of (T2)** (Lemma 15.75 (T2e), clause (AL4)):
`runs_star_of_iso` with the domain projections idempotent along the paths (`chart_dual_path_facts`), the trace of the
identity of `eT` from the closures `r L` of the pieces (`chart_close_counts`), the identity self-adjoint, and its
trace not zero (`chart_string_trace_ne_printed`). -/
theorem runs_star_of_setting (O : OuterOpening (shoreFamily M)) {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      (r : ℂ) • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hL : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      (r : ℂ) • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ)
    (Hiso : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ₀
          (Sw (L.map Prod.fst).length) ((oneV) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length)
          S par Ξ (r : ℂ) δ)
    (hkind : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ p : Fin (L.map Prod.fst).length → PA, PathG O (L.map Prod.fst) c f p →
      KindHasVector M xfer roots conj keep positive d lxfer hpc hper R c (L.map Prod.fst) p) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw' : Matrix (WL (zw (L.map Prod.fst).length)) (WL (zw (L.map Prod.fst).length)) ℂ)
        (one : LL k (zw (L.map Prod.fst).length) → ℂ)
        (m : Matrix (LL k (zw (L.map Prod.fst).length)) (LL k ((zw (L.map Prod.fst).length) ++ (zw (L.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ Sw' one m S par Ξ := by
  have hdd : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have ht : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ((leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst)).trace =
        (r : ℂ) ^ (L.map Prod.fst).length * (leftMulR (frobRegAlg R) c).trace := fun L kk c f h =>
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O (L.map Prod.fst)
      (isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h) hdd hR hL
      (wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h)).2
  refine runs_star_of_iso M xfer roots conj keep positive d lxfer hpc hper R O Sw Hiso ?_ ht ?_ ?_ hkind
  · intro L kk c f h p hp
    exact (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O (L.map Prod.fst)
      h.2.2.2.2.2.2.1 hdd hR hp).1
  · intro L kk c f h h0
    have hne := chart_string_trace_ne_printed M xfer roots conj keep positive d lxfer hpc hper R O L h L h.2.2.2.2.2.1
    rw [ht L kk c f h, h0, mul_zero] at hne
    exact hne rfl
  · intro L kk c f h
    have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
    rw [Matrix.conjTranspose_mul, chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R,
      chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R]

set_option maxHeartbeats 1600000 in
/-- **Along every run, a reading keeping adjoints, in the setting of (T2), with the active letters** (Lemma 15.75
(T2e), clause (AL4)): `runs_star_of_setting` with the vectors of the operators of the kind (`kindHasVector_of_path`).
In `runs_star_of_setting`:
`runs_star_of_iso` with the domain projections idempotent along the paths (`chart_dual_path_facts`), the trace of the
identity of `eT` from the closures `r L` of the pieces (`chart_close_counts`), the identity self-adjoint, and its
trace not zero (`chart_string_trace_ne_printed`). -/
theorem runs_star_of_setting_letters (O : OuterOpening (shoreFamily M)) {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      (r : ℂ) • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (hL : ∀ x, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      (r : ℂ) • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ)
    (Hiso : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ₀
          (Sw (L.map Prod.fst).length) ((oneV) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length)
          S par Ξ (r : ℂ) δ)
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (CL c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
        (Sw' : Matrix (WL (zw (L.map Prod.fst).length)) (WL (zw (L.map Prod.fst).length)) ℂ)
        (one : LL k (zw (L.map Prod.fst).length) → ℂ)
        (m : Matrix (LL k (zw (L.map Prod.fst).length)) (LL k ((zw (L.map Prod.fst).length) ++ (zw (L.map Prod.fst).length))) ℂ)
        (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
        ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ Sw' one m S par Ξ := by
  have hdd : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  exact runs_star_of_setting M xfer roots conj keep positive d lxfer hpc hper R O hr hR hL Sw Hiso
    (fun L kk c f h p hp => kindHasVector_of_path M xfer roots conj keep positive d lxfer hpc R hper O hdd hR hletter
      h.2.2.2.1 (L.map Prod.fst) h.2.2.2.2.2.2.1
      (wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h) hp)

end SymPlGH.Paper.Section15Steps
