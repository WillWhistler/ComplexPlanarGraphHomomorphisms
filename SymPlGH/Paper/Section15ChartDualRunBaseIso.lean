module

public import SymPlGH.Paper.Section15PiecesChartDualReadingNil
public import SymPlGH.Paper.Section15PiecesChartDualReadingLetter
public import SymPlGH.Paper.Section15PiecesChartDualRuns

public import SymPlGH.Paper.Section15PiecesChartDualRunBase
public import SymPlGH.Paper.Section15ChartDualLetterIso

/-!
# Lemma 15.75 (T2e): the isometric readings of the empty run and of a letter

* `chartDualNilRead_iso`: the reading of the empty word is the trace form;
* `chart_dual_run_nil_iso`, `chart_dual_run_letter_iso`: **the empty run and a single letter have isometric readings**
  (`ChartDualReadingIso`).

Paper: Lemma 15.75 (T2e); Lemma 15.72(ii).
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
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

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

variable (O : OuterOpening (shoreFamily M)) (Sw : (n : ℕ) → Matrix (WL (zw n)) (WL (zw n)) ℂ)
    (Hphys : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ p : Fin (L.map Prod.fst).length → PA, PathG O (L.map Prod.fst) c f p →
      Phys c (L.map Prod.fst) p μ₀ (Sw (L.map Prod.fst).length) ((Uword) c (L.map Prod.fst).length p))

/-- **The reading of the empty word is the trace form**, on a space of at most one point. -/
theorem chartDualNilRead_iso {I : Type} [Fintype I] [Subsingleton I] (V : Submodule ℂ (I → ℂ)) :
    ReadIso V (chartDualNilRead I) 1 := by
  intro x _ y _
  rw [one_mul]
  simp only [chartDualNilRead, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, dotProduct,
    Pi.star_apply, star_sum]
  rcases isEmpty_or_nonempty I with hE | ⟨⟨t⟩⟩
  · simp
  · simp only [Fintype.sum_subsingleton _ t]

include Hphys in
/-- **The empty run has an isometric reading**: `chart_dual_run_nil`, the reading of the empty word being the trace
form (its coordinate space has at most one point). -/
theorem chart_dual_run_nil_iso (dd : ℂ) (kk c f : Fin k → ℂ) (h : TSe O [] kk c f)
    (ω : CutSignedCoords (Kc c)) (p : Fin 0 → PA) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw 0) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
      ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω [] p μ₀ (Sw 0) ((Uword) c 0 p)
        (Spm c μ₀ 0) S par Ξ dd δ := by
  have heq : c = f := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O [] h
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O [] h
  have hp := Hphys [] kk c f h p heq.symm
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, chartDualNilRead (ω.S []), 1,
    chart_dual_reading_nil M xfer roots conj keep positive d lxfer hpc hper R
      O hc h.2.2.2.2.2.2.1.1 ω p μ₀ (Sw 0) (uF) dd hp, 1, ?_⟩
  have hsub : Subsingleton (ω.S []) := Fintype.card_le_one_iff_subsingleton.mp
    (omega_nil_card M xfer roots conj keep positive d lxfer hpc hper R c ω).le
  exact @chartDualNilRead_iso (ω.S []) _ hsub _

include Hphys in
/-- **A single letter has an isometric reading** (`chart_dual_run_letter` with `chart_dual_reading_letter_iso`). -/
theorem chart_dual_run_letter_iso {r : ℕ}
    (hread : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ), CutUnder O (LE (GG x)) b → LC b (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ Dom b i j, Ch b (GG x) a ≠ 0) →
        ∀ ω : CutSignedCoords (Kc b), CoR ω x b i j r)
    (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ) (h : TSe O [(x, k₁)] kk c c₁)
    (ω : CutSignedCoords (Kc c)) (p : Fin 1 → PA) (hpath : PathG O [x] c c₁ p) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
      (Ξ : (ω.S (zw 1) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
      ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω [x] p μ₀ (Sw 1) ((Uword) c 1 p)
        (Spm c μ₀ 1) S par Ξ (r : ℂ) δ := by
  have hpair : ∃ i j : Cs.X centreSortJ, p = fun _ => (i,j) :=
    ⟨(p 0).1, (p 0).2, funext fun t => congrArg p (Subsingleton.elim t 0)⟩
  obtain ⟨i, j, rfl⟩ := hpair
  have hp := Hphys [(x,k₁)] kk c c₁ h _ hpath
  rw [ChartClosePath] at hpath
  obtain ⟨_, _, _, _, he, _, hn, ha, _⟩ := hpath
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O [(x,k₁)] h
  exact chart_dual_reading_letter_iso M xfer roots conj keep positive d lxfer hpc hper R
    O hc he.1 x ω i j (Sw 1) hp (hread x c he hn i j ha ω)

end SymPlGH.Paper.Section15Steps
