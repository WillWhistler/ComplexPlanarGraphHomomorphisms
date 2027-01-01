module

public import SymPlGH.Paper.Section15T2eRunsStar

/-!
# Lemma 15.75 (T2e): a reading keeping adjoints, with its trace

* `StarReadingTrace`: a reading of the algebra of a string keeping adjoints (`ReadingLawsStar`) whose trace is read
  as the trace of the charts, `tr L_e · tr Ξ(ω z) = tr ch_T(z)` on the vectors at `e`, the chart factoring through
  the domain projection;
* `starReadingTrace_of_iso`: every run in the setting of (T2) has such a reading, from the isometric readings of
  the runs.

Paper: Lemma 15.75 (T2e); clause (AL4); Lemma 15.76.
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


set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

/-- **A reading of the algebra of a string keeping adjoints, with its trace** (Lemma 15.75 (T2e), clause (AL4)): for
signed coordinates `ω` at `e`, pairs of numbered summands `p` with the domain projection `P` idempotent and the chart
factoring through `P`, a reading `Ξ` keeping adjoints (`ReadingLawsStar`) that reads the trace of the chart:
`tr L_e · tr Ξ(ω z) = tr ch_T(z)` for every vector `z` at `e` fixed by `P`. -/
def StarReadingTrace (e : Fin k → ℂ) (ω : CutSignedCoords (CL e)) (ys : List (Cs.X pieceSort)) : Prop :=
  ∃ (p : Fin ys.length → PA) (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (Sw : Matrix (WL (zw ys.length)) (WL (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ) (m : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ),
    ReadingLawsStar M xfer roots conj keep positive d lxfer hpc hper R e ω ys p μ Sw one m S par Ξ ∧
    StP e ys.length p * StP e ys.length p = StP e ys.length p ∧
    (∀ v, Ch e ys (StP e ys.length p *ᵥ v) = Ch e ys v) ∧
    ∀ z ∈ (CL e).maps [] (zw ys.length), StP e ys.length p * z = z →
      (leftMulR (frobRegAlg R) e).trace * (Ξ (stringColOf (ω.ω [] (zw ys.length) z))).trace = (Ch e ys (Uv z)).trace

set_option maxHeartbeats 1600000 in
/-- **Along every run, a reading keeping adjoints with its trace** (Lemma 15.75 (T2e), clause (AL4)): in the setting
of (T2), from the isometric readings of the runs along the paths of chosen pairs, the reading of a path keeps
adjoints (`readingKeepsAdjoints_of_iso_at`), and its trace law with the physical metric (`chart_dual_reading_metric`)
reads the trace of the charts. -/
theorem starReadingTrace_of_iso (O : OuterOpening (shoreFamily M)) {r : ℕ} (hr : 0 < r)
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
      ∀ ω : CutSignedCoords (CL c), StarReadingTrace M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) := by
  intro L kk c f h ω
  have hdd : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hw := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨p, hp⟩ := chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O (L.map Prod.fst) hdd hR
    hletter hw
  obtain ⟨S', i, j, par, Ξ, δ, DR, ν, hiso⟩ := Hiso L kk c f h ω p hp
  have hc := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hC := h.2.2.2.2.2.2.1.1
  have ht := (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O (L.map Prod.fst) hc hdd hR hL hw).2
  obtain ⟨hP, hfac⟩ := chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O (L.map Prod.fst)
    h.2.2.2.2.2.2.1 hdd hR hp
  have htr0 : (leftMulR (frobRegAlg R) c).trace ≠ 0 := by
    intro h0
    have hne := chart_string_trace_ne_printed M xfer roots conj keep positive d lxfer hpc hper R O L h L h.2.2.2.2.2.1
    rw [ht, h0, mul_zero] at hne
    exact hne rfl
  have hE : ((leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
        (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst))ᴴ =
      (leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
        (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) := by
    rw [Matrix.conjTranspose_mul, chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R,
      chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R]
  have hkind := kindHasVector_of_path M xfer roots conj keep positive d lxfer hpc R hper O hdd hR hletter
    h.2.2.2.1 (L.map Prod.fst) h.2.2.2.2.2.2.1 hw hp
  have hmet : ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p δ :=
    chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p
    μ₀ (Sw (L.map Prod.fst).length) _ _ S' par Ξ (r : ℂ) δ hc DR ht
  have hstar := readingKeepsAdjoints_of_iso_at M xfer roots conj keep positive d lxfer hpc hper R O c hc hC ω
    (L.map Prod.fst) p μ₀ (Sw _) _ _ S' par Ξ DR.1 hP hiso hmet (mul_ne_zero htr0 DR.2.1) hE hkind
  refine ⟨p, μ₀, Sw _, _, _, S', i, j, par, Ξ, hstar, hP, hfac, ?_⟩
  intro z hz hPz
  have RL := DR.1
  obtain ⟨-, -, hunitRL, -, -, -, himg, -, -, -, -, -, -, ⟨hone1, -⟩, hlast⟩ := RL
  have hPone := chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    (L.map Prod.fst).length p hP DR.1.2.2.1.1
  have hmy := hmet hone1 hz hPone hPz
  have hu' : Uv (VC (zw (L.map Prod.fst).length) ((oneV) c (L.map Prod.fst).length p)) =
      (oneV) c (L.map Prod.fst).length p :=
    vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R _ _
  rw [hu', hunitRL.2, hE] at hmy
  have hmem : Uv z ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R c (L.map Prod.fst).length p :=
    chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hPz
  rw [((himg _).mp ⟨_, hmem, rfl⟩).1] at hmy
  have hev := omega_col_even ω (fun s => omega_nil_par M xfer roots conj keep positive d lxfer hpc hper R c ω s) hz
  have hev' : parityOpS (ω.par (zw (L.map Prod.fst).length)) *ᵥ stringColOf (ω.ω [] (zw (L.map Prod.fst).length) z) =
      stringColOf (ω.ω [] (zw (L.map Prod.fst).length) z) := by
    rw [hev]; simp [zSign]
  have htrl := DR.2.2.2 _ (hlast z hz hPz) hev'
  rw [hmy, ← htrl]
  ring

end SymPlGH.Paper.Section15Steps
