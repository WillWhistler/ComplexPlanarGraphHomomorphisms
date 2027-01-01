module

public import SymPlGH.Paper.Section15PiecesChartDualPathFacts
public import SymPlGH.Paper.Section15PiecesChartDualRestPaths
public import SymPlGH.Paper.Section15T2eCoordsFullRest
public import SymPlGH.Paper.Section15KindHasVector
public import SymPlGH.Paper.Section15ChartDualRunsIso

/-!
# Lemma 15.75 (T2e) as printed: the rest of a string along two consecutive paths

* `chart_dual_rest_paths_full`: **clause (ii) of (T2e) as printed** (`T2eRestFull`) on two consecutive paths, from
  isometric readings of the two parts, the closures of an operator of the kind of the same kind, and the closure from
  the right read as the partial trace.

Paper: Lemma 15.75 (T2e) and its proof, *the rest of a string*.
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
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uvec" => unitVecNil M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dmn" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dw" => fun n : ℕ => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wh" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "insT" => fun b : Matrix (LL k V₁) (LL k []) ℂ =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Dw) (xs ++ ys).length) ((Dw) (xs ++ ys).length) ℂ)) *
    PS (xs ++ ys) * Ot ys xs (Ch f ys (Uv b)) * PS (xs ++ ys)


set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Met" => ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R


set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Krd" => koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par V₁) par₁ Ξ₁ Ξ'

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((PL₀).choose_spec.choose * (PL₀).chooseᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "hfl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RestI" => RestInputs M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

set_option maxHeartbeats 1800000 in
/-- **The trace of the left multiplication by a nonzero numbered central projection is not zero**: `L_e` is a nonzero
self-adjoint idempotent, so `tr L_e = tr(L_e^* L_e) ≠ 0`. -/
theorem leftMulR_trace_ne_of_cut {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : e ≠ 0) : (leftMulR (frobRegAlg R) e).trace ≠ 0 := by
  have hadj : (leftMulR (frobRegAlg R) e)ᴴ = leftMulR (frobRegAlg R) e := by
    rw [frobRegAlg_leftMulR_adj, hc.2.2]
  have hidem : leftMulR (frobRegAlg R) e * leftMulR (frobRegAlg R) e = leftMulR (frobRegAlg R) e := by
    rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hc.2.1]
  intro h0
  have h1 : ((leftMulR (frobRegAlg R) e)ᴴ * leftMulR (frobRegAlg R) e).trace = 0 := by rw [hadj, hidem, h0]
  have h2 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h1
  apply he
  rw [← StepsBimoduleMaps.leftMulR_mulVec_unit (frobRegAlg R) (frobRegAlg_mul_unit R) e, h2, Matrix.zero_mulVec]

/-- **Clause (ii) of (T2e) as printed on two consecutive paths** (Lemma 15.75 (T2e), *the rest of a string*): from
isometric readings of the two parts, the readings keep adjoints and give vectors, the Koszul reading of the whole keeps
adjoints, and with the closures of an operator of the kind of the same kind and the closure from the right read as the
partial trace, `T2eRestFull`. -/
theorem chart_dual_rest_paths_full (O : OuterOpening (shoreFamily M))
    {k₀ k₁ e f g : Fin k → ℂ} (he : CU O k₀ e) (hf : CU O k₁ f)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hR : ∀ x, Codes.ptrR (GG x) = dd • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = dd • LA (RE (GG x)))
    (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (hinv : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ) (hiw : InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (hsplit : ChartSignedAppend.SplitAssoc ω) (hnil : ∀ j : ω.S V₁, (ω.split [] V₁ j).2 = j)
    (hx : WC O xs e f) (hy : WC O ys f g) (ht : WC O (xs ++ ys) e g)
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA)
    (hp : PathG O xs e f p) (hp' : PathG O ys f g p')
    (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ)
    {S₁ S' : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S'] [DecidableEq S']
    {par₁ : S₁ → ZMod 2} {par' : S' → ZMod 2}
    {Ξ₁ : (ω.S W₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ}
    {Ξ' : ((ω.carried τ).S V₁ → ℂ) →ₗ[ℂ] Matrix S' S' ℂ}
    {δ₁ δ₂ : ℂ}
    (RLI₁ : ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R e ω xs p μ₀ (Sw xs.length) ((Uword) e xs.length p)
      (SPM e μ₀ xs.length) S₁ par₁ Ξ₁ dd δ₁)
    (RLI' : ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys p' μ₀ (Sw ys.length) ((Uword) f ys.length p')
      (SPM f μ₀ ys.length) S' par' Ξ' dd δ₂)
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (hsame : ∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K →
      CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f ys
        (closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs K) ∧
      CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr (q := q) xs ys K))
    (hright : ∀ z ∈ (Kc e).maps [] (zw (xs ++ ys).length),
      DP e (xs ++ ys).length (chartAppendPairs xs ys p p') * z = z →
      ∀ n ∈ (Kc e).maps [] (zw xs.length), DP e xs.length p * n = n →
      Ch e xs (Uv n) = closeRightStr (q := q) xs ys (Ch e (xs ++ ys) (Uv z)) →
        Ξ₁ (stringColOf (ω.ω [] (zw xs.length) n)) = ptrRightOf (Equiv.refl (S₁ × S'))
          ((koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ')
            (stringColOf (ω.ω [] (zw (xs ++ ys).length) z))))
    (hphys : Phys e (xs ++ ys) (chartAppendPairs xs ys p p') μ₀ (Sw (xs ++ ys).length)
      ((Uword) e (xs ++ ys).length (chartAppendPairs xs ys p p'))) :
    T2eRestFull M xfer roots conj keep positive d lxfer hpc hper R e f ω τ xs ys := by
  obtain ⟨RL₁, ν₁, hi₁⟩ := RLI₁
  obtain ⟨RL', ν₂, hi'⟩ := RLI'
  have hc := (chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O he).1
  have hd := (chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O hf).1
  have hpT := chart_close_path_append M xfer roots conj keep positive d lxfer hpc R O xs ys hp hp'
  let pT := chartAppendPairs xs ys p p'
  have hi := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O xs he hdd hR hp).1
  have hfac := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O (xs ++ ys) he hdd hR hpT).2
  have hU := (PL₀).choose_spec.choose_spec.1
  have hml := (PL₀).choose_spec.choose_spec.2
  have hP := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 _ pT
  have hm := chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R hU hml e (xs ++ ys).length
  have hu := chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc he.1 _ pT
  have ha := chart_domain_append_transport M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 τ xs ys hx hinv hiw p p'
  have hg := chart_signed_glue M xfer roots conj keep positive d lxfer hpc hper R hU hml O hc he.1 hd hf.1 τ xs hx hinv hiw ω hsplit ys
  have hun := chart_signed_append_unit M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc he.1 hd hf.1 ω τ xs ys hx hinv hiw p p'
  have htot := chart_dual_append M xfer roots conj keep positive d lxfer hpc hper R e f ω τ hc.2.1 hc.1 xs ys
    p μ₀ _ _ _ S₁ par₁ Ξ₁ RL₁ p' μ₀ _ _ _ S' par' Ξ' RL' pT μ₀ _ _ hphys hP hm hu ha hg hun
  have hiT := chart_insert_physical M xfer roots conj keep positive d lxfer hpc hper R hfl₀ xs ys O hdd hL honto hc he.1 hd hf.1 hx τ hiw
    p p' pT ha hi hfac
  have hs₁ := RL₁.1.2.2.2.2.2.2.2
  have hr := t2eCoords_rest M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 ω τ xs ys p p' pT ha hphys.2.2.2.2.2.1 _
    hi RL₁.1.2.2.1.1 hs₁.2.2.2.2.2.2.1.1 hiT
  have htr := (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O xs hc hdd hR hL hx).1
  have mt : Met e ω (xs ++ ys) pT (δ₁ * δ₂) := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R e ω (xs ++ ys) pT μ₀ _ _ _ _ _ _ _ _ hc htot
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O (xs ++ ys) hc hdd hR hL ht).2
  have ms : Met f (ω.carried τ) ys p' δ₂ := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys p' μ₀ _ _ _ _ _ _ _ _ hd RL'
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O ys hd hdd hR hL hy).2
  have hq := chart_dual_tail M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 ω τ xs ys p p' pT ha _ hi hiT hinv htr
    RL'.2.1 mt ms hnil RL₁ Ξ'
  have hEq : ∀ (zs : List (Cs.X pieceSort)) {c : Fin k → ℂ}, Cp c →
      ((LA c ⊗ₖ (1 : Matrix ((Dw) zs.length) ((Dw) zs.length) ℂ)) * PS zs)ᴴ =
        (LA c ⊗ₖ (1 : Matrix ((Dw) zs.length) ((Dw) zs.length) ℂ)) * PS zs := by
    intro zs c hcc
    rw [Matrix.conjTranspose_mul, chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R,
      chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hcc,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R]
  have hte : (LA e).trace ≠ 0 := leftMulR_trace_ne_of_cut M xfer roots conj keep positive d lxfer hpc R hc he.2.2.2.2.1
  have m₁ : Met e ω xs p δ₁ := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R e ω xs p μ₀ _ _ _ _ _ _ _ _ hc RL₁
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O xs hc hdd hR hL hx).2
  have hPT := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O (xs ++ ys) he hdd hR hpT).1
  have hP' := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O ys hf hdd hR hp').1
  have htf : (LA f).trace ≠ 0 := by rw [← htr]; exact hte
  have S₁' := readingKeepsAdjoints_of_iso_at M xfer roots conj keep positive d lxfer hpc hper R O e hc he.1 ω xs p μ₀ _ _ _ S₁ par₁ Ξ₁
    RL₁.1 hi hi₁ m₁ (mul_ne_zero hte RL₁.2.1) (hEq xs hc)
    (kindHasVector_of_path M xfer roots conj keep positive d lxfer hpc R hper O hdd hR hletter honto xs he hx hp)
  have S'' := readingKeepsAdjoints_of_iso_at M xfer roots conj keep positive d lxfer hpc hper R O f hd hf.1 (ω.carried τ) ys p' μ₀ _ _ _ S' par' Ξ'
    RL'.1 hP' hi' ms (mul_ne_zero htf RL'.2.1) (hEq ys hd)
    (kindHasVector_of_path M xfer roots conj keep positive d lxfer hpc R hper O hdd hR hletter honto ys hf hy hp')
  exact t2eCoordsFull_rest_of_readings M xfer roots conj keep positive d lxfer hpc hper R O e f ω τ hc.2.1 hc.1 xs ys
    p μ₀ _ _ _ S₁ par₁ Ξ₁ RL₁.1 p' μ₀ _ _ _ S' par' Ξ' RL'.1 pT μ₀ _ _ hphys hP hm hu ha hg hun hiT hr hq
    S₁'.2.1 S₁'.2.2 S''.2.1 S''.2.2 hc he.1 hPT hi₁ hi' mt (mul_ne_zero hte (mul_ne_zero RL₁.2.1 RL'.2.1)) (hEq (xs ++ ys) hc)
    (kindHasVector_of_path M xfer roots conj keep positive d lxfer hpc R hper O hdd hR hletter honto (xs ++ ys) he ht hpT)
    hsame hright

end SymPlGH.Paper.Section15Steps
