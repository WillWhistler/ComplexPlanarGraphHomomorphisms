module

public import SymPlGH.Paper.Section15PiecesChartDualRestPaths
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsFinal
public import SymPlGH.Paper.Section15PiecesChartDualT2e
public import SymPlGH.Paper.Section15T2eRestPathsFull
public import SymPlGH.Paper.Section15T2eRunsStar
public import SymPlGH.Paper.Section15T2eCoordsFullClauseI

/-!
# Lemma 15.75 (T2e) as printed, from the readings of the runs

* `SameKindClosures`, `RightCloseRead`: the closures of an operator of the kind from the left and from the right are
  operators of the same kind; the closure of the last letters from the right is read as the partial trace over their
  factors, for isometric readings of two consecutive runs;
* `chart_dual_rest_runs_full`: clause (ii) of `T2eCoordsFull` from the isometric readings of the runs;
* `t2eCoordsFull_of_runs`, `t2eCoordsFull_of_setting`: **`T2eCoordsFull`** in the setting of (T2).

Paper: Lemma 15.75 (T2e).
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

/-- **The closures of an operator of the kind are of the same kind** (Lemma 15.75 (T2e)): for `T = T₁ T′` at the cuts
`e` and `ẽ = f`, the closure of an operator of the kind on `eT` from the left is of the kind on `ẽT′`, and from the right
of the kind on `eT₁`. -/
def SameKindClosures (xs ys : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  ∀ K, CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e (xs ++ ys) K →
    CutKindOp M xfer roots conj keep positive d lxfer hpc hper R f ys
      (closeLeftStr M xfer roots conj keep positive d lxfer hpc R ys xs K) ∧
    CutKindOp M xfer roots conj keep positive d lxfer hpc hper R e xs (closeRightStr (q := q) xs ys K)

/-- **The closure from the right is read as the partial trace** (Lemma 15.75 (T2e)): in the setting of the rest of a
string (the cuts `e`, `ẽ = f` and the inverse `τ` of the transport along `T₁`, the word chains and the paths, the
closures `dd L` of the pieces), for isometric readings `Ξ₁` of `T₁` at `e` and `Ξ′` of `T′` at `ẽ` in the carried
coordinates, with the physical reading of the whole string at `e`, the
operator left on `eT₁` by the closure of the letters of `T′` from the right has as matrix at `e` the partial trace over `S′` of the matrix at
`e` of the operator on `eT`, in the Koszul reading. -/
def RightCloseRead (O : OuterOpening (shoreFamily M)) (dd : ℂ) (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ) : Prop :=
  ∀ {k₀ k₁ e f g : Fin k → ℂ}, CU O k₀ e → CU O k₁ f → dd ≠ 0 →
    (∀ x, Codes.ptrR (GG x) = dd • LA (LE (GG x))) →
    (∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = dd • LA (RE (GG x))) →
    PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O →
    ∀ (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort)),
    InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ →
    InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ →
    ChartSignedAppend.SplitAssoc ω → (∀ j : ω.S (zw ys.length), (ω.split [] (zw ys.length) j).2 = j) →
    WC O xs e f → WC O ys f g → WC O (xs ++ ys) e g →
    ∀ (p : Fin xs.length → PA) (p' : Fin ys.length → PA),
    PathG O xs e f p → PathG O ys f g p' →
    ∀ {S₁ S' : Type} [Fintype S₁] [DecidableEq S₁] [Fintype S'] [DecidableEq S']
      {par₁ : S₁ → ZMod 2} {par' : S' → ZMod 2}
      {Ξ₁ : (ω.S (zw xs.length) → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ}
      {Ξ' : ((ω.carried τ).S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S' S' ℂ} {δ₁ δ₂ : ℂ},
    ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R e ω xs p μ₀ (Sw xs.length) ((Uword) e xs.length p)
      (SPM e μ₀ xs.length) S₁ par₁ Ξ₁ dd δ₁ →
    ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R f (ω.carried τ) ys p' μ₀ (Sw ys.length) ((Uword) f ys.length p')
      (SPM f μ₀ ys.length) S' par' Ξ' dd δ₂ →
    ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O →
    Phys e (xs ++ ys) (chartAppendPairs xs ys p p') μ₀ (Sw (xs ++ ys).length)
      ((Uword) e (xs ++ ys).length (chartAppendPairs xs ys p p')) →
    ∀ z ∈ (Kc e).maps [] (zw (xs ++ ys).length),
      DP e (xs ++ ys).length (chartAppendPairs xs ys p p') * z = z →
      ∀ n ∈ (Kc e).maps [] (zw xs.length), DP e xs.length p * n = n →
      Ch e xs (Uv n) = closeRightStr (q := q) xs ys (Ch e (xs ++ ys) (Uv z)) →
        Ξ₁ (stringColOf (ω.ω [] (zw xs.length) n)) = ptrRightOf (Equiv.refl (S₁ × S'))
          ((koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par (zw ys.length)) par₁ Ξ₁ Ξ')
            (stringColOf (ω.ω [] (zw (xs ++ ys).length) z)))

set_option maxHeartbeats 1400000 in
/-- **Clause (ii) of (T2e) as printed from the isometric readings of the runs**, with the closures of an operator of
the kind of the same kind and the closure from the right read as the partial trace. -/
theorem chart_dual_rest_runs_full (O : OuterOpening (shoreFamily M))
    {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, Codes.ptrR (GG x) = (r : ℂ) • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = (r : ℂ) • LA (RE (GG x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ)
    (Hruns : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (Kc c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ₀ (Sw (L.map Prod.fst).length)
          ((Uword) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length) S par Ξ (r : ℂ) δ)
    (HS : ∀ (xs ys : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) (p : Fin xs.length → PA),
      CU O k₀ e → CU O k₁ f → PathG O xs e f p →
      SameKindClosures M xfer roots conj keep positive d lxfer hpc hper R xs ys e f)
    (HR : RightCloseRead M xfer roots conj keep positive d lxfer hpc hper R O (r : ℂ) Sw)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f))
    (hinv : InvTransport M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ)
    (hiw : InvTransportW M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f τ.τ)
    (hsplit : ChartSignedAppend.SplitAssoc ω)
    (hnil : ∀ n (j : ω.S (zw n)), (ω.split [] (zw n) j).2 = j)
    (L' : List (Cs.X pieceSort × (Fin k → ℂ)))
    (hL' : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2)))
      (L'.map fun p => (GG p.1, p.2))) :
    T2eRestFull M xfer roots conj keep positive d lxfer hpc hper R e f ω τ (L.map Prod.fst) (L'.map Prod.fst) := by
  have hx := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨hl, hr', hclose, honto, hk₀, hL₀, he, hf, _⟩ := id h
  have hk₁ := chart_string_runs_end hk₀ hL₀
  obtain ⟨g, hrch⟩ := stringReach_of_runs M xfer roots conj keep positive d lxfer hpc hper R O hl hr' L' hk₁ hL' hf
  have hs := t2Setting_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hl hr' hclose honto L' hk₁ hL' hf hrch
  have hy := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L' hs
  have hdd : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  obtain ⟨p, hp⟩ := chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O _ hdd hR hletter hx
  obtain ⟨p', hp'⟩ := chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O _ hdd hR hletter hy
  have hpT := chart_close_path_append M xfer roots conj keep positive d lxfer hpc R O _ _ hp hp'
  have ht := t2Setting_append_join M xfer roots conj keep positive d lxfer hpc hper R O L L' h hs
  have hw := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O (L ++ L') ht
  have hfull := Hruns (L ++ L') k₀ e g ht ω
  rw [List.map_append] at hw hfull
  obtain ⟨S₁, i₁, d₁, par₁, Ξ₁, δ₁, R₁⟩ := Hruns L k₀ e f h ω p hp
  obtain ⟨S', i', d', par', Ξ', δ', R'⟩ := Hruns L' _ f g hs (ω.carried τ) p' hp'
  obtain ⟨S₀, i₀, d₀, par₀, Ξ₀, δ₀, R₀⟩ := hfull _ hpT
  obtain ⟨a, b, c, g', i, j, l, _⟩ := R₀.1.1
  exact chart_dual_rest_paths_full M xfer roots conj keep positive d lxfer hpc hper R O he hf hdd hR hL honto ω τ _ _ hinv hiw hsplit (hnil _)
    hx hy hw p p' hp hp' Sw R₁ R' hletter (HS _ _ _ _ e f p he hf hp)
    (HR he hf hdd hR hL honto ω τ _ _ hinv hiw hsplit (hnil _) hx hy hw p p' hp hp' R₁ R' hletter ⟨a, b, c, g', i, j, l⟩)
    ⟨a, b, c, g', i, j, l⟩

set_option maxHeartbeats 1600000 in
/-- **(T2e) in the signed coordinates, as printed, from the isometric readings of the runs** (Lemma 15.75 (T2e)): in
the setting of (T2), `T2eCoordsFull`: clause (i) from the readings keeping adjoints along the runs
(`runs_star_of_setting_letters`), clause (ii) from `chart_dual_rest_runs_full`. -/
theorem t2eCoordsFull_of_runs (O : OuterOpening (shoreFamily M))
    {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, Codes.ptrR (GG x) = (r : ℂ) • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = (r : ℂ) • LA (RE (GG x)))
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ)
    (Hiso : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (kk c f : Fin k → ℂ), TSe O L kk c f →
      ∀ (ω : CutSignedCoords (Kc c)) (p : Fin (L.map Prod.fst).length → PA), PathG O (L.map Prod.fst) c f p →
      ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (par : S → ZMod 2)
        (Ξ : (ω.S (zw (L.map Prod.fst).length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (δ : ℂ),
        ChartDualReadingIso M xfer roots conj keep positive d lxfer hpc hper R c ω (L.map Prod.fst) p μ₀ (Sw (L.map Prod.fst).length)
          ((Uword) c (L.map Prod.fst).length p) (SPM c μ₀ (L.map Prod.fst).length) S par Ξ (r : ℂ) δ)
    (HS : ∀ (xs ys : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) (p : Fin xs.length → PA),
      CU O k₀ e → CU O k₁ f → PathG O xs e f p →
      SameKindClosures M xfer roots conj keep positive d lxfer hpc hper R xs ys e f)
    (HR : RightCloseRead M xfer roots conj keep positive d lxfer hpc hper R O (r : ℂ) Sw)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f) :
    T2eCoordsFull M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) k₀
      (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2))) e f := by
  intro ω τ hinv hiw
  refine ⟨fun L' hL' => t2eCoordsFull_clause_i M xfer roots conj keep positive d lxfer hpc hper R O hletter
    (runs_star_of_setting_letters M xfer roots conj keep positive d lxfer hpc hper R O hr hR hL Sw Hiso hletter)
    L h ω L' hL', fun L' hL' => ?_⟩
  exact chart_dual_rest_runs_full M xfer roots conj keep positive d lxfer hpc hper R O hr hR hL hletter Sw Hiso HS HR L h
    ω τ hinv hiw ω.split_assoc (fun n j => ω.split_unitL [] _ rfl j) L' hL'

set_option maxHeartbeats 1600000 in
/-- **(T2e) in the signed coordinates, as printed, in the setting of (T2)** (Lemma 15.75 (T2e)), from the signed
reading of every cut piece (Lemma 15.72(ii)), the closures of an operator of the kind of the same kind, and the closure
from the right read as the partial trace: `T2eCoordsFull`. -/
theorem t2eCoordsFull_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O)
    {r : ℕ} (hr : 0 < r)
    (hR : ∀ x, Codes.ptrR (GG x) = (r : ℂ) • LA (LE (GG x)))
    (hL : ∀ x, Codes.ptrL (CP * GG x * (CP)ᴴ) = (r : ℂ) • LA (RE (GG x)))
    (hread : ∀ (x : Cs.X pieceSort) (b : Fin k → ℂ),
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) b →
      leftCut M xfer roots conj keep positive d lxfer hpc R b (GG x) ≠ 0 →
      ∀ i j, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R b i j,
          pieceChartN M xfer roots conj keep positive d lxfer hpc R b (GG x) a ≠ 0) →
        ∀ ω : CutSignedCoords (Kc b), CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R ω x b i j r)
    (HS : ∀ (xs ys : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) (p : Fin xs.length → PA),
      CU O k₀ e → CU O k₁ f → PathG O xs e f p →
      SameKindClosures M xfer roots conj keep positive d lxfer hpc hper R xs ys e f)
    (HR : ∀ Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ,
      RightCloseRead M xfer roots conj keep positive d lxfer hpc hper R O (r : ℂ) Sw) :
    T2eCoordsFull M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) k₀
      (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2))) e f := by
  obtain ⟨Sw, H⟩ := chart_dual_runs_setting_iso M xfer roots conj keep positive d lxfer hpc hper R O hread
  exact t2eCoordsFull_of_runs M xfer roots conj keep positive d lxfer hpc hper R O hr hR hL hletter Sw H HS (HR Sw) L h

end SymPlGH.Paper.Section15Steps
