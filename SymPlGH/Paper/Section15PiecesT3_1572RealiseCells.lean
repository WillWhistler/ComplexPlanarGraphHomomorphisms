module

public import SymPlGH.Paper.Section15PiecesT3_1572PlacesCells
public import SymPlGH.Paper.Section15PiecesChartArcCup
public import SymPlGH.Paper.Section15PiecesT3_1572ArcProduct
public import SymPlGH.Paper.Section15PiecesT3_1572ArcLift
public import SymPlGH.Paper.Section15PiecesT3_1572UnitLift
public import SymPlGH.Paper.Section15PiecesChartProductLift
public import SymPlGH.Paper.Section15PiecesT2_1572OnePieceOnto

/-!
# Lemma 15.76 ((T3) insertion) at the cells: the lift realisation of the arcs and of realisable projections

* `arcRealise_cell`: `E_arc = ϰ⁻¹ a a^*` is the chart of a map of the calculus from the unit;
* `realisableProj_map_cell`: the cut of a realisable projection on a string from `k₀` is the chart of a map of the
  calculus from the unit.

Paper: Lemma 15.76, the proof; Lemma 15.75 (T2e).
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

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell


variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)
  (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => fun (u : (Z₀).L → ℂ) (n : ℕ) => chartPure (frobRegAlg Rs).unit (stringUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc u n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q₀ (doubledWord n)



/-- **The lift realisation of the arcs at a cell** (Lemma 15.76, the proof): for a system of labelled arcs `a` on
`T_I`, cut by elements of `𝒞`, fixed by the pieces of `T_I`, with `a^* a = ϰ` times a cut `ẽ`, and a chain of cuts from
`ẽ` along `T_I`, the projection `E_arc = ϰ⁻¹ a a^*` is the chart at `ẽ` of a map of the calculus from the unit, given
`A2` (the half Gram of a realisable projection passed by the lifts is a map of the lifts). -/
theorem arcRealise_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (hA2 : ∀ (xs : List (Cs.X pieceSort)) {X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ},
      StringRealisableProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs xs.length X → StringLiftPassed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs xs.length X →
      IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (stringHalfGram Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc xs.length (Ps xs * X * Ps xs)))
    {Sc : (Fin k → ℂ) → Prop} (hSc : ∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w)
    {TI : List (Cs.X pieceSort)}
    {arc : Matrix (Fin k × strType q₀ (doubledWord TI.length)) (Fin k × strType q₀ (doubledWord 0)) ℂ}
    (ha : ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc
      (frobRegAlg Rs) TI arc)
    (hfix : Ps TI * arc = arc) {κ : ℂ} (hκ : κ ≠ 0) {kk et : Fin k → ℂ}
    (het : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O kk et)
    (haa : arcᴴ * arc = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)))
    {et' : Fin k → ℂ} (hch : WordChain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O TI et et')
    (hsurj : OnePieceOnto Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O) :
    ∃ bz ∈ (CL et).maps [] (zw TI.length), Ch et TI (MU bz) = κ⁻¹ • (arc * arcᴴ) := by
  obtain ⟨fl, hfl⟩ := chartUnitLift_exists Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
  obtain ⟨U, ml, hU, hml⟩ := chartProductLift_exists Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
  have hu := bundleUnitVec_pass_block Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hfl
  have hB := chart_physical_slices_unit Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hfl
  have hS : ArcVecSide Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O Sc := arcVecSide_of_cut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hfl hu hB O (hostDB_ne_zero_cell Yc)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) (pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O)
    hU hml (fun z hz => (hSc z hz).1) hsurj
  have hE : ArcVecEnclose Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O Sc := arcVecEnclose_of_cut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hfl hu hB O (hostDB_ne_zero_cell Yc)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) (pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O)
    hU hml hSc hsurj
  have hcup : ArcVecCup Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O := chart_arc_cup Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (hostDB_ne_zero_cell Yc)
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    (chartGramActiveLetters_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
    (pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O) hA2
  exact arcSystemM_arcProj_vec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O hSc ha hfix hκ het haa hch hS hE hcup

/-- **The cut of a realisable projection on a string is the chart of a map from the unit** at a cell (the projection
rule, Lemma 15.75 (T2e)): for a string `L′` running from a minimal realisable `k₀`, a cut `e` under `k₀` and a
realisable projection `X` on the string commuting with the two actions, `(L_e ⊗ 1) T X T` is the chart at `e` of a map
of the calculus from the unit, given `A2`. -/
theorem realisableProj_map_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M)) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hA2 : ∀ (xs : List (Cs.X pieceSort)) {X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ},
      StringRealisableProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs xs.length X → StringLiftPassed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs xs.length X →
      IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (stringHalfGram Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc xs.length (Ps xs * X * Ps xs))) :
    ∀ {e : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
      ∀ L' : List (Cs.X pieceSort × (Fin k → ℂ)),
      (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
        (L'.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)) →
      ∀ X : Matrix (Fin k × (DWn) (L'.map Prod.fst).length) (Fin k × (DWn) (L'.map Prod.fst).length) ℂ,
      StringRealisableOp Yc hper hpc Rs (L'.map Prod.fst).length X → X * X = X →
      (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) (L'.map Prod.fst).length) ((DWn) (L'.map Prod.fst).length) ℂ)) * X =
        X * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) (L'.map Prod.fst).length) ((DWn) (L'.map Prod.fst).length) ℂ))) →
      (∀ z, X * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (L'.map Prod.fst).length z =
        numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (L'.map Prod.fst).length z * X) →
      ∃ h ∈ (CL e).maps [] (zw (L'.map Prod.fst).length),
        Ch e (L'.map Prod.fst) (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ
          (1 : Matrix ((DWn) (L'.map Prod.fst).length) ((DWn) (L'.map Prod.fst).length) ℂ)) *
          Ps (L'.map Prod.fst) * X * Ps (L'.map Prod.fst) := by
  intro e he L' hL' X hXr hXi hXl hXrt
  obtain ⟨e', ⟨hcut', hrun', hne'⟩, -⟩ := (lemma_15_74_printed_of_leftright Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
    (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) L' hk₀ hL').1 e he
  have hset : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L' k₀ e e' :=
    ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O,
      ⟨_, hostDB_ne_zero_cell Yc, fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x,
        ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x⟩⟩,
      pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O, hk₀, hL', he, hcut', hrun', hne'⟩
  have hw := wordChain_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L' hset
  exact chart_arc_map Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (hostDB_ne_zero_cell Yc)
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    (chartGramActiveLetters_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
    (pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O) hA2 (L'.map Prod.fst) he hw ⟨hXr, hXi, hXl, hXrt⟩

end SymPlGH.Paper.Section15Steps
