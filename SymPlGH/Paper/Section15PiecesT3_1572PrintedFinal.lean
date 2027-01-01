module

public import SymPlGH.Paper.Section15PiecesT3_1572RealiseCells
public import SymPlGH.Paper.Section15PiecesT3_1572ProjVectorMain
public import SymPlGH.Paper.Section15PiecesT3_1572NestedCup
public import SymPlGH.Paper.Section15PiecesChartAppendDisplay

/-!
# Lemma 15.76 ((T3) insertion) at the cells, as printed

* `Lemma1576Printed`: the statement of Lemma 15.76 as printed at a cell;
* `lemma_15_76_printed_cells`: **Lemma 15.76** as printed at a cell, with `ẽ` the cut reached after `T₁`.

Paper: Lemma 15.76.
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



/-- **The statement of Lemma 15.76 ((T3) insertion) as printed** at a cell, for a string `Lw` of pieces running from
`k₀`: the clauses (i) to (iv) of `lemma_15_76_printed_cells`. -/
def Lemma1576Printed {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M)) (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) (k₀ : Fin k → ℂ) : Prop :=
    ∀ (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))), Lw = Lw₁ ++ (LwI ++ Lw₂) →
    ∀ {e : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
    ∀ {et : Fin k → ℂ}, (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringReach (IsCProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O) e
        (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)) et →
    ∀ {Sc : (Fin k → ℂ) → Prop}, (∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w) →
    ∀ {arc : Matrix (Fin k × strType q₀ (doubledWord (LwI.map Prod.fst).length)) (Fin k × strType q₀ (doubledWord 0)) ℂ},
    ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc (frobRegAlg Rs)
      (LwI.map Prod.fst) arc →
    Ps (LwI.map Prod.fst) * arc = arc → arc ≠ 0 →
    ∀ {κ : ℂ}, arcᴴ * arc = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) →
    ArcPassLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs (A := LwI.map Prod.fst) (B := []) arc ∧
    ∃ x' : LL k (zw (LwI.map Prod.fst).length) → ℂ, vc _ x' ∈ (CL e).maps [] (zw (LwI.map Prod.fst).length) ∧
    ∀ X : Matrix (Fin k × (DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) (Fin k × (DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ,
    StringRealisableOp Yc hper hpc Rs ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length X → X * X = X →
    (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * X =
      X * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ))) →
    (∀ z, X * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length z = numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length z * X) →
    (∃ h ∈ (CL e).maps [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length), Ch e ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) * X * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst))) ∧
    ∀ h ∈ (CL e).maps [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length), Ch e ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) * X * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) →
      insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) arc ((leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) * X * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst))) =
          κ • Ch e ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))) (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) (MU h) x') ∧
      (∀ (K : CutSignedCoords (CL e)) (φ : Matrix (K.S (zw (LwI.map Prod.fst).length)) (K.S []) ℂ),
        CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) x' φ →
        K.ω [] (zw ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length) (vc _ (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) (MU h) x')) =
          midCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) φ * K.ω [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) h) ∧
      (∀ (K : CutSignedCoords (CL e)) (φ : Matrix (K.S (zw (LwI.map Prod.fst).length)) (K.S []) ℂ),
        CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) x' φ →
        ∀ (B₁ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst).length)
          (BI : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (LwI.map Prod.fst).length)
          (B₂ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₂.map Prod.fst).length) (ψ : BI.W → ℂ),
        ZeroWordReading.read Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper BI (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper φ) =
          Matrix.vecMulVec ψ (star ψ) →
        readTriple Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) B₁ BI B₂
            (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
              (K.ω [] (zw ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length)
                (vc _ (κ • insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) (MU h) x')))) =
          κ • gapSigned BI.par B₂.par
            (readPair Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (Lw₁.map Prod.fst) (Lw₂.map Prod.fst) B₁ B₂
              (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (K.ω [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) h)))
            (Matrix.vecMulVec ψ (star ψ)))

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.76 ((T3) insertion)** at a cell, as printed, the lifts taken at all places, with `ẽ` the cut reached
after `T₁` from the cut `e` under `k₀` (Lemma 15.74 (T1)): the clauses (i) to (iv) of `lemma_15_76_printed_cells_full`. -/
theorem lemma_15_76_printed_cells (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) :
    ∀ (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))), Lw = Lw₁ ++ (LwI ++ Lw₂) →
    ∀ {e : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
    ∀ {et : Fin k → ℂ}, (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringReach (IsCProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O) e
        (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)) et →
    ∀ {Sc : (Fin k → ℂ) → Prop}, (∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w) →
    ∀ {arc : Matrix (Fin k × strType q₀ (doubledWord (LwI.map Prod.fst).length)) (Fin k × strType q₀ (doubledWord 0)) ℂ},
    ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc (frobRegAlg Rs)
      (LwI.map Prod.fst) arc →
    Ps (LwI.map Prod.fst) * arc = arc → arc ≠ 0 →
    ∀ {κ : ℂ}, arcᴴ * arc = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) →
    ArcPassLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs (A := LwI.map Prod.fst) (B := []) arc ∧
    ∃ x' : LL k (zw (LwI.map Prod.fst).length) → ℂ, vc _ x' ∈ (CL e).maps [] (zw (LwI.map Prod.fst).length) ∧
    ∀ X : Matrix (Fin k × (DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) (Fin k × (DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ,
    StringRealisableOp Yc hper hpc Rs ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length X → X * X = X →
    (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * X =
      X * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ))) →
    (∀ z, X * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length z = numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length z * X) →
    (∃ h ∈ (CL e).maps [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length), Ch e ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) * X * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst))) ∧
    ∀ h ∈ (CL e).maps [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length), Ch e ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) * X * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) →
      insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) arc ((leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ((DWn) ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) ℂ)) * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) * X * Ps ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst))) =
          κ • Ch e ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))) (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) (MU h) x') ∧
      (∀ (K : CutSignedCoords (CL e)) (φ : Matrix (K.S (zw (LwI.map Prod.fst).length)) (K.S []) ℂ),
        CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) x' φ →
        K.ω [] (zw ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length) (vc _ (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) (MU h) x')) =
          midCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) φ * K.ω [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) h) ∧
      (∀ (K : CutSignedCoords (CL e)) (φ : Matrix (K.S (zw (LwI.map Prod.fst).length)) (K.S []) ℂ),
        CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) x' φ →
        ∀ (B₁ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst).length)
          (BI : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (LwI.map Prod.fst).length)
          (B₂ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₂.map Prod.fst).length) (ψ : BI.W → ℂ),
        ZeroWordReading.read Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper BI (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper φ) =
          Matrix.vecMulVec ψ (star ψ) →
        readTriple Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) B₁ BI B₂
            (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
              (K.ω [] (zw ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length)
                (vc _ (κ • insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) (MU h) x')))) =
          κ • gapSigned BI.par B₂.par
            (readPair Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (Lw₁.map Prod.fst) (Lw₂.map Prod.fst) B₁ B₂
              (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (K.ω [] (zw ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) h)))
            (Matrix.vecMulVec ψ (star ψ)))
  := by
  have hA2 : ∀ (xs : List (Cs.X pieceSort)) {X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ},
      StringRealisableProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs xs.length X → StringLiftPassed Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs xs.length X →
      IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (stringHalfGram Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc xs.length (Ps xs * X * Ps xs)) :=
    fun xs X hX hp => chart_arc_a2 Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (hper := hper) (R := Rs) O xs (stringCupData Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc xs.length) hX hp
  exact lemma_15_76_printed_cells_full_of_setting Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL
    (by
      intro Sc TI arc κ et hSc ha hfix hκ kk het haa et' hch hsurj
      exact arcRealise_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O hA2 hSc ha hfix hκ het haa hch hsurj)
    (realisableProj_map_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O hk₀ hA2)
    (fun L₁ _ _ _ h => strRelWProdLaw_of_chain hper (isNumCentralProj_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ h)
      (wordChain_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ h))
    (t2eCoords_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O (zeroAlgTheta_isLiftMap_cell Yc hper hpc Rs O))
    (fun u hu hB _ => chart_append_display Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hu hB hper O)

end SymPlGH.Paper.Section15Steps
