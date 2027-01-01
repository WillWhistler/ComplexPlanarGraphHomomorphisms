module

public import SymPlGH.Paper.Section15PiecesT3_1572AtCellsInputs
public import SymPlGH.Paper.Section15PiecesT3_1572MatrixForm

/-!
# Lemma 15.76 ((T3) insertion) at the cells: the matrix form

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`, from the product of the chart of `ι x` with the placed projection of the arcs
(`InsertProductTarget`) and the passage of that projection by the words (`ArcProjPass`).

* `lemma_15_76_iv_at_cells_of_inputs`: the vector of `ins(X)` is `ϰ` times the inserted vector, and its matrix at `e`
  is `ϰ (ψψ^* ⊗ ω_e(X))`, carried to the order of the points by the signed exchanges.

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
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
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
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.76 ((T3) insertion), the matrix form**, at a cell, the lifts taken at all places: for a unit `u` of
`𝖠₀`, a system of labelled arcs `arc` on `T_I` with `arc^* arc = ϰ` times the cut `ẽ` reached after `T₁`, `z` the
vector of `E_arc = ϰ⁻¹ arc arc^*`, `x′` the vector of `T_I` carried along `T₁` to `z`, `φ` its column in the
coordinates `K` at `e` carried along `T₁`, and readings `B₁`, `B_I`, `B₂` of the words of `T₁`, `T_I` and `T₂` as
matrices in which the vector of `E_arc` has the matrix `ψψ^*`: for every vector `x` of `T₁ T₂` at `e` (the vector of
`X`), the vector of `ins(X) = (1 ⊗ arc ⊗ 1) X (1 ⊗ arc^* ⊗ 1)` is `ϰ` times the inserted vector `x″`, and the matrix
at `e` of that vector is `ϰ (ψψ^* ⊗ ω_e(X))`, carried to the order of the points by the signed exchanges. -/
theorem lemma_15_76_iv_at_cells_of_inputs
    (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)))
    {u : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ}
    (hu : ∀ (y y'' : strType q₀ [false, true]) (l'' : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L),
      ∑ l, u l * bundlePassB Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) [false, true] (y, l'') (l, y'') =
        if y = y'' then u l'' else 0)
    (hB : ∑ l, u l • chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc l = 1)
    (hP : ∀ u, InsertProductTarget Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (u := u)) (hEP : ArcProjPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O)
    {e : Fin k → ℂ} (K : CutSignedCoords (Kc))
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w)
    {TI : List (Cs.X pieceSort)}
    {arc : Matrix (Fin k × strType q₀ (doubledWord TI.length)) (Fin k × strType q₀ (doubledWord 0)) ℂ}
    (ha : ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc))
      (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc (frobRegAlg Rs) TI arc)
    (hΘ : pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs TI * arc = arc)
    {κ : ℂ} (hκ : κ ≠ 0) {et : Fin k → ℂ}
    (he : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e)
    (hea : leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg Rs)
        (frobRefPass Rs (bundleJointCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (Z₀))) e)
    (het : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et)
    (haa : arcᴴ * arc = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ
      (1 : Matrix (strType q₀ (doubledWord 0)) (strType q₀ (doubledWord 0)) ℂ)))
    {z : LL k (zw TI.length) → ℂ}
    (hz : pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et TI z = κ⁻¹ • (arc * arcᴴ))
    (T₁ T₂ : List (Cs.X pieceSort)) (x' : LL k (zw TI.length) → ℂ)
    (hrun : (leftMulR (frobRegAlg Rs) e ⊗ₖ
        (1 : Matrix (strType q₀ (doubledWord T₁.length)) (strType q₀ (doubledWord T₁.length)) ℂ)) *
        pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T₁ =
      pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T₁ *
        numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T₁.length et)
    (hT : pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (T₁ ++ (TI ++ T₂))
        (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T₁ TI T₂
          (chartPure (frobRegAlg Rs).unit (stringUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg Rs) e ⊗ₖ
          (1 : Matrix (strType q₀ (doubledWord (T₁ ++ (TI ++ T₂)).length))
            (strType q₀ (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (T₁ ++ (TI ++ T₂)) *
        placeBetween (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) T₁ TI TI T₂
          (pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et TI z))
    (hee : regAlgProd (frobRegAlg Rs) e e = e)
    (hact : ∀ U, wordRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs U e =
      wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs U e)
    (hprod : ∀ {X X' Y Y' : List (LiftObj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)}
      (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (Kc).maps X X' → g ∈ (Kc).maps Y Y' →
      liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs f g ∈ (Kc).maps (X ++ Y) (X' ++ Y'))
    (x : LL k (zw (T₁ ++ T₂).length) → ℂ) (φ : Matrix (K.S (zw TI.length)) (K.S []) ℂ)
    (hφ : CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K T₁ TI x' φ)
    (hx : vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x ∈ (Kc).maps [] (zw (T₁ ++ T₂).length))
    (hz' : IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
      (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x'))
    (hF : liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
        (wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (zw T₁.length) e)
        (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x') ∈
      (Kc).maps (zw T₁.length ++ []) (zw T₁.length ++ zw TI.length))
    (B₁ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K T₁.length)
    (BI : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K TI.length)
    (B₂ : ZeroWordReading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K T₂.length)
    (ψ : BI.W → ℂ)
    (hψ : ZeroWordReading.read Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper BI
        (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper φ) = Matrix.vecMulVec ψ (star ψ)) :
    insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) T₁ TI T₂ arc
        (pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (T₁ ++ T₂) x) =
      κ • pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (T₁ ++ (TI ++ T₂))
        (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T₁ TI T₂ x x') ∧
    readTriple Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper T₁ TI T₂ B₁ BI B₂
        (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
          (K.ω [] (zw (T₁ ++ (TI ++ T₂)).length)
            (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _
              (κ • insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T₁ TI T₂ x x')))) =
      κ • gapSigned BI.par B₂.par
        (readPair Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper T₁ T₂ B₁ B₂
          (unitColVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
            (K.ω [] (zw (T₁ ++ T₂).length) (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x))))
        (Matrix.vecMulVec ψ (star ψ))
:=
  lemma_15_76_iv_of_family Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper (R := Rs) (K := K) O
    (lemma_15_76_printedFamily_of_inputs Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL hu hB hP hEP)
    hSc ha hΘ hκ he hea het haa hz T₁ T₂ x' hrun hT hee hact hprod x φ hφ hx hz' hF B₁ BI B₂ ψ hψ

end SymPlGH.Paper.Section15Steps
