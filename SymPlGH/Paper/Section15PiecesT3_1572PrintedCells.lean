module

public import SymPlGH.Paper.Section15PiecesT3_1572AtCellsMatrix
public import SymPlGH.Paper.Section15PiecesT3_1572CellHT
public import SymPlGH.Paper.Section15PiecesT3_1572GapHarcAdj
public import SymPlGH.Paper.Section15Lemma1575ReadingOne
public import SymPlGH.Paper.Section15PiecesT3_1572CommReading
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut
public import SymPlGH.Paper.Section15PiecesT3_1572UnitLift
public import SymPlGH.Paper.Section15PiecesT3_1572Closed
public import SymPlGH.Paper.Section15PiecesT3_1572InsertProduct
public import SymPlGH.Paper.Section15PiecesT3_1572ArcProduct
public import SymPlGH.Paper.Section15Lemma1575ReadingChain
public import SymPlGH.Paper.Section15PiecesT2_1572OnePieceOnto

/-!
# Lemma 15.76 ((T3) insertion) at the cells, as printed

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`.

* `T3DisplayInputs`: a reading `τ` of the calculus at `ẽ` in that at `e` along `T₁` and the unit `one₁` of the algebra
  of `T₁`, with the display of (T2e) for `T₁` followed by `T_I T₂`;
* `lemma_15_76_printed_cells_full`: **Lemma 15.76** as printed: (i) the lift of every object of grade zero passes `arc`
  unchanged, and there is a vector `x′` of `T_I` at `e` such that for every realisable projection `X` on `T₁ T₂` commuting
  with the two actions (ii) `ins(X) = ϰ ch(x ⊔ x′)`, (iii) the column of `x ⊔ x′` in signed coordinates `ω_e` is
  `1 ⊗ φ ⊗ 1` applied to `ω_e(X)`, and (iv) the matrix at `e` of `ins(X)` is `ϰ (φφ^* ⊗ ω_e(X))`, carried to the order
  of the points by the signed exchanges;
* `StringRealisableOp`: a realisable operator on a string of pieces;
* `CutAlgebra.stringRuns_append_split`, `CutAlgebra.stringRuns_append`: strings running one after the other.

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

namespace CutAlgebra

variable {Z O : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup O]

/-- **A string running from `k₀` splits**: for `A B`, `A` runs from `k₀` and `B` from the projection reached after
`A`. -/
theorem stringRuns_append_split (S : CutAlgebra Z O) (MinR : Z → Prop) :
    ∀ (k₀ : Z) (A B : List (O × Z)), S.StringRuns MinR k₀ (A ++ B) →
      S.StringRuns MinR k₀ A ∧ S.StringRuns MinR (stringEnd k₀ A) B
  | _, [], _, h => ⟨trivial, h⟩
  | _, (_, k₁) :: A, B, ⟨h1, h2, h3, h4⟩ =>
    ⟨⟨h1, h2, h3, (stringRuns_append_split S MinR k₁ A B h4).1⟩, (stringRuns_append_split S MinR k₁ A B h4).2⟩

/-- **Strings running one after the other run together**: if `A` runs from `k₀` and `B` from the projection reached
after `A`, then `A B` runs from `k₀`. -/
theorem stringRuns_append (S : CutAlgebra Z O) (MinR : Z → Prop) :
    ∀ (k₀ : Z) (A B : List (O × Z)), S.StringRuns MinR k₀ A → S.StringRuns MinR (stringEnd k₀ A) B →
      S.StringRuns MinR k₀ (A ++ B)
  | _, [], _, _, hB => hB
  | _, (_, k₁) :: A, B, ⟨h1, h2, h3, h4⟩, hB => ⟨h1, h2, h3, stringRuns_append S MinR k₁ A B h4 hB⟩

end CutAlgebra

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)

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

/-- **The display of (T2e) for `T₁` followed by `T_I T₂`** (Lemma 15.75 (T2e), read for Lemma 15.76): a reading `τ` of
the calculus at `ẽ` in that at `e`, respecting products over `𝒩` and carrying the cut by `ẽ` of every lifted map
passed by the pieces to its cut by `e`, and the unit `one₁` of the algebra of `T₁`, whose chart on `one₁ ⊗_𝒩 X` is
that on `u₁ ⊗_𝒩 X`, with the display `ch_T(one₁ ⊗_𝒩 τ(b)) = (L_e ⊗ 1) T (1_{T₁} ⊗ ch_ẽ(b)) T`. -/
def T3DisplayInputs {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (u : (Z₀).L → ℂ) (T₁ TI T₂ : List (Cs.X pieceSort)) (e et : Fin k → ℂ) : Prop :=
  ∃ (τ : ∀ U U' : List LO, Matrix (LL k U') (LL k U) ℂ →ₗ[ℂ] Matrix (LL k U') (LL k U) ℂ)
    (one₁ : LL k (zw T₁.length) → ℂ),
    (∀ (U U' : List LO) (h : Matrix (LL k U') (LL k U) ℂ), h ∈ (CL et).maps U U' → τ U U' h ∈ (CL e).maps U U') ∧
    (∀ (U U' V V' : List LO) (f₁ : Matrix (LL k U') (LL k U) ℂ) (f₂ : Matrix (LL k V') (LL k V) ℂ),
      f₁ ∈ (CL et).maps U U' → f₂ ∈ (CL et).maps V V' →
      τ (U ++ V) (U' ++ V') (LWP f₁ f₂) = LWP (τ U U' f₁) (τ V V' f₂)) ∧
    (∀ (U U' : List LO) (g : Matrix (LL k U') (LL k U) ℂ),
      IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs g → PassesPieces Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs g →
      τ U U' (Lf U' et * g) = Lf U' e * g) ∧
    (∀ X : Matrix (LL k (zw (TI ++ T₂).length)) (LL k []) ℂ,
      Ch e (T₁ ++ (TI ++ T₂)) (MU ((LWP (vc (zw T₁.length) one₁) X).submatrix
          (Equiv.cast (congrArg (fun U => LL k U) (zw_append Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc T₁ (TI ++ T₂)))) id)) =
        Ch e (T₁ ++ (TI ++ T₂)) (MU ((LWP (vc (zw T₁.length) (UN u T₁.length)) X).submatrix
          (Equiv.cast (congrArg (fun U => LL k U) (zw_append Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc T₁ (TI ++ T₂)))) id))) ∧
    ∀ X ∈ (CL e).maps [] (zw (TI ++ T₂).length), ∀ b ∈ (CL et).maps [] (zw (TI ++ T₂).length),
      τ [] (zw (TI ++ T₂).length) b = X →
        Ch e (T₁ ++ (TI ++ T₂)) (MU ((LWP (vc (zw T₁.length) one₁) X).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc T₁ (TI ++ T₂)))) id)) =
          (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) (T₁ ++ (TI ++ T₂)).length) ((DWn) (T₁ ++ (TI ++ T₂)).length) ℂ)) *
            Ps (T₁ ++ (TI ++ T₂)) *
            oneTensorStr Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (TI ++ T₂) T₁ (Ch et (TI ++ T₂) (MU b)) * Ps (T₁ ++ (TI ++ T₂))

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **A realisable operator on a string of pieces** (Lemma 13.28; Section 15, the head of Part D): a realisable map of
the lifts `𝒩 ⊗ (Vᵛ V)^n → 𝒩 ⊗ (Vᵛ V)^n`, beside the doubled wires as carriers of the family. -/
def StringRealisableOp {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (n : ℕ)
    (X : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) : Prop :=
  LiftNumberingRealisable Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
    (jointLegCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (doubledWord n))
    (jointLegCarrier Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (doubledWord n))
    (KindCharts.legString (shoreKindCharts Yc.M) (doubledWord n))
    (KindCharts.legString (shoreKindCharts Yc.M) (doubledWord n)) X

set_option maxHeartbeats 1000000 in
/-- **Lemma 15.76 ((T3) insertion)** at a cell, as printed, the lifts taken at all places. Let `T = T₁ T_I T₂` be the
string of the pieces of a string `Lw = Lw₁ Lw_I Lw₂` running from a minimal realisable central projection `k₀`, `e` a
cut under `k₀`, and `arc` a nonzero product of labelled arcs with their ends at the points of `T_I`
(`T_I arc = arc`), cut by elements of `𝒞`, with `arc^* arc = ϰ` times a cut `ẽ` under the projection reached after
`T₁` (`(L_e ⊗ 1) T₁ = T₁ (right action of ẽ) ≠ 0`). Then (i) the lift of every object of grade zero passes `arc`
unchanged, `R_{Z,T_I}(1 ⊗ arc) = arc ⊗ 1`; and there is a vector `x′` of `T_I` at `e`, a map of the calculus, such
that for every realisable projection `X` on `T₁ T₂` (`X X = X`) commuting with the two actions, its cut `X_e = (L_e ⊗ 1) T X T` is
the chart of a map `h` of the calculus at `e` from the unit, and for every such `h`: (ii)
`(1 ⊗ arc ⊗ 1) X_e (1 ⊗ arc^* ⊗ 1) = ϰ ch(h ⊔ x′)`, `h ⊔ x′` the vector of `h` with `x′` inserted in the gap; (iii)
for signed coordinates `ω_e` at `e` and the column `φ` of `x′` in the coordinates carried along `T₁`, the column of
`h ⊔ x′` is `1 ⊗ φ ⊗ 1` applied to `ω_e(X) = ω_e(h)`; and (iv) in readings of the words of `T₁`, `T_I`, `T₂` as
matrices in which the vector of `ϰ⁻¹ arc arc^*` has the matrix `φφ^* = ψψ^*`, the matrix at `e` of
`(1 ⊗ arc ⊗ 1) X (1 ⊗ arc^* ⊗ 1)` is `ϰ (φφ^* ⊗ ω_e(X))`, carried to the order of the points by the signed exchanges.
The maps `hRealise`, `hDisp` and `hConv` are the lift realisation of the arcs, the display
of (T2e), and the maps from the unit of the operators
passed by the lifts (the projection rule). -/
theorem lemma_15_76_printed_cells_full (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)))
    (hRealise : ∀ {Sc : (Fin k → ℂ) → Prop} {TI : List (Cs.X pieceSort)}
      {arc : Matrix (Fin k × strType q₀ (doubledWord TI.length)) (Fin k × strType q₀ (doubledWord 0)) ℂ} {κ : ℂ}
      {et : Fin k → ℂ},
      (∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w) →
      ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc
        (frobRegAlg Rs) TI arc →
      Ps TI * arc = arc → κ ≠ 0 → ∀ {kk : Fin k → ℂ},
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O kk et →
      arcᴴ * arc = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) →
      ∀ {et' : Fin k → ℂ}, WordChain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O TI et et' →
      OnePieceOnto Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O →
      ∃ bz ∈ (CL et).maps [] (zw TI.length), Ch et TI (MU bz) = κ⁻¹ • (arc * arcᴴ))
    (hDisp : ∀ u : (Z₀).L → ℂ,
      (∀ (y y'' : strType q₀ [false, true]) (l'' : (Z₀).L),
        ∑ l, u l * bundlePassB Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror (Z₀) [false, true] (y, l'') (l, y'') = if y = y'' then u l'' else 0) →
      ∑ l, u l • chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc l = 1 →
      (∀ n : ℕ, IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (zw n) (UN u n))) →
      ∀ (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))) (e et : Fin k → ℂ), Lw = Lw₁ ++ (LwI ++ Lw₂) →
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
        (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) et →
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) (Lw₁.map Prod.fst).length) ((DWn) (Lw₁.map Prod.fst).length) ℂ)) *
          Ps (Lw₁.map Prod.fst) =
        Ps (Lw₁.map Prod.fst) * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst).length et →
      Ps (Lw₁.map Prod.fst) * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst).length et ≠ 0 →
      T3DisplayInputs Yc hper hpc Rs u (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) e et)
    (hConv : ∀ {e : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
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
          Ps (L'.map Prod.fst) * X * Ps (L'.map Prod.fst)) :
    ∀ (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))), Lw = Lw₁ ++ (LwI ++ Lw₂) →
    ∀ {e : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
    ∀ {et : Fin k → ℂ}, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
        (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) et →
    (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) (Lw₁.map Prod.fst).length) ((DWn) (Lw₁.map Prod.fst).length) ℂ)) *
        Ps (Lw₁.map Prod.fst) =
      Ps (Lw₁.map Prod.fst) * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst).length et →
    Ps (Lw₁.map Prod.fst) * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst).length et ≠ 0 →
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
  intro Lw₁ LwI Lw₂ hsplit e he et het hrun hne Sc hSc arc ha hΘ harc0 κ haa
  obtain ⟨u, hu, hB, hUL⟩ := t3UnitLift_exists Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper
  have hκ : κ ≠ 0 := by
    intro h0
    apply harc0
    rw [h0, zero_smul] at haa
    exact Matrix.conjTranspose_mul_self_eq_zero.mp haa
  have hec : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hetc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et := ⟨het.1.1, het.2.2.1, het.2.1⟩
  have hea := ((inNumberedC_algebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O).2.2.2.2.2.2.2 e he.1 (Z₀)).symm
  have hCe : ∀ W : List LO, wordRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs W e = Lf W e := fun W =>
    wordRight_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs he.1 W
  have hCet : ∀ W : List LO, wordRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs W et = Lf W et := fun W =>
    wordRight_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs het.1 W
  have hchI : ∃ e'' : Fin k → ℂ, WordChain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O (LwI.map Prod.fst) et e'' ∧
      OnePieceOnto Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O := by
    have hr := hL
    rw [hsplit, List.map_append] at hr
    obtain ⟨h1, h2⟩ := CutAlgebra.stringRuns_append_split _ _ k₀ _ _ hr
    rw [List.map_append] at h2
    have hk₁ := stringRuns_end_minimal _ _ k₀ _ hk₀ h1
    have hI := (CutAlgebra.stringRuns_append_split _ _ _ _ _ h2).1
    obtain ⟨e', ⟨hcut', hrun', hne'⟩, -⟩ := (lemma_15_74_printed_of_leftright Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
      (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
      (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) LwI hk₁ hI).1 et het
    have hsetI : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O LwI _ et e' :=
      ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O,
        ⟨_, hostDB_ne_zero_cell Yc, fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x,
          ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x⟩⟩,
        pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O, hk₁, hI, het, hcut', hrun', hne'⟩
    exact ⟨e', wordChain_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O LwI hsetI, onePieceOnto_of_setting hsetI⟩
  obtain ⟨e'', hchI', hsurj⟩ := hchI
  obtain ⟨bz, hbz, hbzch⟩ := hRealise hSc ha hΘ hκ het haa hchI' hsurj
  obtain ⟨τ, one₁, hτmem, hτprod, hτlift, hone, hc⟩ := hDisp u hu hB (fun n => (hUL n).1) Lw₁ LwI Lw₂ e et hsplit he het hrun hne
  have hbim := arcSystemM_printed_bimodule Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (fun w hw => (hSc w hw).1) ha
  have hEL : LeftLinStr (frobRegAlg Rs) (A := LwI.map Prod.fst) (B := LwI.map Prod.fst) (Ch et (LwI.map Prod.fst) (MU bz)) := by
    rw [hbzch]
    intro w
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hbim.2 w, Matrix.mul_assoc,
      leftLinStr_conjTranspose Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hbim.2 w, Matrix.mul_assoc]
  have htail := tailColumn_htail Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hu hB e et hetc (Lw₁.map Prod.fst) (LwI.map Prod.fst)
    (Lw₂.map Prod.fst) bz (cutLiftCalc_comm_wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hetc.1 hbz) _ rfl hEL
  have hU₂ := hUL (Lw₂.map Prod.fst).length
  have hbu : Lf (zw (Lw₂.map Prod.fst).length) et * vc (zw (Lw₂.map Prod.fst).length) (UN u (Lw₂.map Prod.fst).length) ∈
      (CL et).maps [] (zw (Lw₂.map Prod.fst).length) := Submodule.subset_span ⟨_, hU₂.1, rfl⟩
  have hue : Lf (zw (Lw₂.map Prod.fst).length) e * vc (zw (Lw₂.map Prod.fst).length) (UN u (Lw₂.map Prod.fst).length) ∈
      (CL e).maps [] (zw (Lw₂.map Prod.fst).length) := Submodule.subset_span ⟨_, hU₂.1, rfl⟩
  have hT := insVec_unit_chart_of_transport Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hper u (Lw₁.map Prod.fst) (LwI.map Prod.fst)
    (Lw₂.map Prod.fst) e et (MU bz) he.2.2.1 hec.1 hCe het.2.2.1 hetc.1 hCet τ hτmem hτprod bz hbz hbu hue
    (hτlift [] _ _ hU₂.1 hU₂.2) (hUL (Lw₁.map Prod.fst).length).1.2.2.1 one₁ hone hc
    htail
  have hEP : ArcProjPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O := arcProjPass_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O
  have hfam : Lemma1576Family Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (u := u) O := lemma_15_76_printedFamily_of_inputs Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL hu hB (fun u => insertProduct_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (u := u)) hEP
  have hτbz := hτmem _ _ bz hbz
  have hvx := vecCol_mapUnitVec_of_mem_cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hec.1 hτbz
  have hx'mem : vc _ (MU (τ [] _ bz)) ∈ (CL e).maps [] (zw (LwI.map Prod.fst).length) := by
    rw [hvx]
    exact hτbz
  have hprod : ∀ {X X' Y Y' : List LO} (f : Matrix (LL k X') (LL k X) ℂ) (g : Matrix (LL k Y') (LL k Y) ℂ),
      f ∈ (CL e).maps X X' → g ∈ (CL e).maps Y Y' → LWP f g ∈ (CL e).maps (X ++ Y) (X' ++ Y') :=
    fun f g hf hg => cutLiftCalc_prod_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs he.2.2.1 hec.1 hCe hf hg
  have hF := hprod _ _ (cutLiftCalc_idm_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e (zw (Lw₁.map Prod.fst).length)) hx'mem
  obtain ⟨hi, hii, hiii⟩ := hfam hSc ha hΘ hκ hec hea hetc haa hbzch (Lw₁.map Prod.fst) (Lw₂.map Prod.fst)
    (MU (τ [] _ bz)) hrun hT
  have hrun12 : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      ((Lw₁ ++ Lw₂).map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)) := by
    have hr := hL
    rw [hsplit, List.map_append] at hr
    obtain ⟨h1, h2⟩ := CutAlgebra.stringRuns_append_split _ _ k₀ _ _ hr
    rw [List.map_append] at h2
    obtain ⟨-, h3⟩ := CutAlgebra.stringRuns_append_split _ _ _ _ _ h2
    have hk₁ := stringRuns_end_minimal _ _ k₀ _ hk₀ h1
    have hk₂ := stringRuns_end_minimal _ _ _ _ hk₁ (CutAlgebra.stringRuns_append_split _ _ _ _ _ h2).1
    have hI := (CutAlgebra.stringRuns_append_split _ _ _ _ _ h2).1
    obtain ⟨e', ⟨hcut', hrun', hne'⟩, -⟩ := (lemma_15_74_printed_of_leftright Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
      (leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O)
      (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) LwI hk₁ hI).1 et het
    have hsetI : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O LwI _ et e' :=
      ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O,
        ⟨_, hostDB_ne_zero_cell Yc, fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x,
          ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x⟩⟩,
        pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O, hk₁, hI, het, hcut', hrun', hne'⟩
    have hch := wordChain_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O LwI hsetI
    have hbim' := arcSystemM_printed_bimodule Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (fun w hw => (hSc w hw).1) ha
    have hLh : (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ))ᴴ =
        leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, het.2.1]
    have hLi : (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) *
        (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) =
        leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), het.2.2.1]
    have hfix := mul_proj_eq_of_gram arc _ hLh hLi κ haa
    have hneA : Ps (LwI.map Prod.fst) * arc * (leftMulR (frobRegAlg Rs) et ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) ≠ 0 := by
      rw [Matrix.mul_assoc, hfix, hΘ]
      exact harc0
    have heq := wordChain_closed_of_arc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O het hch arc hbim'.1 hbim'.2 hneA
    subst heq
    have hcl := minimalRealisable_eq_of_cut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hk₂ hk₁ hcut'.2.2.2.1 het.2.2.2.1 het.2.2.2.2.1
    rw [hcl] at h3
    rw [List.map_append]
    exact CutAlgebra.stringRuns_append _ _ k₀ _ _ h1 h3
  let PC : List (Cs.X pieceSort) → Prop := fun T =>
    ∀ X : Matrix (Fin k × (DWn) T.length) (Fin k × (DWn) T.length) ℂ,
      StringRealisableOp Yc hper hpc Rs T.length X → X * X = X →
      (∀ z, (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) T.length) ((DWn) T.length) ℂ)) * X =
        X * (leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix ((DWn) T.length) ((DWn) T.length) ℂ))) →
      (∀ z, X * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T.length z = numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs T.length z * X) →
      ∃ h ∈ (CL e).maps [] (zw T.length),
        Ch e T (MU h) = (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix ((DWn) T.length) ((DWn) T.length) ℂ)) * Ps T * X * Ps T
  have hConvT : PC ((Lw₁ ++ Lw₂).map Prod.fst) := hConv he (Lw₁ ++ Lw₂) hrun12
  rw [List.map_append] at hConvT
  refine ⟨hi, MU (τ [] _ bz), hx'mem, fun X hXr hXi hXl hXrt => ⟨hConvT X hXr hXi hXl hXrt, fun h hh hX => ?_⟩⟩
  have hvh := vecCol_mapUnitVec_of_mem_cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hec.1 hh
  refine ⟨?_, fun K φ hφ => ?_, fun K φ hφ B₁ BI B₂ ψ hψ => ?_⟩
  · rw [← hX]
    exact hii (MU h)
  · have h3 := insVec_reading_of_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs he.2.2.1 hec.1 hCe K hprod (MU h)
      (MU (τ [] _ bz)) φ hφ (by rw [hvh]; exact hh) hx'mem hF
    rwa [hvh] at h3
  · have h4 := (lemma_15_76_iv_of_family_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (K := K) O hfam hSc ha hΘ hκ hec hea hetc
      haa hbzch (Lw₁.map Prod.fst) (Lw₂.map Prod.fst) (MU (τ [] _ bz)) hrun hT he.2.2.1 hCe hprod (MU h) φ hφ
      (by rw [hvh]; exact hh) hx'mem hF B₁ BI B₂ ψ hψ).2
    rwa [hvh] at h4

end SymPlGH.Paper.Section15Steps
