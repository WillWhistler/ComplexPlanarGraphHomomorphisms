module

public import SymPlGH.Paper.Section15Lemma1572PrintedAssembly
public import SymPlGH.Paper.Section15Lemma1571Printed
public import SymPlGH.Paper.Section15Lemma1575Assembly
public import SymPlGH.Paper.Section15Lemma1517Assembly

/-!
# Lemma 15.72 (Step 9: transport) in full, at the printed objects

At every cell of every support pair of a two-power cyclic presentation of period `2 ^ s`, `1 < s` (Parts C and D:
the period is at least four), of finite type with conjugation roots, at every place, at the family of Lemma 15.67(a)
with one numbering `𝒩` adjoined, over `ℂ`. A piece `Y` is the range of the projection `G = Θ_x` of a numbered label
of `J`, with the left end projection `sp′` and the right end projection `sp`.

* `CutPieceSignedReadingRank K x e i j r`: the algebra of the cut piece in the signed coordinates `K` at `e` is
  `End(ℂ^{p|q})`, `p + q = r`, with its products, unit and parity, the closure of an operator of the cut piece from
  the right read as the trace of its matrix, and the closure of a projection as its rank;
* `Clause1572ii`: **Lemma 15.72(ii)**: for `e` as in Lemma 15.71 below `sp′`, signed coordinates at `e` exist, and the
  chart `ch` is a unitary isomorphism of algebras, respecting adjoints, from `𝖠` onto the algebra of the cut piece,
  `ch^* ch = 1` for the inner product of `𝖠` in which its unit `u` has `u^* u = d e` and the inner product
  `tr(K^* K′)` of operators closed over the piece (`unitNormedInner`, `pieceOpInner`, Lemma 15.71); and the signed
  reading `CutPieceSignedReadingRank` at every signed coordinates at `e`, `d` the residual dimension;
* `Lemma1572Full`: the clauses (i) to (v) at a cell and a place;
* `lemma_15_72_printed_full`: **Lemma 15.72** at the printed objects.

Paper: Lemma 15.72; Lemma 15.71; Lemmas 15.74 and 15.75; Section 15, Parts C and D.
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
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The trace of a projection is its rank**: an idempotent matrix has the trace of its rank. -/
theorem trace_eq_rank_of_idem_pq {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (h : X * X = X) :
    X.trace = (X.rank : ℂ) := by
  have he : IsIdempotentElem X.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']

/-! ### The signed reading, with the closure of a projection -/

section Reading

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

/-- **Lemma 15.72(ii), the signed reading at `e`, with the closure of a projection**: the algebra of the cut piece
`eG` is `End(ℂ^{p|q})` with `p + q = r` in the signed coordinates `K` at `e`: an isometry `J` onto the range of the
reading of the projection of the domain `𝖠` (the signed image of `𝖠`), carrying the parity of `𝖠` to the parity
`Sg.γ` of an algebra `Sg` on the signed image, and a chart `Φ` of `Sg` as the matrices of `ℂ^{p|q}` respecting
products, adjoints, the unit and the parity, such that the product of `Sg` is, up to a nonzero factor, the reading
of the product of `𝖠₀` at `e`, and the unit of `Sg` is `c` times the reading `J^* ω(u)` of the unit of `𝖠₀`,
`c ≠ 0`; in this normalisation the closure from the right of the chart of a point (a map of the lifts from the unit),
when it is a multiple `c′ L_e`, has `c′ = c tr Φ⁻¹(σ a)`, `σ a = J^* ω(a)`, and when `Φ⁻¹(σ a)` is a projection,
`c′ = c rank Φ⁻¹(σ a)`; and the closure by the cups of the piece is a map `κ` of the lifts from `𝖠₀` to the unit whose
reading through `J` is `c` times the trace, an identity of linear forms on `End(ℂ^{p|q})`. -/
def CutPieceSignedReadingRank (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
    (i j : Cs.X centreSortJ) (r : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = r ∧ ∃ (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (K.S [Z₀]) (Fin Sg.N) ℂ),
    Jᴴ * J = 1 ∧
    J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ) ∧
    SymPlGH.Paper.Section15Steps.parityOpS (K.par [Z₀]) * J = J * Sg.γ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = c • (Jᴴ *ᵥ (K.ω [Z₀, Z₀] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
      fun s => (J *ᵥ y) (K.split [Z₀] [Z₀] s).1 * (J *ᵥ y') (K.split [Z₀] [Z₀] s).2))) ∧
    (∃ c : ℂ, c ≠ 0 ∧ Sg.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t) ∧
    (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace) ∧
    (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a) *
          Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a) =
        Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a) →
      c' = c * ((Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).rank : ℂ)) ∧
    (∃ κ : Matrix (liftL M xfer roots conj keep positive d hpc k []) (liftL M xfer roots conj keep positive d hpc k [Z₀]) ℂ,
      wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ ∈ (Kc).maps [Z₀] [] ∧
      (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
        IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
        ∀ (n n' : Fin k) (u u' : wordL M xfer roots conj keep positive d hpc []),
          (κ * chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a) (n, u) (n', u') =
            SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
              (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) n n') ∧
      ∀ y : Fin Sg.N → ℂ, ∑ t, ((K.ω [Z₀] [] (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e * κ) * J) *ᵥ y) t =
        c * (Φ.Φ.symm y).trace))

/-- The signed reading of the cut piece gives the reading with the closure of a projection: the closure of a
projection of `End(ℂ^{p|q})` is `c` times its trace, and the trace of a projection is its rank. -/
theorem cutPieceSignedReadingRank_of (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
    (i j : Cs.X centreSortJ) (r : ℕ)
    (h : CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r) :
    CutPieceSignedReadingRank M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  obtain ⟨p, q, hpq, Sg, Φ, J, h1, h2, h3, h4, c, hc0, h5, h6, h7⟩ := h
  refine ⟨p, q, hpq, Sg, Φ, J, h1, h2, h3, h4, c, hc0, h5, h6, fun a ha hpt c' hc' hid => ?_, h7⟩
  rw [h6 a ha hpt c' hc', trace_eq_rank_of_idem_pq hid]

end Reading

/-! ### Lemma 15.72 at a cell -/

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

section Cell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)
  {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
  {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "NCP" => IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "InC" => InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "CDS" => ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
  Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LCt" => leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPL" => leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPR" => rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChN" => pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPA" => cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
  (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
  Yc.d.conjMirror Yc.lxfer hpc hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CutU" => IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
  Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "Runs" => (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PStr" => pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "NRS" => numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

/-- **Lemma 15.72(ii)**, the algebra of a cut piece, as printed: for a piece `G = Θ_x` and a central projection `e`
as in Lemma 15.71 below `sp′` (`e ∈ 𝒞`, the closed diagrams of the lifts scalars on `e`, `eG ≠ 0`), signed
coordinates at `e` exist, and there are numbered summands `i`, `j` (the domain `𝖠` of the chart, the part of
`e (𝒩 ⊗ 𝖠₀^♮)` at the two summands between which the piece lies) such that the chart `ch` maps `𝖠` bijectively onto
the algebra of the cut piece, respecting products, adjoints and units; it is unitary, `ch^* ch = 1`: for the unit `u`
of `𝖠` (the element sent to the identity `eG` of the cut piece) and the inner product of `𝖠` in which `u^* u = d e`
(`unitNormedInner`, `⟨u, u⟩ = d tr L_e`), `tr(ch(a)^* ch(b))` closed over the piece (`pieceOpInner`) is `⟨a, b⟩`;
and in every signed coordinates at `e` the algebra of the cut piece is `End(ℂ^{p|q})`, `p + q = d`, the closure of
an operator of the cut piece from the right is read as the trace of its matrix and the closure of a projection as its
rank (`CutPieceSignedReadingRank`). Here `d` is the residual dimension. -/
def Clause1572ii (x : Cs.X pieceSort) (e : Fin k → ℂ) : Prop :=
  Nonempty (CutSignedCoords (Kc e)) ∧
  ∃ i j : Cs.X centreSortJ,
    (∀ a ∈ Dom e i j, ChN e (GG x) a ∈ CPA e (GG x)) ∧
    Set.InjOn (ChN e (GG x)) (Dom e i j) ∧
    (∀ T ∈ CPA e (GG x), ∃ a ∈ Dom e i j, ChN e (GG x) a = T) ∧
    (∃ (μ : Matrix (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L
        ((zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L ×
          (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L) ℂ)
      (S : Matrix (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L
        (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L ℂ)
      (u₀ : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ),
      (∀ a b, ChN e (GG x) a * ChN e (GG x) b =
        ChN e (GG x) (liftChartProduct (frobRegAlg Rs) (frobRefPass Rs (U₀)) μ a b)) ∧
      (∀ a, (ChN e (GG x) a)ᴴ = ChN e (GG x) (liftChartStar (frobRegAlg Rs) (frobRefPass Rs (U₀)) S a)) ∧
      ChN e (GG x) (chartPure (frobRegAlg Rs).unit u₀) = LCt e (GG x)) ∧
    (∃ u ∈ Dom e i j, ChN e (GG x) u = LCt e (GG x) ∧
      (∀ v ∈ Dom e i j, ChN e (GG x) v = LCt e (GG x) → v = u) ∧
      0 < (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) ∧
      unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u u u =
        (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) ∧
      ∀ a ∈ Dom e i j, ∀ b ∈ Dom e i j, pieceOpInner (ChN e (GG x) a) (ChN e (GG x) b) =
        unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u a b) ∧
    ∀ K : CutSignedCoords (Kc e),
      CutPieceSignedReadingRank Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
        Rs K x e i j Yc.hostDB

/-- **Lemma 15.72 at a cell and a place**, at the family of Lemma 15.67(a) with one numbering adjoined, as printed:
(i) for `e` as in Lemma 15.71 below `sp′` a central projection `ẽ ≤ sp` with `eG = Gẽ`, and the same from the right
end (`LeftRightAt`, `RightLeftAt`); (ii) `Clause1572ii`; (iii) the finite test for `𝒞`, `𝒞` a commutative algebra
closed under adjoints containing every realisable central projection and the closed diagrams of the lifts, the two
actions of its elements agreeing on `𝒩 ⊗ X`, and for a minimal realisable central projection `k` the cuts under `k`
finitely many orthogonal central projections with the sum `k`, every element of `𝒞` a scalar on each, each with the
two properties of Lemma 15.71 (in `𝒞`, the closed diagrams of the lifts scalars on it); (iv) the minimal projections
at the two ends of every piece and the classes they generate (`PiecesTransport`); (v) for every string `T₁` of pieces
running from a minimal realisable central projection `k₀`, (T1) of Lemma 15.74, (T2) of Lemma 15.75 for the cuts
of `𝒞`, and (T3) of Lemma 15.76 (`Lemma1576Printed`). -/
def Lemma1572Full : Prop :=
  (∀ x, LeftRightAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O x) ∧
  (∀ x, RightLeftAt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O x) ∧
  (∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), NCP e → InC e → CDS e → regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e →
    LCt e (GG x) ≠ 0 → Clause1572ii Yc hper hpc Rs x e) ∧
  (type_of% (lemma_15_72_iii_printedFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs O) ∧
    ∀ kk, MinR kk → ∀ e, CutU kk e → InC e ∧ CDS e) ∧
  PiecesTransport Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ∧
  ∀ (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) (k₀ : Fin k → ℂ), MinR k₀ →
    Runs k₀ (Lw.map fun p => (GG p.1, p.2)) →
    ((∀ e, CutU k₀ e →
      ∃! e', CutU (CutAlgebra.stringEnd k₀ (Lw.map fun p => (GG p.1, p.2))) e' ∧
        (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw.map Prod.fst).length))
            (strType q₀ (doubledWord (Lw.map Prod.fst).length)) ℂ)) * PStr (Lw.map Prod.fst) =
          PStr (Lw.map Prod.fst) * NRS (Lw.map Prod.fst).length e' ∧
        PStr (Lw.map Prod.fst) * NRS (Lw.map Prod.fst).length e' ≠ 0) ∧
      ∃ φ : {e // CutU k₀ e} ≃ {e' // CutU (CutAlgebra.stringEnd k₀ (Lw.map fun p => (GG p.1, p.2))) e'},
        ∀ e, (leftMulR (frobRegAlg Rs) e.1 ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw.map Prod.fst).length))
            (strType q₀ (doubledWord (Lw.map Prod.fst).length)) ℂ)) * PStr (Lw.map Prod.fst) =
          PStr (Lw.map Prod.fst) * NRS (Lw.map Prod.fst).length (φ e).1) ∧
    (∀ e f, CutU k₀ e → CutU (CutAlgebra.stringEnd k₀ (Lw.map fun p => (GG p.1, p.2))) f →
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw.map Prod.fst).length))
          (strType q₀ (doubledWord (Lw.map Prod.fst).length)) ℂ)) * PStr (Lw.map Prod.fst) =
        PStr (Lw.map Prod.fst) * NRS (Lw.map Prod.fst).length f →
      PStr (Lw.map Prod.fst) * NRS (Lw.map Prod.fst).length f ≠ 0 →
      T2Clauses Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
        (Lw.map Prod.fst) k₀ (CutAlgebra.stringEnd k₀ (Lw.map fun p => (GG p.1, p.2))) e f) ∧
    Lemma1576Printed Yc hper hpc Rs O Lw k₀

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))
  (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
  (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)

set_option maxHeartbeats 4000000 in
include Hg Hz comp kc Dd Lc a₀ in
/-- **Lemma 15.72(ii)** at a cell with the data of its codes (`Clause1572ii`). -/
theorem clause1572ii_atCell : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), NCP e → InC e → CDS e →
    regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e → LCt e (GG x) ≠ 0 → Clause1572ii Yc hper hpc Rs x e := by
  intro x e hc hC hdiag hle hne
  obtain ⟨i, j, h1, h2, h3, h4, h5, h6⟩ :=
    lemma_15_72_ii_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x e hc hC hdiag hle hne
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hne
    unfold leftCut numLeft
    rw [leftMulR_zero', Matrix.zero_kronecker, Matrix.zero_mul]
  let E : SignedCoordsAt.LiftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs :=
    ⟨e, hc, chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc Rs O hC⟩
  have hK : Nonempty (CutSignedCoords (Kc e)) :=
    ⟨SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
      Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag he0⟩
  -- the unit of `𝖠`: the element sent to the identity of the cut piece
  obtain ⟨u₀, -, hu₀⟩ := pieceChartN_unit_exists Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc Rs (leftCut_pieceProj_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc Rs hc x)
  have hLC : LCt e (GG x) ∈ CPA e (GG x) := by
    rw [← hu₀]
    exact pieceChartN_mem_cutPieceAlgebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      hpc Rs hc x (pieceProj_numRight_comm Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        hpc Rs x) _
  obtain ⟨u, hu, hchu⟩ := h3 _ hLC
  obtain ⟨c, hcpos, hgr⟩ := h4
  have hu0 : star u ⬝ᵥ u ≠ 0 := by
    intro h0
    have hz : u = 0 := dotProduct_star_self_eq_zero.mp h0
    apply hne
    rw [← hchu, hz, map_zero]
  have hR := SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  -- the closure of the identity of the cut piece is `d e`
  have htr : Matrix.trace ((LCt e (GG x))ᴴ * LCt e (GG x)) =
      (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) := by
    rw [leftCut_pieceProj_herm Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc x,
      leftCut_pieceProj_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc x,
      piece_trace_leftCut x hR e, ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hle]
  have hcu : c = (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) := by
    have h := hgr u hu u hu
    rw [hchu, htr] at h
    rw [h, mul_div_cancel_right₀ _ hu0]
  refine ⟨hK, i, j, h1, h2, h3, h5, ⟨u, hu, hchu, fun v hv hv' => h2 hv hu (hv'.trans hchu.symm), hcu ▸ hcpos,
    unitNormedInner_unit _ _ hu0, fun a ha' b hb => ?_⟩, fun K => cutPieceSignedReadingRank_of Yc.M Yc.xfer Yc.roots
      Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e i j Yc.hostDB (h6 K)⟩
  rw [pieceOpInner_eq_trace, hgr a ha' b hb, hcu]
  rfl

set_option maxHeartbeats 4000000 in
include Hg Hz comp kc Dd Lc a₀ in
/-- **Lemma 15.72 at a cell with the data of its codes** (`Lemma1572Full`). -/
theorem lemma_15_72_full_atCell : Lemma1572Full Yc hper hpc Rs O := by
  refine ⟨lemma_15_72_i_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O,
    lemma_15_72_i_mirror_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O,
    clause1572ii_atCell Yc hper hpc Rs O Hg Hz comp kc Dd Lc a₀,
    ⟨lemma_15_72_iii_printedFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs O, fun kk hk e he => ⟨he.1, ?_⟩⟩,
    piecesTransport_of_clauseFour Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
      Rs (lemma_15_72_iv_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O),
    fun Lw k₀ hk₀ hL => ⟨(lemma_15_72_v_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O Lw hk₀ hL).1,
      (lemma_15_72_v_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O Lw hk₀ hL).2.1,
      (lemma_15_72_v_printed Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O Lw hk₀ hL).2.2⟩⟩
  -- the closed diagrams of the lifts lie in `𝒞`, and every element of `𝒞` is a scalar on a cut
  intro T hl hr hp
  obtain ⟨Sx, hS, -, -, hsc⟩ := numbered_cuts_under_minimalRealisable Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
    Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O hk
  exact hsc e ((hS e).mpr he) _ (closedDiagram_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer _ Rs O T hl hr hp).2

end Cell

/-! ### Lemma 15.72 -/

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.72 (Step 9: transport)**: at every cell of every support pair of a two-power cyclic presentation of
period `2 ^ s`, `1 < s` (the period at least four), of finite type with conjugation roots, at every place, at the
family of Lemma 15.67(a) with every numbering adjoined, the clauses (i) to (v) (`Lemma1572Full`). -/
theorem lemma_15_72_printed_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1572Full cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_72_full_atCell cell (two_lt_two_pow hs) hpc Rs O cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀

end SymPlGH.Paper.Section15Steps
