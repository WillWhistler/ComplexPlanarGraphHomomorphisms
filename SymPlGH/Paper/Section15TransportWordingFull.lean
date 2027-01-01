module

public import SymPlGH.Paper.Section15Lemma1572BothFull
public import SymPlGH.Paper.Section15Lemma1574Full
public import SymPlGH.Paper.Section15CutsPieceBijection
public import SymPlGH.Paper.Section15ChartIdempotentMatrix
public import SymPlGH.Paper.Section15Lemma1571ClosedFull

/-!
# Lemmas 15.72 and 15.74 in the printed wording of the closure of `ch(a)` and of the cuts carried by a piece

At every cell of every support pair of a two-power cyclic presentation of finite type with conjugation roots, at the
family of Lemma 15.67(a) with one numbering `𝒩` adjoined, at every place. A piece `Y` is the range of the projection
`G` of a numbered label `x` of `J`, with the left end projection `sp′` and the right end projection `sp`; `ch` is the
chart of Lemma 15.71 on the domain `𝖠` (the product of the two summands, cut by `e`); a map `a` of the lifts from the
unit into `𝖠` is a point of the calculus of the lifts at `e` (`IsCalcPoint`); its matrix in the signed coordinates `K`
at `e` is `c Φ⁻¹(J^* ω(a))`, `c` the constant of the unit (so that the unit has the identity matrix).

* `CutPieceClosureTrace K x e i j r`: in the signed coordinates `K` at `e` the algebra of the cut piece is
  `End(ℂ^{p|q})`, `p + q = r`, and for every map `a` of the lifts from the unit into `𝖠` the closure of `ch(a)` by the
  cups of the piece from the right is the trace of the matrix of `a` times `L_e`, and the rank of that matrix times
  `L_e` when `ch(a)` is a projection; `CutPieceClosureTraceMatrix`, the same with the matrix of `a` a projection;
* `Clause1572iiClosure`: **Lemma 15.72(ii)**, the closure: for every `e` as in Lemma 15.71 below `sp′` and the pair of
  summands between which the cut piece lies, `CutPieceClosureTrace` in every signed coordinates at `e`;
* `Clause1572iiiCuts`: **Lemma 15.72(iii)**, the last assertion (`PiecesCarryCuts`);
* `Lemma1572Printed`: `Lemma1572BothFull` with `Clause1572iiClosure` and `Clause1572iiiCuts`;
  `lemma_15_72_printed_full_wording`, `lemma_15_72_printed_all_presentations`: **Lemma 15.72**;
* `Clause1574Piece`: **Lemma 15.74**, the last assertion: for one piece and a cut `e` below its left end projection a
  cut `ẽ` with `eY = Yẽ`, and for every map `a` of the lifts from the unit into `𝖠` the closure of `ch(a)` from the left
  is, on `ẽ`, the number that its closure from the right is on `e`, the trace of the matrix of `a`;
  `lemma_15_74_printed_wording`: **Lemma 15.74**.

Paper: Lemmas 15.71, 15.72 and 15.74.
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

/-! ### The closure of `ch(a)` as the trace of the matrix of `a` -/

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

/-- **Lemma 15.72(ii), the closure of `ch(a)`**: in the signed coordinates `K` at `e` the algebra of the cut piece is
`End(ℂ^{p|q})`, `p + q = r` (an isometry `J` onto the signed image of `𝖠`, carrying its parity to the parity of an
algebra `Sg`, a chart `Φ` of `Sg` as the matrices of `ℂ^{p|q}`, the product of `Sg` a nonzero multiple of the reading
of the product of `𝖠₀`), the unit of `Sg` is `c` times the reading of the unit of `𝖠₀`, `c ≠ 0`, and for every map `a`
of the lifts from the unit into `𝖠` (a point of the calculus at `e` in the domain) with its matrix
`m(a) = c Φ⁻¹(J^* ω(a))`, the closure of `ch(a)` by the cups of the piece from the right is `tr m(a) · L_e`, a scalar
on `e`, and when `ch(a)` is a projection it is `rank m(a) · L_e`. -/
def CutPieceClosureTrace (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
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
    ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = (c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace • leftMulR (frobRegAlg R) e ∧
      (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a * pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a = pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a →
        SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = (((c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).rank : ℕ) : ℂ) • leftMulR (frobRegAlg R) e))

set_option maxHeartbeats 1600000 in
/-- **The closure of `ch(a)` as the trace and, for a projection `ch(a)`, the rank of the matrix of `a`**, from the
signed reading, once the closure of every `ch(a)` is a multiple of `L_e`, at `e` in `𝒞` with `(i, j)` the only pair of
numbered summands acting on the cut piece (the chart injective on `𝖠`, the domain projection idempotent, the projected
unit carried to the identity of the cut piece). -/
theorem cutPieceClosureTrace_of (O : OuterOpening (shoreFamily M))
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) (r : ℕ)
    (huniq : ∀ i' j' : Cs.X centreSortJ, (∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i' j',
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a ≠ 0) →
      i' = i ∧ j' = j)
    (hinj : Set.InjOn (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) (chartDomain M xfer roots conj keep positive d lxfer hpc R e i j))
    (hPid : chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j =
      chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j)
    (hunit : pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
      (chartClosePoint M xfer roots conj keep positive d lxfer hpc R e i j) =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
    (h : CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r)
    (hsc : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
      ∃ c' : ℂ, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e) :
    CutPieceClosureTrace M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  obtain ⟨p, q, hpq, Sg, Φ, J, h1, h2, h3, h4, c, hc0, h5, h6, -⟩ := h
  refine ⟨p, q, hpq, Sg, Φ, J, h1, h2, h3, h4, c, hc0, h5, fun a ha hpt => ?_⟩
  obtain ⟨c', hc'⟩ := hsc a ha hpt
  have ht := h6 a ha hpt c' hc'
  refine ⟨by rw [hc', ht, Matrix.trace_smul, smul_eq_mul], fun hid => ?_⟩
  have hm := signed_matrix_idem_of_chart_idem M xfer roots conj keep positive d lxfer hpc hper R O hc hC x i j K
    huniq hinj hPid hunit Sg Φ J h1 h2 h4 hc0 h5 ha hpt hid
  rw [hc', ← trace_eq_rank_of_idem_pq hm, Matrix.trace_smul, smul_eq_mul, ht]

/-- **Lemma 15.72(ii), the closure of `ch(a)`, with the matrix of `a` a projection**: in the signed coordinates `K` at `e` the algebra of the cut piece is
`End(ℂ^{p|q})`, `p + q = r` (an isometry `J` onto the signed image of `𝖠`, carrying its parity to the parity of an
algebra `Sg`, a chart `Φ` of `Sg` as the matrices of `ℂ^{p|q}`, the product of `Sg` a nonzero multiple of the reading
of the product of `𝖠₀`), the unit of `Sg` is `c` times the reading of the unit of `𝖠₀`, `c ≠ 0`, and for every map `a`
of the lifts from the unit into `𝖠` (a point of the calculus at `e` in the domain) with its matrix
`m(a) = c Φ⁻¹(J^* ω(a))`, the closure of `ch(a)` by the cups of the piece from the right is `tr m(a) · L_e`, a scalar
on `e`, and when the matrix `m(a)` is a projection it is `rank m(a) · L_e`. -/
def CutPieceClosureTraceMatrix (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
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
    ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = (c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace • leftMulR (frobRegAlg R) e ∧
      ((c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)) * (c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)) = c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a) →
        SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = (((c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).rank : ℕ) : ℂ) • leftMulR (frobRegAlg R) e))

/-- The closure of `ch(a)` from the reading with the closure of a projection, once the closure of every `ch(a)` is a
multiple of `L_e`. -/
theorem cutPieceClosureTraceMatrix_of (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e : Fin k → ℂ)
    (i j : Cs.X centreSortJ) (r : ℕ)
    (h : CutPieceSignedReadingRank M xfer roots conj keep positive d lxfer hpc hper R K x e i j r)
    (hsc : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
      ∃ c' : ℂ, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e) :
    CutPieceClosureTraceMatrix M xfer roots conj keep positive d lxfer hpc hper R K x e i j r := by
  obtain ⟨p, q, hpq, Sg, Φ, J, h1, h2, h3, h4, c, hc0, h5, h6, -, -⟩ := h
  refine ⟨p, q, hpq, Sg, Φ, J, h1, h2, h3, h4, c, hc0, h5, fun a ha hpt => ?_⟩
  obtain ⟨c', hc'⟩ := hsc a ha hpt
  have ht := h6 a ha hpt c' hc'
  refine ⟨by rw [hc', ht, Matrix.trace_smul, smul_eq_mul], fun hid => ?_⟩
  rw [hc', ← trace_eq_rank_of_idem_pq hid, Matrix.trace_smul, smul_eq_mul, ht]

end Reading

/-! ### At a cell -/

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Assembly.OuterJoin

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
local notation "CLS" => ClosedLiftDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs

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


local notation "SPRR" => rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "RCt" => rightCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs

/-- **Lemma 15.72(ii), the closure**: for every central projection `e ≤ sp′` as in Lemma 15.71 (in `𝒞`, the closed
diagrams of the lifts scalars on it, `eG ≠ 0`) and every pair of summands with an operator of the cut piece in the range
of the chart (the pair between which the cut piece lies), in every signed coordinates `K` at `e` the closure of
`ch(a)` from the right is the trace of the matrix of `a`, for every map `a` of the lifts from the unit into `𝖠`. -/
def Clause1572iiClosure : Prop :=
  ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ), NCP e → InC e → CLS e →
    regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e → LCt e (GG x) ≠ 0 →
    ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
      ∀ K : CutSignedCoords (Kc e),
        CutPieceClosureTrace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
          K x e i j Yc.hostDB

/-- **Lemma 15.72(iii), the last assertion**, at every piece: `PiecesCarryCuts`. -/
def Clause1572iiiCuts : Prop :=
  ∀ x : Cs.X pieceSort,
    PiecesCarryCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O x

/-- **Lemma 15.74, the last assertion**: for one piece `Y` (the label `x`) and a cut `e` of `𝒞` below its left end
projection, a cut `ẽ` with `eY = Yẽ` (`WordChain [x] e ẽ`); a pair of summands between which the cut piece lies; and for
every such pair and every signed coordinates `K` at `e`, for every map `a` of the lifts from the unit into `𝖠` the
closure of `ch(a)` by the cups of the piece from the left is, on `ẽ`, the number that its closure from the right is on
`e`: the trace of the matrix of `a` (`CutPieceTraceBoth`). -/
def Clause1574Piece : Prop :=
  ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ}, CutU (frobRegAlg Rs).unit e →
    regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e →
    ∃ f, WordChain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O [x] e f ∧
      (∃ i j : Cs.X centreSortJ, ∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) ∧
      ∀ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) →
        ∀ K : CutSignedCoords (Kc e), CutPieceTraceBoth Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
          Yc.d.conjMirror Yc.lxfer hpc hper Rs K x e f i j Yc.hostDB

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))
  (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
  (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)

set_option maxHeartbeats 4000000 in
include Hg Hz comp kc Dd Lc a₀ in
theorem clause1572iiClosure_cell : Clause1572iiClosure Yc hper hpc Rs O := by
  intro x e hc hC hdiag hle hne i j ha K
  have hΘ := zeroAlgTheta_isLiftMap_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc hper Rs O
  have hR := ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  have hL := ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  have hrd := chart_dual_local_reading Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
    hper Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc) hΘ x hc hC i j ha K hle hR hL
  have hA := chart_dual_local_facts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
    Rs O (hostDB_pos Yc) Yc.jFineCut (hostDB_eq_jFineCut_vacuum Yc) hΘ x hc hC i j ha K
  have hsp := rightEndProj_spec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (GG x)
  obtain ⟨-, hinj, -, -, -, -⟩ := cutPiece_chart_physical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC i j hsp.2.1 hR hL hle hA.1 hA.2.1 ha
  obtain ⟨hbig, -, hu⟩ := lemma_15_71_of_printed_closed_atCell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x e hc hC hdiag hne
  have huniq : ∀ i' j' : Cs.X centreSortJ, (∃ a ∈ Dom e i' j', ChN e (GG x) a ≠ 0) → i' = i ∧ j' = j :=
    fun i' j' ha' => ⟨(hu i j i' j' ha ha').1.symm, (hu i j i' j' ha ha').2.symm⟩
  obtain ⟨-, -, -, -, -, i0, j0, ha0, -, -, -, -, -, ⟨u, -, hueq, hchu, -⟩, -⟩ := hbig
  obtain ⟨rfl, rfl⟩ := hu i0 j0 i j ha0 ha
  refine cutPieceClosureTrace_of Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
    Rs O hc hC K x i0 j0 Yc.hostDB huniq hinj hA.2.2.1.1 (hueq ▸ hchu) hrd fun a _ hpt => ?_
  obtain ⟨hc1, hp⟩ := (inNumberedC_iff Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e).mp hC
  have h := ((agree_iff_passNatural Rs (U₀) e hc1).mpr (hp (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
    Yc.positive Yc.d.conjMirror hpc))).symm
  exact ptrR_pieceChartN_calcPoint_scalar Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc hper Rs hc h K x a hpt

include Hg Hz comp kc Dd Lc a₀ in
theorem clause1572iiiCuts_cell : Clause1572iiiCuts Yc hper hpc Rs O := fun x =>
  pieces_carry_cuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O x
    (leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x) (rightLeftAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x)

set_option maxHeartbeats 4000000 in
include Hg Hz comp kc Dd Lc a₀ in
theorem clause1574Piece_cell : Clause1574Piece Yc hper hpc Rs O := by
  intro x e he hle
  have hc : NCP e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hdiag := cut_closedDiagramsScalar Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc Rs O he
  have he' : CutU (SPL (GG x)) e := ⟨he.1, he.2.1, he.2.2.1, hle, he.2.2.2.2⟩
  obtain ⟨-, -, ⟨e', he'c, he's, heq⟩, huniq⟩ := (clause1572iiiCuts_cell Yc hper hpc Rs O Hg Hz comp kc Dd Lc a₀ x).1 e he'
  have hne : LCt e (GG x) ≠ 0 := by rw [heq]; exact (huniq e' he'c he's heq).2
  obtain ⟨f, hch⟩ := wordChain_singleton_of_end Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs O x (leftRightAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x)
    (rightLeftAt_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x) he hle
  refine ⟨f, hch, pieceChartDomain_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc Rs x hc he.1 hne, fun i j ha K => ?_⟩
  exact cutPieceTraceBoth_of_chain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
    Rs O x (hostDB_ne_zero_cell Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs) hch K i j
    (cutPieceSignedReading_cell Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs O x hc he.1 hdiag hle i j ha K)

end Cell

/-- **Lemma 15.72 at a cell and a place**, in the printed wording: `Lemma1572BothFull` (the clauses (i) to (v), (v)
with (T1), (T2) and (T3) as stated in Lemmas 15.74, 15.75 and 15.76), with the closure of (ii)
(`Clause1572iiClosure`) and the last assertion of (iii) (`Clause1572iiiCuts`). -/
def Lemma1572Printed {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite) (hper : 2 < period)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) : Prop :=
  Lemma1572BothFull Yc hper hpc Rs O ∧ Clause1572iiClosure Yc hper hpc Rs O ∧ Clause1572iiiCuts Yc hper hpc Rs O

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.72 (Step 9: transport)**, in the printed wording: at every cell of every support pair of a two-power
cyclic presentation of period `2 ^ s`, `1 < s`, of finite type with conjugation roots, at every place, at the family of
Lemma 15.67(a) with every numbering adjoined, `Lemma1572Printed`. -/
theorem lemma_15_72_printed_full_wording :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1572Printed cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact ⟨lemma_15_72_printed_both_full C hs finite roots pair S cell hpc Rs O,
    clause1572iiClosure_cell cell (two_lt_two_pow hs) hpc Rs O cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀,
    clause1572iiiCuts_cell cell (two_lt_two_pow hs) hpc Rs O cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀⟩

open scoped Classical in
set_option maxHeartbeats 2400000 in
/-- **Lemma 15.72 for every cyclic presentation of finite type in the range of Part D**, in the printed wording: at
every cell, place, numbering and opening of the presentation with conjugation and roots that represents it,
`Lemma1572Printed`. -/
theorem lemma_15_72_printed_all_presentations {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s))),
        haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
        haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
        ∀ (S : ChargedSupportInputs D' (2 ^ s) pair) (cell : RNatCell S C' finite')
          {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
          {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep
            cell.positive cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
          (O : OuterOpening (shoreFamily cell.M)),
          Lemma1572Printed cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨P', R', D', C', roots, hf, hrep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', hf, roots, hrep, ?_⟩
  intro pair
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell pc hpc Cs k Rs O
  exact lemma_15_72_printed_full_wording C' hs hf roots pair S cell hpc Rs O

/-- **Lemma 15.72 (Step 9: a piece from its left end to its right end).** The printed statement: `lemma_15_72_printed_all_presentations`. -/
alias lemma_15_72_printed := lemma_15_72_printed_all_presentations

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.74** ((T1) cuts go to cuts), in the printed wording, at every cell, place, resolution and opening:
(a) for a minimal realisable central projection `k₀` and a string `T₁` of pieces running from `k₀`, every cut `e ≤ k₀`
has exactly one cut `ẽ` below the projection `k` reached with `e T₁ = T₁ ẽ ≠ 0`, and `e ↦ ẽ` is a bijection from the
cuts below `k₀` onto the cuts below `k` (the first part of `lemma_15_74_printed_full_both`); (b) for one piece and a
cut `e` below its left end projection, `Clause1574Piece`: a cut `ẽ` with `eY = Yẽ`, and for every map `a` of the lifts
from the unit into `𝖠` the closure of `ch(a)` from the left is, on `ẽ`, the number that its closure from the right is
on `e`, the trace of the matrix of `a` in the signed coordinates at `e`. -/
theorem lemma_15_74_printed_wording :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      type_of% (lemma_15_74_printed_full_both C hs finite roots pair S cell hpc Rs O).1 ∧
      Clause1574Piece cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact ⟨(lemma_15_74_printed_full_both C hs finite roots pair S cell hpc Rs O).1,
    clause1574Piece_cell cell (two_lt_two_pow hs) hpc Rs O cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀⟩

/-- **Lemma 15.74 ((T1) Cuts go to cuts).** The printed statement: `lemma_15_74_printed_wording`. -/
alias lemma_15_74 := lemma_15_74_printed_wording

end SymPlGH.Paper.Section15Steps
