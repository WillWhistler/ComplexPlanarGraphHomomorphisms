module

public import SymPlGH.Paper.Section15PiecesChartSignedClosurePoints
public import SymPlGH.Paper.Section15PiecesChartDualPointTrace
public import SymPlGH.Paper.Section15PiecesChartSignedFibreJ
public import SymPlGH.Paper.Section15PiecesChartSignedFibre
public import SymPlGH.Paper.Section15PiecesChartSignedUnitTrace
public import SymPlGH.Paper.Section15PiecesChartSignedAssembly
public import SymPlGH.Paper.Section15PiecesChartClosePointTrace
public import SymPlGH.Paper.Section15PiecesChartClosePoint
public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartGramTrace
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# The closure of the chart of a point is the trace of its matrix (Lemma 15.72(ii))

At a central projection `e` with signed coordinates `K` of the calculus of the lifts at `e`, for a piece `G` cut by
`e` with closure `r L_e` of the identity of the cut piece (Lemma 15.72, Step 6), a chart whose Gram on the cut is a
scalar on the domain `𝖠` (15.chartgram), and an algebra `A` on the signed image `J` of `𝖠` whose unit is
`c J^* ω(u)`, `c` times the reading of the cut unit of `𝖠₀`, read through a chart `Φ` as the matrices of `ℂ^{p|q}`,
`p + q = r`: the closure `c' L_e` of the chart of every point `a` of the domain has `c' = c tr Φ⁻¹(J^* σ a)`, the trace
of its matrix under the unital isomorphism `c Φ⁻¹ J^*`.

The closure of the chart `ch(a)` of a point is the trace of `ch(a)` divided by `tr L_e`; the chart of the projected
unit `u_A` is the identity `eG` of the cut piece, so this trace is the trace pairing of `ch(u_A)` with `ch(a)`, by
(15.chartgram) a multiple of the inner product `⟨u_A, a⟩`, which the signed coordinates carry to `⟨σ u_A, σ a⟩` up to
a factor; the closure `r e` of `eG` fixes the factor, and the pairing with `σ u_A` is the trace under `c Φ⁻¹ J^*`.

* `trace_codes_ptrR`: the trace of a partial trace is the trace;
* `pointClosure_eq_trace`: **the closure of the chart of a point is the trace of its matrix**, for every chart `Φ`;
* `pointClosure_eq_trace_pair`: the same on the graded product `B_j ⊗ B_i^{sop}` of the two summand fibres through
  `J Σ`, in the form of the inputs of the signed reading on the graded product of the two summand fibres.

Paper: Lemma 15.72(ii), the paragraph *closures are traces*; Lemma 15.71 ((15.chartgram)); Lemma 15.72, Step 6.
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

/-- **The trace of a partial trace is the trace.** -/
theorem trace_codes_ptrR {X H : Type} [Fintype X] [Fintype H] (W : Matrix (X × H) (X × H) ℂ) :
    (SymPlGH.Evaluation.Odd.Codes.ptrR W).trace = W.trace := by
  simp only [Matrix.trace, Matrix.diag, SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Fintype.sum_prod_type]

/-- The size of the matrices of a chart: `(p + q)² = N`. -/
theorem PQChart.sq_eq {A : FinSuperStarAlgebra} {p q : ℕ} (Φ : PQChart A p q) : (p + q) ^ 2 = A.N := by
  have h := Φ.Φ.finrank_eq
  rw [Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_self, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, mul_one] at h
  rw [sq]; exact h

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "uc" => zeroPairUnitCol M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pt" => chartClosePoint M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bsl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cc" => chartCoeffCol M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1000000 in
/-- **The closure of the chart of a point is the trace of its matrix** (Lemma 15.72(ii), *closures are traces*;
conjunct (6) of `CutPieceSignedReading`): at a central projection `e` below the left end projection of the piece `G`,
whose closure from the right is `r L` on its left end (Step 6), with the Gram of the chart cut by `e` a scalar on the
domain (15.chartgram), for an isometry `J` onto the reading of the projection of the domain and an algebra `A` of
dimension `r²` on the signed image whose unit is `c J^* ω(u)`, `c` times the reading of the cut unit of `𝖠₀`: in
every chart `Φ` of `A` as the matrices of `ℂ^{p|q}`, the closure `c' L_e` of the chart of a point `a` of the domain
has `c' = c tr Φ⁻¹(J^* σ a)`. -/
theorem pointClosure_eq_trace (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (O : OuterOpening (shoreFamily M)) (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) {r : ℕ} (hr₀ : 0 < r)
    (hle : regAlgProd (frobRegAlg R) e (LE (Pr x)) = e)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (Pr x) = (r : ℂ) • LA (LE (Pr x)))
    {γ : ℂ} (hg : chartClosedGram (Bsl) (LC e (Pr x)) = γ • Qd e i j)
    {A : FinSuperStarAlgebra} (hN : A.N = r ^ 2) (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((Qd e i j).submatrix sZ sZ))
    {c : ℂ} (hu : A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀] (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q') :
    ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (Ch e (Pr x) a) = c' • LA e →
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace :=
  chart_dual_point_trace M xfer roots conj keep positive d lxfer hpc hper R hc O hC K x i j hr₀ hle hR hg hN J h1 h2 hu Φ

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LF" => liftFrame M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1000000 in
/-- **The closure of the chart of a point is the trace of its matrix on the graded product of the two summand
fibres** (Lemma 15.72(ii), *closures are traces*): with the fibre algebra `F` of `𝔄` at `e`, the numbered summands
`p_i`, `p_j` of `F` of the dimension `r` read from maps `P_i`, `P_j` of the calculus, the identification `Û` with
`Û^* (P_i ⊗ P_j) Û` the projection of the domain, and an even unitary `Σ` such that the unit of the standardised
graded product `Sg = B_j ⊗ B_i^{sop}` is `c₀ (J Σ)^* ω(u)`, `c₀` times the reading of the cut unit of `𝖠₀`,
`J = W^* (V_i ⊗ V_j)`: in every chart `Φ` of `Sg` as the matrices of `ℂ^{p|q}`, the closure `c L_e` of the chart of a
point `a` of the domain has `c = c₀ tr Φ⁻¹((J Σ)^* σ a)`, the first part of the closure input of the signed reading on the graded product
of the two summand fibres. -/
theorem pointClosure_eq_trace_pair (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (O : OuterOpening (shoreFamily M)) (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) {r : ℕ} (hr₀ : 0 < r)
    (hle : regAlgProd (frobRegAlg R) e (LE (Pr x)) = e)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (Pr x) = (r : ℂ) • LA (LE (Pr x)))
    {γ : ℂ} (hg : chartClosedGram (Bsl) (LC e (Pr x)) = γ • Qd e i j)
    (F : SignedFrobData K [BA] []) {pi pj : Fin F.fibreAlgebra.N → ℂ}
    (hpi : F.fibreAlgebra.EvenCentral pi) (hppi : F.fibreAlgebra.mul pi pi = pi) (hpsi : F.fibreAlgebra.sstar pi = pi)
    (hpj : F.fibreAlgebra.EvenCentral pj) (hppj : F.fibreAlgebra.mul pj pj = pj) (hpsj : F.fibreAlgebra.sstar pj = pj)
    {Pi Pj : Matrix ((LF).L [BA]) ((LF).L [BA]) ℂ} (hPi : Pi ∈ (Kc).maps [BA] [BA]) (hPj : Pj ∈ (Kc).maps [BA] [BA])
    (hri : (K.ω [BA] [BA] Pi).submatrix F.fibreAlgebraE.symm F.fibreAlgebraE.symm = F.fibreAlgebra.leftMat pi)
    (hrj : (K.ω [BA] [BA] Pj).submatrix F.fibreAlgebraE.symm F.fibreAlgebraE.symm = F.fibreAlgebra.leftMat pj)
    {Uh : Matrix ((LF).L [BA, BA]) ((LF).L [Z₀]) ℂ} (hU : Uh ∈ (Kc).maps [Z₀] [BA, BA])
    (hUH : Uhᴴ ∈ (Kc).maps [BA, BA] [Z₀])
    (hbal : K.ω [Z₀] [BA, BA] Uh * (K.ω [Z₀] [BA, BA] Uh)ᴴ * K.ω [BA, BA] [BA, BA] ((LF).prodMap Pi Pj) =
      K.ω [BA, BA] [BA, BA] ((LF).prodMap Pi Pj))
    (hrange : (K.ω [Z₀] [BA, BA] Uh)ᴴ * K.ω [BA, BA] [BA, BA] ((LF).prodMap Pi Pj) * K.ω [Z₀] [BA, BA] Uh =
      K.ω [Z₀] [Z₀] ((Qd e i j).submatrix sZ sZ))
    (hd : ∀ (Z : F.fibreAlgebra.EvenBlocks) l, Z.k l = r) (hτi : F.fibreAlgebra.τ pi = r)
    (hτj : F.fibreAlgebra.τ pj = r)
    (Sw : Matrix (Fin (F.pairAlg hpi hppi hpsi hpj hppj hpsj).N)
      (Fin (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj) (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).N) ℂ)
    (hSw : Swᴴ * Sw = 1) (hSwH : Sw * Swᴴ = 1)
    {c₀ : ℂ} (hu : (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj)
      (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).standardize.u =
      c₀ • ((F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw)ᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
        (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t)) :
    ∀ (p q : ℕ) (Φ : PQChart (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj)
      (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).standardize p q),
    ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c • leftMulR (frobRegAlg R) e →
      c = c₀ * (Φ.Φ.symm ((F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw)ᴴ *ᵥ
        signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace := by
  intro p q Φ
  obtain ⟨-, hNi⟩ := summandAlg_gradedSimple F.fibreAlgebra_special hr₀ hd hpi hppi hpsi hτi
  obtain ⟨-, hNj⟩ := summandAlg_gradedSimple F.fibreAlgebra_special hr₀ hd hpj hppj hpsj hτj
  have hJ1 := F.signedImageJ_iso hpi hppi hpsi hpj hppj hpsj Uh hPi hPj hri hrj hU hUH hbal
  have hJ2 := F.signedImageJ_range hpi hppi hpsi hpj hppj hpsj Uh hPi hPj hri hrj
  refine pointClosure_eq_trace M xfer roots conj keep positive d lxfer hpc hper R hc O hC K x i j hr₀ hle hR hg
    (A := (gTensorAlg (summandAlg F.fibreAlgebra pj hpj hppj hpsj)
      (summandAlg F.fibreAlgebra pi hpi hppi hpsi)).standardize)
    (by change (gTensorAlg _ _).N = _; rw [gTensorAlg_N, hNi, hNj, sq])
    (F.signedImageJ hpi hppi hpsi hpj hppj hpsj Uh * Sw) ?_ ?_ hu Φ
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Sw, hJ1, Matrix.one_mul, hSw]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sw, hSwH, Matrix.one_mul, hJ2]
    exact hrange

end SymPlGH.Paper.Section15Steps
