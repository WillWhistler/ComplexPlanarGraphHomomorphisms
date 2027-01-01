module

public import SymPlGH.Paper.Section15Lemma1572ClauseTwoChart
public import SymPlGH.Paper.Section15PiecesChartOnActive
public import SymPlGH.Paper.Section15Lemma1572CellClosings
public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgSep
public import SymPlGH.Paper.Section15PiecesChartSignedSummandReading
public import SymPlGH.Paper.Section15PiecesChartSummandDimFinal
public import SymPlGH.Paper.Section15PiecesChartDomainLaws
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartClosePoint
public import SymPlGH.Paper.Section15PiecesChartDomainScalarBalancePlace
public import SymPlGH.Paper.Section15PiecesChartCountsAtCells
public import SymPlGH.Paper.Section15PiecesChartActReal
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTrace
public import SymPlGH.Paper.Section15Lemma1572Printed
public import SymPlGH.Paper.Section15PiecesEndRealisable
public import SymPlGH.Paper.Section15PiecesPartialTraces1572
public import SymPlGH.Paper.Section15Lemma1572ClauseFiveCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCountFine

/-!
# Lemma 15.71 (Step 8: the algebra of a piece) at the cells, as printed

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, over `ℂ`: a piece `Y`
(the range of the projection `G = Θ_x` of a numbered label of `J`) and a central projection `e` of `𝒩` with `eY ≠ 0`
whose two actions agree on the lift, at every place, of every object of grade zero (`e ∈ 𝒞`) and on which the closed
diagrams of the lifts are scalars.

* `pieceOpInner`: the inner product `tr(K^* K′)` of two operators on `𝒩 ⊗ Vᵛ V`, closed over the piece (the partial
  trace over `Vᵛ V`) and then traced over `𝒩`;
* `unitNormedInner`: the inner product of `𝖠` in which its unit `u` has `u^* u = d e`: the positive multiple of the
  inner product of the lift for which `⟨u, u⟩` is `d tr(L_e)`, the trace over `𝒩` of `d e`;
* `scalar_of_inNumberedC_of_closedDiagrams`: an element `z` of `𝒞` is a closed diagram of the lifts, so `e z = c e`;
* `unitNormedPairing`: the `𝒩`-valued form of that inner product, `(r / c) A^* B` for the columns of two elements;
* `le_leftEndProj_of_closedDiagrams`: the left end projection of the piece contains `e`;
* `eq_zero_of_vecCol_eq_zero`, `firstCut_ne_zero_of_active`: a vector is determined by its column; the two summands
  between which a piece lies are not annihilated by `e`;
* `lemma_15_71_printed`: **Lemma 15.71**.

Paper: Lemma 15.71.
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

/-! ### The two inner products of Lemma 15.71 -/

section Inner

variable {k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The inner product `tr(K^* K′)` of operators, closed over the piece** (Lemma 15.71): the closure of `K^* K′`
over the strand `Y`, an operator on `𝒩`, traced over `𝒩`. -/
def pieceOpInner (K K' : Matrix (Fin k × Y) (Fin k × Y) ℂ) : ℂ :=
  Matrix.trace (SymPlGH.Evaluation.Odd.Codes.ptrR (Kᴴ * K'))

theorem pieceOpInner_eq_trace (K K' : Matrix (Fin k × Y) (Fin k × Y) ℂ) :
    pieceOpInner K K' = Matrix.trace (Kᴴ * K') := by
  simp only [pieceOpInner, SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Fintype.sum_prod_type]

variable {ι : Type} [Fintype ι]

/-- **The inner product of `𝖠` normalised at its unit** (Lemma 15.71): for the unit `u` of `𝖠`, the multiple of the
inner product `⟨a, b⟩ = Σ ā b` of the lift for which `u` has the squared norm `r t`; with `r = d` the residual
dimension and `t = tr(L_e)` this is the inner product in which `u^* u = d e`, read through the trace over `𝒩`. -/
def unitNormedInner (r t : ℂ) (u a b : ι → ℂ) : ℂ :=
  r * t / (star u ⬝ᵥ u) * (star a ⬝ᵥ b)

theorem unitNormedInner_unit (r t : ℂ) {u : ι → ℂ} (hu : star u ⬝ᵥ u ≠ 0) :
    unitNormedInner r t u u u = r * t := by
  unfold unitNormedInner
  rw [div_mul_cancel₀ _ hu]

variable {X Z : Type} [Fintype X]

/-- **The `𝒩`-valued inner product of `𝖠` normalised at its unit** (Lemma 15.71): for maps `A`, `B` from `𝒩` into
the lift (the columns `n ↦ n a`, `n ↦ n b`), the multiple `(r / c) A^* B` of their `𝒩`-valued pairing, where the unit
has `u^* u = c e`; with `r = d` the unit then has `u^* u = d e`. -/
def unitNormedPairing (r c : ℂ) (A B : Matrix X Z ℂ) : Matrix Z Z ℂ :=
  (r / c) • (Aᴴ * B)

theorem unitNormedPairing_unit (r : ℂ) {c : ℂ} (hc : c ≠ 0) {A : Matrix X Z ℂ} {E : Matrix Z Z ℂ}
    (h : Aᴴ * A = c • E) : unitNormedPairing r c A A = r • E := by
  unfold unitNormedPairing
  rw [h, smul_smul, div_mul_cancel₀ _ hc]

end Inner

/-! ### Closed diagrams and the left end of a piece -/

section Family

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

/-- **An element of `𝒞` is a scalar on `e`** (Lemma 15.71, *the calculus of the lifts*): the left multiplication by
an element `z` of `𝒞` commutes with the two multiplications of `𝒩` and with the passages of `𝒩` through the numbered
bundles, so it is a closed diagram of the lifts, and on `e` it is a multiple of `e`. -/
theorem scalar_of_inNumberedC_of_closedDiagrams (O : OuterOpening (shoreFamily M)) {e z : Fin k → ℂ}
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z) :
    ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e := by
  obtain ⟨hzc, hzB⟩ := (inNumberedC_iff M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O z).mp hz
  have hu : leftMulR (frobRegAlg R) z *ᵥ (frobRegAlg R).unit = z :=
    StepsBimoduleMaps.leftMulR_mulVec_unit (frobRegAlg R) (frobRegAlg_mul_unit R) z
  have h := hdiag (leftMulR (frobRegAlg R) z)
    (fun a => by
      rw [show leftMulR (frobRegAlg R) z = rightMulR (frobRegAlg R) z from hzc]
      exact (leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R) a z).symm)
    (fun a => leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R) z a)
    (fun B _ => hzB B)
  rw [hu] at h
  exact h

include hper in
/-- **The left end projection of a piece contains `e`** (Lemma 15.71, the proof, *the chart keeps inner products*):
the left end projection `sp′` is a realisable central projection, so it lies in `𝒞` and is a scalar `c` on `e`;
`c² = c`, and `c ≠ 0` since `eG ≠ 0`; so `e sp′ = e`. -/
theorem le_leftEndProj_of_closedDiagrams (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc R e
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ≠ 0) :
    regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) = e := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set s := leftEndProj M xfer roots conj keep positive d lxfer hpc R G
  have hspec := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R G
  have hsC := realisableCentralProj_inNumberedC M xfer roots conj keep positive d lxfer hpc hper R O
    (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  obtain ⟨c, hcs⟩ := scalar_of_inNumberedC_of_closedDiagrams M xfer roots conj keep positive d lxfer hpc R O hdiag hsC
  have hA := frobRegAlg_assoc R
  have hLs : leftMulR (frobRegAlg R) s * leftMulR (frobRegAlg R) s = leftMulR (frobRegAlg R) s := by
    rw [← leftMulR_regAlgProd _ hA, hspec.1.2.1]
  have hes : leftMulR (frobRegAlg R) e * leftMulR (frobRegAlg R) s = c • leftMulR (frobRegAlg R) e := by
    rw [← leftMulR_regAlgProd _ hA, hcs, leftMulR_smul']
  -- the cut by `e` factors through the cut by `s`
  have hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      c • leftCut M xfer roots conj keep positive d lxfer hpc R e G := by
    have hG : leftCut M xfer roots conj keep positive d lxfer hpc R s G = G := hspec.2.1
    conv_lhs => rw [← hG]
    unfold leftCut numLeft
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hes, Matrix.smul_kronecker,
      Matrix.smul_mul]
  have hc1 : c = 1 := by
    by_contra h1
    apply hne
    have h2 : (1 - c) • leftCut M xfer roots conj keep positive d lxfer hpc R e G = 0 := by
      rw [sub_smul, one_smul, ← hcut, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm h1))
  rw [hcs, hc1, one_smul]

include hper in
/-- A numbered summand cut by `e` is idempotent. -/
private theorem summandCut_mul_self (he : regAlgProd (frobRegAlg R) e e = e) (i : Cs.X centreSortJ) :
    summandCut M xfer roots conj keep positive d lxfer hpc R e i * summandCut M xfer roots conj keep positive d lxfer hpc R e i =
      summandCut M xfer roots conj keep positive d lxfer hpc R e i := by
  have hw := zeroAlgSummandWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R i
  have hid : zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i =
      zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i := by
    unfold zeroAlgSummandWord
    rw [Matrix.submatrix_mul_equiv, zeroAlgSummand_idem]
  unfold summandCut
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i), hw.2.1 e,
    Matrix.mul_assoc, hid, ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]

/-- The element of a numbered summand in the fibre algebra at the cut is idempotent. -/
private theorem summandElt_mul_self (he : regAlgProd (frobRegAlg R) e e = e) (hs : regAlgStar (frobRegAlg R) e = e)
    (hc : RegAlgCentral (frobRegAlg R) e)
    (hC : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = wordLeft M xfer roots conj keep positive d lxfer hpc R W e)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))  (i : Cs.X centreSortJ) :
    (signedFibreAlg M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mul
        (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)
        (summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i) =
      summandElt M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i :=
  (signedFibreData M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω).mul_self_of_reading
    (summandCut_mem M xfer roots conj keep positive d lxfer hpc hper R e i)
    (summandCut_mul_self M xfer roots conj keep positive d lxfer hpc hper R he i)
    (signedFibreAlg_summand_leftMat M xfer roots conj keep positive d lxfer hpc hper R he hs hc hC ω i)

/-- **A vector of a lift is determined by its column**: the column `n ↦ n v` vanishes only for `v = 0`, the unit of
`𝒩` acting as the identity. -/
theorem eq_zero_of_vecCol_eq_zero (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (v : liftL M xfer roots conj keep positive d hpc k U → ℂ)
    (h : vecCol M xfer roots conj keep positive d lxfer hpc R U v = 0) : v = 0 := by
  have hsum : ∑ r, (frobRegAlg R).unit r • leftMulR (frobRegAlg R) (Pi.single r 1) =
      leftMulR (frobRegAlg R) (frobRegAlg R).unit := by
    ext i b
    simp only [leftMulR, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcol : ∀ r, (leftMulR (frobRegAlg R) (Pi.single r 1) ⊗ₖ
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ
        v = 0 := by
    intro r
    funext p
    have := congrFun (congrFun h p) (r, (show strType q [] from ()))
    simpa [vecCol] using this
  have hv : v = (leftMulR (frobRegAlg R) (frobRegAlg R).unit ⊗ₖ
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ
        v := by
    rw [leftMulR_unit', Matrix.one_kronecker_one, Matrix.one_mulVec]
  have hsk : ∀ s : Finset (Fin k), (∑ r ∈ s, (frobRegAlg R).unit r • leftMulR (frobRegAlg R) (Pi.single r 1)) ⊗ₖ
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ) =
      ∑ r ∈ s, ((frobRegAlg R).unit r • leftMulR (frobRegAlg R) (Pi.single r 1)) ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Matrix.zero_kronecker]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]
  rw [hv, ← hsum, hsk, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Matrix.smul_kronecker, Matrix.smul_mulVec, hcol r, smul_zero]

/-- **The two summands between which a piece lies are not annihilated by `e`**: if the chart does not vanish on the
product `𝖠` of the summands numbered `i` and `j`, cut by `e`, then neither `(L_e ⊗ 1) 𝔭_i` nor `(L_e ⊗ 1) 𝔭_j` is
zero. -/
theorem firstCut_ne_zero_of_active (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (i j : Cs.X centreSortJ)
    (ha : ∃ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      pieceChartN M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a ≠ 0) :
    zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0 ∧
      zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e j ≠ 0 := by
  have key : zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j ≠ 0 := by
    intro h0
    obtain ⟨a, ⟨v, rfl⟩, hne⟩ := ha
    apply hne
    have hP : chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j = 0 := by
      unfold chartDomainProj
      rw [h0]
      simp
    change pieceChartN M xfer roots conj keep positive d lxfer hpc R e _
      (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j *ᵥ v) = 0
    rw [hP, Matrix.zero_mulVec, map_zero]
  refine ⟨fun h0 => key ?_, fun h0 => key ?_⟩
  · have e1 : zeroAlgPairCut M xfer roots conj keep positive d lxfer hpc R e i j =
        (zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ⊗ₖ
          (1 : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H (zeroAlgCode M xfer roots conj keep positive d hpc).H ℂ)) *
          zeroAlgAfter M xfer roots conj keep positive d lxfer hpc R j := rfl
    rw [e1, h0, Matrix.zero_kronecker, Matrix.zero_mul]
  · rw [zeroAlgPairCut_eq_after M xfer roots conj keep positive d lxfer hpc R hc
      (zeroAlgPass_leftMulR_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hc hC) i j, h0]
    unfold afterBundle
    rw [Matrix.kronecker_zero]
    ext a b
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero]

end Family

/-! ### Lemma 15.71 at the cells -/

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))
  (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
  (a₀ : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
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
local notation "Gram₀" => pieceChartGram₀ Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
  hpc Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Agr" => chart_word_agree_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
  Yc.d.conjMirror Yc.lxfer hpc Rs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "SFA" => signedFibreAlg Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "SEl" => summandElt Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
  hper Rs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LegDW" => KindCharts.legString (shoreKindCharts Yc.M) [false, true]

include Hg Hz comp kc Dd Lc a₀ in
/-- **Lemma 15.71** (Step 8: the algebra of a piece), at a cell, at the family of Lemma 15.67(a) with one numbering
`𝒩` adjoined. Let `Y` be a piece (the range of the projection `G = Θ_x`) and `e` a central projection of `𝒩` with
`eY ≠ 0` whose two actions agree on the lift, at every place, of every object of grade zero (`e ∈ 𝒞`) and on which
the closed diagrams of the lifts are scalars. Then:

* the lifts at all places, cut by `e`, have signed coordinates;
* in every signed coordinates at `e` the lift of `𝔄`, cut by `e` (the fibre algebra `signedFibreAlg`), is a sum of
  graded-simple summands (the even central blocks, which sum to the unit), each of the dimension `d`;
* the action of the lift of `𝖠₀ = 𝔄 ⊗ 𝔄` on the doubled wire, the left action of the one summand and the right action
  of the other, is realisable, and the chart `ch` is formed from it, balanced over `𝒩` and cut by `eG`;
* the piece lies under `e` between two numbered summands `i`, `j` (the chart does not vanish on the product `𝖠` of
  the two summands, cut by `e`); neither summand is annihilated by `e`, and in every signed coordinates at `e` the part
  of the lift of `𝔄` at each of them is one of the graded-simple summands;
* on `𝖠` the chart takes values in the operators on the cut piece that commute with the right action of `𝒩`,
  respects products, adjoints and units, and satisfies `ch^* ch = 1` on `𝖠`: the unit `u` of `𝖠` (the lifted unit
  projected to `𝖠`) is sent to the identity `eG` of the cut piece; its `𝒩`-valued square `u^* u` is a nonzero
  multiple of `e`, and in the inner product of `𝖠` so normalised that `u^* u = d e`, also read through the trace over
  `𝒩`, `tr(ch(a)^* ch(b))`, closed over the piece, is the inner product of `a` and `b`; the closure of
  `ch(u)^* ch(u)` over the piece is `d e`;
* `tr(ch^* ch)`, the dimension of `𝖠`, is `d² tr(L_e)`, `L_e` the multiplication by `e` on `𝒩`.

Here `d` is the residual dimension. The dimension of `𝖠` and the scalar Gram of the chart on `𝖠` (Step 8, at the
active pair, read in the signed coordinates at `e`), the trace `d` of a nonzero numbered summand in the fibre
algebra, and the labels of the two summands of the piece fixing the cut piece (*the two summands of a piece*) enter
through `hdim`, `hgram`, `hτ` and `hbetween`. -/
theorem lemma_15_71_printed
    (hdim : ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : NCP e) (hC : InC e) (hdiag : CDS e)
      (hle : regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e)
      (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0),
      (Module.finrank ℂ (Dom e i j) : ℂ) = (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e))
    (hgram : ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : NCP e) (hC : InC e) (hdiag : CDS e)
      (hle : regAlgProd (frobRegAlg Rs) e (SPL (GG x)) = e)
      (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0),
      ∃ c : ℂ, ∀ a ∈ Dom e i j, star a ⬝ᵥ Gram₀ x *ᵥ a = c * (star a ⬝ᵥ a))
    (hτ : ∀ {e : Fin k → ℂ} (hc : NCP e) (hC : InC e) (hdiag : CDS e) (ω : CutSignedCoords (Kc e)),
      ∀ i : Cs.X centreSortJ,
        zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i ≠ 0 →
        (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).τ (SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i) =
          (Yc.hostDB : ℂ))
    (hbetween : ∀ (x : Cs.X pieceSort) {e : Fin k → ℂ} (hc : NCP e) (hC : InC e) (hdiag : CDS e)
      (hne : LCt e (GG x) ≠ 0) (i j : Cs.X centreSortJ) (ha : ∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0),
      ChN e (GG x) (chartClosePoint Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
        e i j) = LCt e (GG x)) :
    ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ) (hc : NCP e) (hC : InC e), CDS e → LCt e (GG x) ≠ 0 →
      Nonempty (CutSignedCoords (Kc e)) ∧
      (∀ ω : CutSignedCoords (Kc e),
        Nonempty (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks ∧
        (∀ (Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks) (l : Fin Z.r),
          (summandAlg _ (Z.z l) (Z.central l) (Z.idem l) (Z.sa l)).GradedSimple ∧
            (summandAlg _ (Z.z l) (Z.central l) (Z.idem l) (Z.sa l)).N = Yc.hostDB)) ∧
      (∃ c : ℂ, c ≠ 0 ∧ ((bundleWC Yc.M (Z₀)).tensor LegDW).Realisable LegDW
        (c • chartAction Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)) ∧
      (∀ a, ChN e (GG x) a = LCt e (GG x) *
        balancedCore (frobRegAlg Rs) (doubledPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
          Yc.lxfer hpc Rs)
          (chartSliceSum (frobRegAlg Rs) (chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
            Yc.d.conjMirror hpc) a) * LCt e (GG x)) ∧
      ∃ i j : Cs.X centreSortJ, (∃ a ∈ Dom e i j, ChN e (GG x) a ≠ 0) ∧
        zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i ≠ 0 ∧ zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e j ≠ 0 ∧
        (∀ ω : CutSignedCoords (Kc e), ∀ Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks,
          (∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i = Z.z l) ∧ ∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω j = Z.z l) ∧
        (∀ a ∈ Dom e i j, ChN e (GG x) a ∈ CPA e (GG x)) ∧
        (∃ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (S : Matrix (Z₀).L (Z₀).L ℂ) (u₀ : (Z₀).L → ℂ),
          (∀ a b, ChN e (GG x) a * ChN e (GG x) b =
            ChN e (GG x) (liftChartProduct (frobRegAlg Rs) (frobRefPass Rs (U₀)) μ a b)) ∧
          (∀ a, (ChN e (GG x) a)ᴴ = ChN e (GG x) (liftChartStar (frobRegAlg Rs) (frobRefPass Rs (U₀)) S a)) ∧
          ChN e (GG x) (chartPure (frobRegAlg Rs).unit u₀) = LCt e (GG x)) ∧
        (∃ u ∈ Dom e i j, u = chartClosePoint Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j ∧ ChN e (GG x) u = LCt e (GG x) ∧
          (∀ v ∈ Dom e i j, ChN e (GG x) v = LCt e (GG x) → v = u) ∧
          0 < (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) ∧
          unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u u u =
            (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) ∧
          (∃ c : ℂ, c ≠ 0 ∧ (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u)ᴴ * chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u = c • wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs [] e ∧
            unitNormedPairing (Yc.hostDB : ℂ) c (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u) (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u) =
              (Yc.hostDB : ℂ) • wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs [] e) ∧
          SymPlGH.Evaluation.Odd.Codes.ptrR ((ChN e (GG x) u)ᴴ * ChN e (GG x) u) =
            (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs) e ∧
          ∀ a ∈ Dom e i j, ∀ b ∈ Dom e i j, pieceOpInner (ChN e (GG x) a) (ChN e (GG x) b) =
            unitNormedInner (Yc.hostDB : ℂ) (Matrix.trace (leftMulR (frobRegAlg Rs) e)) u a b) ∧
        (Module.finrank ℂ (Dom e i j) : ℂ) = (Yc.hostDB : ℂ) ^ 2 * Matrix.trace (leftMulR (frobRegAlg Rs) e) := by
  intro x e hc hC hdiag hne
  have hle := le_leftEndProj_of_closedDiagrams Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs O x hc hdiag hne
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hne
    unfold leftCut numLeft
    rw [leftMulR_zero', Matrix.zero_kronecker, Matrix.zero_mul]
  let E : SignedCoordsAt.LiftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs :=
    ⟨e, hc, Agr hC⟩
  -- the residual dimension is that of the vacuum of a fine cut
  have hg : ((Yc.jFineCut.vacuum.V.dB : ℝ) : ℂ) = (Yc.hostDB : ℂ) := by
    rw [← Yc.hostDB_eq_fineCut Yc.jFineCut Yc.cellPadUnit_nonempty]
    push_cast
    rfl
  refine ⟨⟨SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag he0⟩, ?_, ?_, fun a => rfl, ?_⟩
  · intro ω
    have hsp := signedFibreAlg_special Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω
    have hk := signedFibreAlg_blocks_k Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) hg
    refine ⟨FinSuperStarAlgebra.nonempty_evenBlocks _, fun Z l => ?_⟩
    refine signedFibreAlg_summand_gradedSimple Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) hg
        (Z.central l) (Z.idem l) (Z.sa l) ?_
    rw [Z.τ_z hsp l, hk Z l]
  · exact chartAction_word_realisable Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
  obtain ⟨i, j, ha⟩ := pieceChartDomain_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc Rs x hc hC hne
  have hsp := (rightEndProj_spec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
    (GG x)).2.1
  have hR := SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrRight Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cutPiece_chart_physical Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
    Yc.d.conjMirror Yc.lxfer hpc Rs x hc hC i j hsp hR
    (SymPlGH.Paper.Section15.RNatCell.pieceProj_ptrLeft Yc hper Hg Hz comp kc Dd Lc a₀ hpc Rs x) hle
    (hdim x hc hC hdiag hle i j ha) (hgram x hc hC hdiag hle i j ha) ha
  obtain ⟨hi0, hj0⟩ := firstCut_ne_zero_of_active Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc Rs O x hc hC i j ha
  have hblock : ∀ ω : CutSignedCoords (Kc e), ∀ Z : (SFA hc.2.1 hc.2.2 hc.1 (Agr hC) ω).EvenBlocks,
      ∀ i' : Cs.X centreSortJ, zeroAlgFirstCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i' ≠ 0 →
        ∃ l, SEl hc.2.1 hc.2.2 hc.1 (Agr hC) ω i' = Z.z l := by
    intro ω Z i' hi'
    have hsp := signedFibreAlg_special Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω
    have hk := signedFibreAlg_blocks_k Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω Yc.jFineCut (hostDB_pos Yc) hg
    exact eq_block_of_τ hsp Z (hostDB_pos Yc) (hk Z)
      (summandElt_evenCentral Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        hper Rs hc.2.1 hc.2.2 hc.1 (Agr hC) ω i')
      (summandElt_mul_self Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
        hc.2.1 hc.2.2 hc.1 (Agr hC) ω i')
      (hτ hc hC hdiag ω i' hi')
  refine ⟨i, j, ha, hi0, hj0, fun ω Z => ⟨hblock ω Z i hi0, hblock ω Z j hj0⟩, h1, h5, ?_,
    hdim x hc hC hdiag hle i j ha⟩
  -- the unit of `𝖠`: the projected lifted unit, sent to the identity of the cut piece
  let ω₀ : CutSignedCoords (Kc e) := SignedCoordsAt.cutSignedCoords_printed_of_diag Yc.M Yc.xfer Yc.roots Yc.conj
    Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag he0
  obtain ⟨hu, hpt, -⟩ := chart_close_point Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc hper Rs O hc hC ω₀ i j
  have hchu := hbetween x hc hC hdiag hne i j ha
  set u := chartClosePoint Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j with hudef
  obtain ⟨c, hcpos, hgr⟩ := h4
  have hu0 : star u ⬝ᵥ u ≠ 0 := by
    intro h0
    have hz : u = 0 := dotProduct_star_self_eq_zero.mp h0
    apply hne
    rw [← hchu, hz, map_zero]
  -- the closure of the identity of the cut piece is `d e`
  have hidem := leftCut_pieceProj_idem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc Rs hc x
  have hherm := leftCut_pieceProj_herm Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
    hpc Rs hc x
  have hptr : SymPlGH.Evaluation.Odd.Codes.ptrR ((LCt e (GG x))ᴴ * LCt e (GG x)) =
      (Yc.hostDB : ℂ) • leftMulR (frobRegAlg Rs) e := by
    rw [hherm, hidem, leftCut, numLeft, codes_ptrR_kron_one_mul, hR, Matrix.mul_smul,
      ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hle]
  have htr : Matrix.trace ((LCt e (GG x))ᴴ * LCt e (GG x)) =
      (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) := by
    rw [hherm, hidem, piece_trace_leftCut x hR e, ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hle]
  have hcu : c = (Yc.hostDB : ℂ) * Matrix.trace (leftMulR (frobRegAlg Rs) e) / (star u ⬝ᵥ u) := by
    have h := hgr u hu u hu
    rw [hchu, htr] at h
    rw [h, mul_div_cancel_right₀ _ hu0]
  -- the `𝒩`-valued pairing of the unit with itself is a multiple of `e`
  have hcol : (chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u)ᴴ * chartCoeffCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs u ∈ (Kc e).maps [] [] :=
    cutLiftCalc_comp_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hc.2.1
      hpt (cutLiftCalc_adj_mem Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
        hc.2.2 hpt)
  obtain ⟨cu, hcu'⟩ := SignedCoordsAt.cutLiftCalc_closedScalars_of_diag Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep
    Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs E hdiag _ hcol
  have hcu0 : cu ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hcu'
    have h0 := (Matrix.conjTranspose_mul_self_eq_zero).mp hcu'
    have hv := eq_zero_of_vecCol_eq_zero Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
      Rs _ _ h0
    apply hu0
    have hz : u = 0 := by
      funext p
      have := congrFun hv ((chartSingleLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k
        (Z₀)).symm p)
      simpa using this
    rw [hz, dotProduct_zero]
  refine ⟨u, hu, rfl, hchu, fun v hv hv' => h2 hv hu (hv'.trans hchu.symm), hcu ▸ hcpos,
    unitNormedInner_unit _ _ hu0, ⟨cu, hcu0, hcu', unitNormedPairing_unit _ hcu0 hcu'⟩, by rw [hchu, hptr],
    fun a ha' b hb => ?_⟩
  rw [pieceOpInner_eq_trace, hgr a ha' b hb, hcu]
  rfl

end SymPlGH.Paper.Section15Steps
