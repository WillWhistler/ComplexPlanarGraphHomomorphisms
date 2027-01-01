module

public import SymPlGH.Paper.Section15PiecesChartSignedClosure
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol
public import SymPlGH.Paper.Section15ChartDomainCalc
public import SymPlGH.Paper.Section15PiecesLiftClosures
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordOne

/-!
# The closure of a cut piece on its points (Lemma 15.72(ii))

At a central projection `e` with signed coordinates `K` of the calculus of the lifts at `e`, with an algebra `A` on
the signed image `J` of the domain `𝖠` whose unit is `c J^* ω(u)`, read through a chart `Φ` as the matrices of
`ℂ^{p|q}` with the closures of the points read as traces: the multiple `κ = c̄ (1 ⊗ u)^*` of the counit is, on every
point `a` of the domain whose closure is a scalar on `e`, the closure of the chart of `a`: `κ ∘ (n ↦ n a)` is the
closure `ptr(ch a)` of the cut piece from the right.

* `cutLiftCalc_wordLeft_cut`, `cutLiftCalc_comm_wordLeft_central`: the maps of the calculus at a central projection
  are cut by `e` and commute with the left actions;
* `cutSignedCoords_card_nil`: the signed space of the unit is a point;
* `zeroPairCounit_points`: **on the points, the closure map is the closure of the chart.**

Paper: Lemma 15.72(ii), the paragraph *closures are traces*; Theorem 13.32.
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

/-- The reading of a matrix on a column summed over its columns. -/
theorem mulVec_rowSum {m n o : Type} [Fintype n] [Fintype o] (A : Matrix m n ℂ) (B : Matrix n o ℂ) :
    (A *ᵥ fun s => ∑ t, B s t) = fun s => ∑ t, (A * B) s t := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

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

/-- **The maps of the calculus at an idempotent `e` are cut by `e`**: `(L_e ⊗ 1) h = h`. -/
theorem cutLiftCalc_wordLeft_cut (he : regAlgProd (frobRegAlg R) e e = e) {U U' : List LO}
    {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (Kc).maps U U') : Lw U' e * h = h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, _, rfl⟩ := hx
    rw [← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he]
  | zero => rw [Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.mul_smul, hx]

/-- **The maps of the calculus at a central `e` commute with the left actions.** -/
theorem cutLiftCalc_comm_wordLeft_central (hcen : RegAlgCentral (frobRegAlg R) e) {U U' : List LO}
    {h : Matrix (LL k U') (LL k U) ℂ} (hh : h ∈ (Kc).maps U U') (z : Fin k → ℂ) :
    h * Lw U z = Lw U' z * h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [Matrix.mul_assoc, hg.2.1 z, ← Matrix.mul_assoc,
      wordLeft_comm_of_central M xfer roots conj keep positive d lxfer hpc R U' hcen z, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

/-- **The signed space of the unit is a point**: the closures are traces, `tr L_e = tr L_e · |S_∅|`. -/
theorem cutSignedCoords_card_nil (K : CutSignedCoords (Kc)) : Fintype.card (K.S []) = 1 := by
  have h := K.trace _ (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [])
  rw [trace_cutLiftCalc_idm_nil M xfer roots conj keep positive d lxfer hpc hper R e, K.id, Matrix.trace_one] at h
  have h' : (Kc).cutTrace * ((Fintype.card (K.S []) : ℕ) : ℂ) = (Kc).cutTrace * 1 := by
    rw [mul_one]; exact h.symm
  exact_mod_cast mul_left_cancel₀ K.cutTrace_ne h'

/-- The counit commutes with the left actions. -/
theorem zeroPairCounit_comm_wordLeft (z : Fin k → ℂ) :
    zeroPairCounit M xfer roots conj keep positive d hpc (k := k) * Lw [Z₀] z =
      Lw [] z * zeroPairCounit M xfer roots conj keep positive d hpc (k := k) := by
  unfold zeroPairCounit wordLeft
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- **On the points, the closure map is the closure of the chart** (Lemma 15.72(ii), *closures are traces*): for a
central projection `e`, an isometry `J` onto the reading of the projection of the domain, an algebra `A` on the signed
image with the unit `c J^* ω(u)`, and a chart `Φ` of `A` in which the closure `c′ L_e` of the chart of a point is
read as `c′ = tr Φ⁻¹(J^* σ a)`: at every point `a` of the domain whose closure is a scalar on `e`, the multiple
`κ = c̄ (1 ⊗ u)^*` of the counit has `κ ∘ (n ↦ n a) = ptr(ch a)`. -/
theorem zeroPairCounit_points (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)
    {A : FinSuperStarAlgebra} (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ))
    (c : ℂ) (hu : A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q')
    (h6 : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      c' = (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace)
    (a : Fin k × (Z₀).L → ℂ) (ha : a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (c' : ℂ)
    (hc' : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e)
    (n n' : Fin k) (u u' : wordL M xfer roots conj keep positive d hpc []) :
    ((star c • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) *
        chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a) (n, u) (n', u') =
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) n n' := by
  have hc6 := h6 a ha hpt c' hc'
  rw [hc']
  have hee := hc.2.1
  set Pd := (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ with hPd
  have hPm : Pd ∈ (Kc).maps [Z₀] [Z₀] := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  -- the projection of the domain is idempotent, by the faithful reading
  have hPP : Pd * Pd = Pd := by
    have hm : Pd * Pd - Pd ∈ (Kc).maps [Z₀] [Z₀] :=
      Submodule.sub_mem _ (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hee hPm hPm) hPm
    have h0 : K.ω [Z₀] [Z₀] (Pd * Pd - Pd) = 0 := by
      rw [map_sub, K.comp _ _ hPm hPm, ← h2, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, h1, Matrix.one_mul, sub_self]
    exact sub_eq_zero.mp (K.faithful _ hm h0)
  -- the column of `a` is fixed by the projection of the domain
  set col := chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a with hcol
  have hcolm : col ∈ (Kc).maps [] [Z₀] := hpt
  have hPcol : Pd * col = col := by
    obtain ⟨b, rfl⟩ := ha
    have hv : (fun p => (Matrix.toLin' (chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j) b) (sZ p)) =
        Pd *ᵥ fun p => b (sZ p) := by
      funext p
      rw [Matrix.toLin'_apply]
      simp only [hPd, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact (Equiv.sum_comp sZ (fun r => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j (sZ p) r *
        b r)).symm
    have hcomm : ∀ z, Pd * Lw [Z₀] z = Lw [Z₀] z * Pd :=
      cutLiftCalc_comm_wordLeft_central M xfer roots conj keep positive d lxfer hpc hper R hc.1 hPm
    have e1 : col = Pd * vecCol M xfer roots conj keep positive d lxfer hpc R [Z₀] (fun p => b (sZ p)) := by
      rw [hcol, chartCoeffCol, hv]
      exact chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R hcomm _
    rw [e1, ← Matrix.mul_assoc, hPP]
  -- the closure map cut by `e`, and the closure of the point as a map of the calculus
  set κe := Lw [] e * (star c • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) with hκe
  have hκm : κe ∈ (Kc).maps [Z₀] [] :=
    zeroPairCounit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (star c)
  have hX : (star c • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) * col = κe * col := by
    conv_lhs => rw [← cutLiftCalc_wordLeft_cut M xfer roots conj keep positive d lxfer hpc hper R hee hcolm]
    rw [hκe, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul,
      zeroPairCounit_comm_wordLeft M xfer roots conj keep positive d lxfer hpc R e, Matrix.mul_smul, Matrix.smul_mul]
  have hXm : κe * col ∈ (Kc).maps [] [] :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hee hcolm hκm
  set U₀ := Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) with hU₀
  have hU₀m : U₀ ∈ (Kc).maps [] [Z₀] := zeroPairUnit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e
  have hωκ : K.ω [Z₀] [] κe = star c • (K.ω [] [Z₀] U₀)ᴴ := by
    rw [hκe, Matrix.mul_smul, wordLeft_mul_zeroPairCounit M xfer roots conj keep positive d lxfer hpc R hc.2.2, ← hU₀,
      map_smul, K.adj U₀ hU₀m]
  -- the signed space of the unit is a point
  obtain ⟨t₀, ht₀⟩ := Fintype.card_eq_one_iff.mp (cutSignedCoords_card_nil M xfer roots conj keep positive d lxfer hpc hper R K)
  set w : K.S [Z₀] → ℂ := fun s => ∑ t, K.ω [] [Z₀] U₀ s t with hw
  set σ := signedCol M xfer roots conj keep positive d lxfer hpc hper R K a with hσ
  have hσ' : σ = fun s => ∑ t, K.ω [] [Z₀] col s t := rfl
  have hPσ : K.ω [Z₀] [Z₀] Pd *ᵥ σ = σ := by
    rw [hσ', mulVec_rowSum, ← K.comp _ _ hcolm hPm, hPcol]
  -- the value of the closure of the point
  have hval : c' = star c * (star w ⬝ᵥ σ) := by
    rw [hc6, pqChart_trace_eq_dot, hu, star_smul, smul_dotProduct, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2, hPσ, smul_eq_mul]
  have hent : K.ω [] [] (κe * col) t₀ t₀ = c' := by
    rw [K.comp _ _ hcolm hκm, hωκ, hval, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, hw, hσ']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_eq_single t₀ (fun t ht => absurd (ht₀ t) ht), Fintype.sum_eq_single t₀ (fun t ht => absurd (ht₀ t) ht)]
  have hωX : K.ω [] [] (κe * col) = K.ω [] [] (c' • Lw [] e) := by
    rw [map_smul]
    change _ = c' • K.ω [] [] ((Kc).idm [])
    rw [K.id]
    ext t t'
    rw [ht₀ t, ht₀ t', hent, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hXeq : κe * col = c' • Lw [] e := by
    have hm : κe * col - c' • Lw [] e ∈ (Kc).maps [] [] :=
      Submodule.sub_mem _ hXm (Submodule.smul_mem _ c' (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []))
    exact sub_eq_zero.mp (K.faithful _ hm (by rw [map_sub, hωX, sub_self]))
  rw [hX, hXeq]
  have hu' : u = u' := Subsingleton.elim _ _
  subst hu'
  simp only [wordLeft, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul]
/-- **The closure of the cut piece as a map of the lifts** (Lemma 15.72(ii), *closures are traces*): for a central
projection `e`, the signed image `J` of the domain with the unit of `A` read
as `c J^* ω(u)`, and a chart `Φ` in which the scalar closures of the points are read as traces, if the closure of the
chart of every point of the domain is a scalar on `e`, there is a map `κ` of the lifts from `𝖠₀` to the unit, cut by
`e` a map of the calculus, equal on the points to the closure of their charts, whose reading through `J` is the trace
`tr Φ⁻¹`. -/
theorem cutPieceClosure_exists (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)
    {A : FinSuperStarAlgebra} (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ))
    (hunit : ∃ c : ℂ, c ≠ 0 ∧ A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q')
    (h6 : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      c' = (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace)
    (hscal : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∃ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e) :
    ∃ κ : Matrix (LL k []) (LL k [Z₀]) ℂ,
      Lw [] e * κ ∈ (Kc).maps [Z₀] [] ∧
      (∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
        IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
        ∀ (n n' : Fin k) (u u' : wordL M xfer roots conj keep positive d hpc []),
          (κ * chartCoeffCol M xfer roots conj keep positive d lxfer hpc R a) (n, u) (n', u') =
            SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
              (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) n n') ∧
      ∀ y : Fin A.N → ℂ, ∑ t, ((K.ω [Z₀] [] (Lw [] e * κ) * J) *ᵥ y) t = (Φ.Φ.symm y).trace := by
  obtain ⟨c, -, hu⟩ := hunit
  refine ⟨star c • zeroPairCounit M xfer roots conj keep positive d hpc (k := k),
    zeroPairCounit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (star c), ?_,
    fun y => zeroPairCounit_reading M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 K J c hu Φ y⟩
  intro a ha hpt n n' u u'
  obtain ⟨c', hc'⟩ := hscal a ha hpt
  exact zeroPairCounit_points M xfer roots conj keep positive d lxfer hpc hper R hc K x i j J h1 h2 c hu Φ h6 a ha hpt c'
    hc' n n' u u'

end SymPlGH.Paper.Section15Steps
