module

public import SymPlGH.Paper.Section15PiecesChartDualReadingLetter
public import SymPlGH.Paper.Section15PiecesChartSignedPointMul
public import SymPlGH.Paper.Section15PiecesChartOnGram
public import SymPlGH.Paper.Section15PiecesChartDomainSum
public import SymPlGH.Paper.Section15PiecesChartCanonical
public import SymPlGH.Paper.Section15PiecesChartSignedClosurePoints
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol
public import SymPlGH.Paper.Section15PiecesChartCutInput
public import SymPlGH.Paper.Section15ChartDomainCalc
public import SymPlGH.Paper.Section15PiecesChartDualLetterAlgebra

/-!
# The matrix of a projection of the cut piece is a projection (Lemma 15.72(ii))

At a central projection `e` of `𝒩` in `𝒞`, for the piece of a label `x` and the one pair `(i, j)` of numbered summands
between which the cut piece lies, in signed coordinates `K` at `e` with the signed reading `(Sg, Φ, J, c)` of the
algebra `𝖠` of Lemma 15.71 (the unit of `Sg` is `c` times the reading of the unit of `𝖠₀`):

* `letter_reading_mul_of_unitJ`: the scaled reading `c Φ⁻¹ J^*` is multiplicative on the signed image of `𝖠`, once the
  reading of the unit is idempotent after `J^*`;
* `chartN_domainProj_of_unique`: the chart does not see the projection onto `𝖠` (the other pairs of summands do not
  act on the cut piece);
* `signedCol_mul_domain`: for maps `a`, `b` of the lifts from the unit into `𝖠`, the reading of the product of the two
  columns is, after `J^*`, the reading of the projection onto `𝖠` of the chart product `a b`;
* `signed_matrix_idem_of_chart_idem`: **if `ch(a)` is a projection, its matrix `c Φ⁻¹(J^* ω(a))` is a projection**.

Paper: Lemma 15.72(ii); Lemma 15.71.
-/

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder
open SymPlGH.Algebra.SuperStar

section Algebra

variable {X XX : Type} [Fintype X] [DecidableEq X] [Fintype XX]
    {p q : ℕ} (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix X (Fin Sg.N) ℂ)

/-- **The scaled reading is multiplicative on the signed image**, with the unit condition read after `J^*`: if
`J^* J = 1`, `J J^* = Q`, `J u_Sg = c u`, `J^*(u u) = J^* u` for the product `mulBy m sp`, and the product of `Sg` is a
nonzero multiple of `J^* mulBy m sp (J ·) (J ·)`, then `Ξ = c Φ⁻¹ J^*` carries `mulBy m sp x y` to `Ξ x Ξ y` on the
range of `Q`. -/
theorem letter_reading_mul_of_unitJ {Q : Matrix X X ℂ} {m : Matrix X XX ℂ} {sp : XX ≃ X × X}
    {u : X → ℂ} {c : ℂ} (hJ1 : Jᴴ * J = 1) (hJ2 : J * Jᴴ = Q)
    (hc : c ≠ 0) (hu : J *ᵥ Sg.u = c • u) (hcolJ : Jᴴ *ᵥ mulBy m sp u u = Jᴴ *ᵥ u)
    (hmul : ∃ d : ℂ, d ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ,
      Sg.mul y y' = d • (Jᴴ *ᵥ mulBy m sp (J *ᵥ y) (J *ᵥ y'))) :
    ∀ x ∈ LinearMap.range (Matrix.toLin' Q), ∀ y ∈ LinearMap.range (Matrix.toLin' Q),
      c • Φ.Φ.symm (Jᴴ *ᵥ mulBy m sp x y) = (c • Φ.Φ.symm (Jᴴ *ᵥ x)) * (c • Φ.Φ.symm (Jᴴ *ᵥ y)) := by
  have hin (y) : J *ᵥ y ∈ LinearMap.range (Matrix.toLin' Q) := by
    refine ⟨J *ᵥ y, ?_⟩
    change Q *ᵥ (J *ᵥ y) = J *ᵥ y
    rw [← hJ2, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec y Jᴴ J, hJ1, Matrix.one_mulVec]
  have hproj (x) (hx : x ∈ LinearMap.range (Matrix.toLin' Q)) : J *ᵥ (Jᴴ *ᵥ x) = x := by
    obtain ⟨z, rfl⟩ := hx
    change J *ᵥ (Jᴴ *ᵥ (Q *ᵥ z)) = Q *ᵥ z
    rw [← hJ2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc J, ← Matrix.mul_assoc Jᴴ J, hJ1, Matrix.one_mul]
  have hJu : c • (Jᴴ *ᵥ u) = Sg.u := by
    rw [← Matrix.mulVec_smul, ← hu, Matrix.mulVec_mulVec, hJ1, Matrix.one_mulVec]
  have hone : c • Φ.Φ.symm (Jᴴ *ᵥ u) = 1 := by
    rw [← map_smul, hJu, ← Φ.one, LinearEquiv.symm_apply_apply]
  obtain ⟨d, _, hd⟩ := hmul
  have hprod (x) (hx : x ∈ LinearMap.range (Matrix.toLin' Q))
      (y) (hy : y ∈ LinearMap.range (Matrix.toLin' Q)) :
      (c • Φ.Φ.symm (Jᴴ *ᵥ x)) * (c • Φ.Φ.symm (Jᴴ *ᵥ y)) =
        (c * d) • (c • Φ.Φ.symm (Jᴴ *ᵥ mulBy m sp x y)) := by
    have h : Φ.Φ.symm (Jᴴ *ᵥ x) * Φ.Φ.symm (Jᴴ *ᵥ y) =
        d • Φ.Φ.symm (Jᴴ *ᵥ mulBy m sp x y) := by
      apply Φ.Φ.injective
      rw [← Φ.mul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, hd, hproj x hx, hproj y hy]
    rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul, smul_smul, mul_right_comm c c d]
  have hmem : u ∈ LinearMap.range (Matrix.toLin' Q) := by
    have h := Submodule.smul_mem _ c⁻¹ (hin Sg.u)
    rwa [hu, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hid := hprod u hmem u hmem
  rw [hcolJ, hone, Matrix.one_mul] at hid
  intro x hx y hy
  rw [hprod x hx y hy]
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    (congrArg (fun A => A * (c • Φ.Φ.symm (Jᴴ *ᵥ mulBy m sp x y))) hid)

end Algebra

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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DV" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RLaws" => ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Spm" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UV" => fun u e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su u n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => (PL₀).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "ml₀" => (PL₀).choose_spec.choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((ml₀) * (U₀)ᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PU" => zeroPairUnitCol M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SM" => strProdMat M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "ChN" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dom" => chartDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "col" => chartCoeffCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Prd" => liftChartProduct (frobRegAlg R) (frobRefPass R (bc Z₀)) μ₀

variable (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e) (x : Cs.X pieceSort)
  (i j : Cs.X centreSortJ)

set_option maxHeartbeats 1600000 in
include hc hC in
/-- **The chart does not see the projection onto `𝖠`**: when `(i, j)` is the only pair of numbered summands with an
operator of the cut piece in the range of the chart, `ch(P_{ij} v) = ch(v)` for every coefficient `v`. -/
theorem chartN_domainProj_of_unique
    (huniq : ∀ i' j' : Cs.X centreSortJ, (∃ a ∈ Dom e i' j', ChN e (GG x) a ≠ 0) → i' = i ∧ j' = j)
    (v : Fin k × (Z₀).L → ℂ) : ChN e (GG x) (Qd e i j *ᵥ v) = ChN e (GG x) v := by
  have he := chart_cut_agree M xfer roots conj keep positive d lxfer hpc R hC
  have hon : ∀ i' j', ChN e (GG x) (Qd e i' j' *ᵥ v) =
      pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x (Qd e i' j' *ᵥ v) := fun i' j' =>
    pieceChartOn_eq_whole M xfer roots conj keep positive d lxfer hpc R x hc he i' j' ⟨_, ⟨v, rfl⟩⟩
  have hsum : liftLeft M xfer roots conj keep positive d lxfer hpc R (Z₀) e = ∑ i, ∑ j, Qd e i j :=
    (chartDomainProj_sum_pairs M xfer roots conj keep positive d lxfer hpc R e).symm
  rw [pieceChartN_eq_whole_left M xfer roots conj keep positive d lxfer hpc R x hc he v, hsum]
  simp only [Matrix.sum_mulVec, map_sum]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j, ← hon]
  · intro j' _ hj'
    rw [← hon]
    by_contra h0
    exact hj' (huniq i j' ⟨_, ⟨v, rfl⟩, h0⟩).2
  · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [← hon]
    by_contra h0
    exact hi' (huniq i' j' ⟨_, ⟨v, rfl⟩, h0⟩).1
  · intro h; exact absurd (Finset.mem_univ i) h

set_option maxHeartbeats 1600000 in
include hc hC in
/-- **The reading of a product of two maps of the lifts from the unit into `𝖠`**: for points `a`, `b` of the calculus at
`e`, after `J^*` (with `J J^* = ω(P̃)`, `J^* J = 1`) the reading of the product of the two columns by the product of
`𝖠₀` is the reading of `P_{ij}(a b)`. -/
theorem signedCol_mul_domain (ω : CutSignedCoords (Kc e)) {N : Type} [Fintype N] [DecidableEq N] (J : Matrix (ω.S [Z₀]) N ℂ)
    (hJ1 : Jᴴ * J = 1)
    (hJ2 : J * Jᴴ = ω.ω [Z₀] [Z₀] ((Qd e i j).submatrix (sZ) (sZ)))
    {a b : Fin k × (Z₀).L → ℂ} (ha : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a)
    (hb : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e b) :
    Jᴴ *ᵥ mulBy (ω.ω [Z₀, Z₀] [Z₀] (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc))) (ω.split [Z₀] [Z₀])
        (signedCol M xfer roots conj keep positive d lxfer hpc hper R ω a)
        (signedCol M xfer roots conj keep positive d lxfer hpc hper R ω b) =
      Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R ω (Qd e i j *ᵥ Prd a b) := by
  have hee := hc.2.1
  have hcen := hc.1
  have hact := wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hC
  have hpr := chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R
    (PL₀).choose_spec.choose_spec.1 (PL₀).choose_spec.choose_spec.2 e 1
  have hm : Spm e μ₀ 1 = Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc) := by
    unfold strProdMap
    rw [chart_dual_mul_single]
    rfl
  have hμ : Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc) ∈ (Kc e).maps [Z₀, Z₀] [Z₀] := by
    rw [← hm]; exact hpr
  have hP := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hX : HMul.hMul (α := Matrix (LL k [Z₀]) (LL k [Z₀, Z₀]) ℂ)
        (β := Matrix (LL k [Z₀, Z₀]) (LL k []) ℂ) (γ := Matrix (LL k [Z₀]) (LL k []) ℂ)
        (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc))
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (col a) (col b)) ∈ (Kc e).maps [] [Z₀] :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hee
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hee hcen hact ha hb) hμ
  have hmc : mulBy (ω.ω [Z₀, Z₀] [Z₀] (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      zeroPairMulWord M xfer roots conj keep positive d hpc))) (ω.split [Z₀] [Z₀])
      (stringColOf (ω.ω [] [Z₀] (col a))) (stringColOf (ω.ω [] [Z₀] (col b))) =
      stringColOf (ω.ω [] [Z₀] (HMul.hMul (α := Matrix (LL k [Z₀]) (LL k [Z₀, Z₀]) ℂ)
        (β := Matrix (LL k [Z₀, Z₀]) (LL k []) ℂ) (γ := Matrix (LL k [Z₀]) (LL k []) ℂ)
        (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc))
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (col a) (col b)))) :=
    omega_mul_cols M xfer roots conj keep positive d lxfer hpc hper R e ω hee hcen hact hμ ha hb
  have hcol := chartCoeffCol_liftChartProduct M xfer roots conj keep positive d lxfer hpc hper R ha b
  -- `P̃ (L_e ⊗ 1) = P̃`
  have hPL : (Qd e i j).submatrix (sZ) (sZ) * Lf [Z₀] e = (Qd e i j).submatrix (sZ) (sZ) := by
    rw [cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hP e,
      cutLiftCalc_wordLeft_cut M xfer roots conj keep positive d lxfer hpc hper R hee hP]
  -- the column of `P v` is `P̃` times the column of `v`
  have hPcol : ∀ v : Fin k × (Z₀).L → ℂ, col (Qd e i j *ᵥ v) = (Qd e i j).submatrix (sZ) (sZ) * col v := by
    intro v
    have hv : (fun p => (Qd e i j *ᵥ v) (sZ p)) = (Qd e i j).submatrix (sZ) (sZ) *ᵥ (fun p => v (sZ p)) := by
      funext p
      rw [Matrix.submatrix_mulVec_equiv]
      simp only [Function.comp_apply]
      rfl
    have h1 : col (Qd e i j *ᵥ v) = DV [Z₀] ((Qd e i j).submatrix (sZ) (sZ) *ᵥ (fun p => v (sZ p))) := by
      unfold chartCoeffCol
      rw [hv]
    rw [h1, chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R
      (cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hP)]
    rfl
  have hJQ : Jᴴ * ω.ω [Z₀] [Z₀] ((Qd e i j).submatrix (sZ) (sZ)) = Jᴴ := by
    rw [← hJ2, ← Matrix.mul_assoc, hJ1, Matrix.one_mul]
  have hPX : (Qd e i j).submatrix (sZ) (sZ) * HMul.hMul (α := Matrix (LL k [Z₀]) (LL k [Z₀, Z₀]) ℂ)
        (β := Matrix (LL k [Z₀, Z₀]) (LL k []) ℂ) (γ := Matrix (LL k [Z₀]) (LL k []) ℂ)
        (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc))
        (liftWordProd M xfer roots conj keep positive d lxfer hpc R (col a) (col b)) =
      (Qd e i j).submatrix (sZ) (sZ) * col (Prd a b) := by
    rw [hcol, Matrix.mul_assoc (Lf [Z₀] e), ← Matrix.mul_assoc ((Qd e i j).submatrix (sZ) (sZ)) (Lf [Z₀] e), hPL]
    rfl
  change Jᴴ *ᵥ mulBy _ _ (stringColOf (ω.ω [] [Z₀] (col a))) (stringColOf (ω.ω [] [Z₀] (col b))) =
    Jᴴ *ᵥ stringColOf (ω.ω [] [Z₀] (col (Qd e i j *ᵥ Prd a b)))
  rw [hmc, hPcol, ← hPX, ω.comp _ _ hX hP, stringColOf_mul, Matrix.mulVec_mulVec, hJQ]

include hper in
/-- **The column of `P_{ij} v`** is `P̃` times the column of `v`, `P̃` the projection read on the lift of `[𝖠₀]`. -/
theorem chartCoeffCol_domainProj (hcen : RegAlgCentral (frobRegAlg R) e) (v : Fin k × (Z₀).L → ℂ) :
    col (Qd e i j *ᵥ v) = (Qd e i j).submatrix (sZ) (sZ) * col v := by
  have hP := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hv : (fun p => (Qd e i j *ᵥ v) (sZ p)) = (Qd e i j).submatrix (sZ) (sZ) *ᵥ (fun p => v (sZ p)) := by
    funext p
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_apply]
    rfl
  have h1 : col (Qd e i j *ᵥ v) = DV [Z₀] ((Qd e i j).submatrix (sZ) (sZ) *ᵥ (fun p => v (sZ p))) := by
    unfold chartCoeffCol
    rw [hv]
  rw [h1, chart_vecCol_mulVec M xfer roots conj keep positive d lxfer hpc R
    (cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hcen hP)]
  rfl

set_option maxHeartbeats 1600000 in
include hc hC in
/-- **If `ch(a)` is a projection, the matrix of `a` is a projection** (Lemma 15.72(ii)): at `e` in `𝒞`, for the only pair
`(i, j)` of numbered summands acting on the cut piece (with the chart injective on `𝖠 = Dom e i j`, the domain
projection idempotent, and `ch` carrying the projected unit to the identity `eG` of the cut piece), in signed coordinates
`ω` at `e` with the signed reading `(Sg, Φ, J, c)` of `𝖠`, for every map `a` of the lifts from the unit into `𝖠`,
`ch(a)² = ch(a)` implies `m(a)² = m(a)` for the matrix `m(a) = c Φ⁻¹(J^* ω(a))`. -/
theorem signed_matrix_idem_of_chart_idem (ω : CutSignedCoords (Kc e))
    (huniq : ∀ i' j' : Cs.X centreSortJ, (∃ a ∈ Dom e i' j', ChN e (GG x) a ≠ 0) → i' = i ∧ j' = j)
    (hinj : Set.InjOn (ChN e (GG x)) (Dom e i j))
    (hPid : Qd e i j * Qd e i j = Qd e i j)
    (hunit : ChN e (GG x) (chartClosePoint M xfer roots conj keep positive d lxfer hpc R e i j) =
      leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x))
    {p q : ℕ} (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (ω.S [Z₀]) (Fin Sg.N) ℂ)
    (hJ1 : Jᴴ * J = 1)
    (hJ2 : J * Jᴴ = ω.ω [Z₀] [Z₀] ((Qd e i j).submatrix (sZ) (sZ)))
    (hmul : ∃ cm : ℂ, cm ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = cm • (Jᴴ *ᵥ (ω.ω [Z₀, Z₀] [Z₀]
      (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
      fun s => (J *ᵥ y) (ω.split [Z₀] [Z₀] s).1 * (J *ᵥ y') (ω.split [Z₀] [Z₀] s).2)))
    {c : ℂ} (hc0 : c ≠ 0)
    (hu : Sg.u = c • (Jᴴ *ᵥ fun s => ∑ t, ω.ω [] [Z₀]
      (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t))
    {a : Fin k × (Z₀).L → ℂ} (ha : a ∈ Dom e i j)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a)
    (hid : ChN e (GG x) a * ChN e (GG x) a = ChN e (GG x) a) :
    (c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R ω a)) *
        (c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R ω a)) =
      c • Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R ω a) := by
  have hcan := pieceChartN_canonical M xfer roots conj keep positive d lxfer hpc R hc hC x
  have hP := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  -- a projection of the cut piece of this form is carried to itself by the reading of the product
  have key : ∀ v ∈ Dom e i j, IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e v →
      ChN e (GG x) v * ChN e (GG x) v = ChN e (GG x) v →
      Jᴴ *ᵥ mulBy (ω.ω [Z₀, Z₀] [Z₀] (Lf [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          zeroPairMulWord M xfer roots conj keep positive d hpc))) (ω.split [Z₀] [Z₀])
        (signedCol M xfer roots conj keep positive d lxfer hpc hper R ω v)
        (signedCol M xfer roots conj keep positive d lxfer hpc hper R ω v) =
      Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R ω v := by
    intro v hv hvp hvid
    rw [signedCol_mul_domain M xfer roots conj keep positive d lxfer hpc hper R O hc hC i j ω J hJ1 hJ2 hvp hvp]
    have h2 : ChN e (GG x) (Prd v v) = ChN e (GG x) v * ChN e (GG x) v := (hcan.2.1 v v).symm
    have hPv : Qd e i j *ᵥ Prd v v = v := hinj ⟨Prd v v, rfl⟩ hv (by
      change ChN e (GG x) (Qd e i j *ᵥ Prd v v) = _
      rw [chartN_domainProj_of_unique M xfer roots conj keep positive d lxfer hpc R O hc hC x i j huniq, h2, hvid])
    rw [hPv]
  -- the readings of the maps into `𝖠` lie in the signed image
  have hrange : ∀ v ∈ Dom e i j, IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e v →
      signedCol M xfer roots conj keep positive d lxfer hpc hper R ω v ∈
        LinearMap.range (Matrix.toLin' (ω.ω [Z₀] [Z₀] ((Qd e i j).submatrix (sZ) (sZ)))) := by
    rintro v ⟨w, rfl⟩ hvp
    refine omega_col_mem_range ω hP hvp ?_
    rw [← chartCoeffCol_domainProj M xfer roots conj keep positive d lxfer hpc hper R i j hc.1]
    congr 1
    change Qd e i j *ᵥ (Qd e i j *ᵥ w) = Qd e i j *ᵥ w
    rw [Matrix.mulVec_mulVec, hPid]
  obtain ⟨hPt, hPtc, -, hPtv⟩ := chart_close_point M xfer roots conj keep positive d lxfer hpc hper R O hc hC ω i j
  have hJu := chart_dual_unit J hJ2 hu hPtv
  have hcolJ := key _ hPt hPtc (by rw [hunit]; exact leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x)
  have hΞ := letter_reading_mul_of_unitJ Sg Φ J hJ1 hJ2 hc0 hJu hcolJ hmul
  rw [← hΞ _ (hrange a ha hpt) _ (hrange a ha hpt), key a ha hpt hid]

end SymPlGH.Paper.Section15Steps
