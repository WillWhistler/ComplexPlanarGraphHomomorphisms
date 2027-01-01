module

public import SymPlGH.Paper.Section15PiecesChartSignedClosurePoints

/-!
# A normalized closure on the entire signed space
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

open SymPlGH.Algebra.SuperStar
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

set_option maxHeartbeats 1300000 in
/-- The physical closure matrix is given on points by the normalized counit. -/
theorem chart_dual_counit_points (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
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
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace)
    (a : Fin k × (Z₀).L → ℂ) (ha : a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j)
    (hpt : IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a) (c' : ℂ)
    (hc' : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e)
    (n n' : Fin k) (u u' : wordL M xfer roots conj keep positive d hpc []) :
    (((c * star c) • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) *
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
      change ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j) *ᵥ b) (sZ p) = _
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
  set κe := Lw [] e * ((c * star c) • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) with hκe
  have hκm : κe ∈ (Kc).maps [Z₀] [] :=
    zeroPairCounit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (c * star c)
  have hX : ((c * star c) • zeroPairCounit M xfer roots conj keep positive d hpc (k := k)) * col = κe * col := by
    conv_lhs => rw [← cutLiftCalc_wordLeft_cut M xfer roots conj keep positive d lxfer hpc hper R hee hcolm]
    rw [hκe, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul,
      zeroPairCounit_comm_wordLeft M xfer roots conj keep positive d lxfer hpc R e, Matrix.mul_smul, Matrix.smul_mul]
  have hXm : κe * col ∈ (Kc).maps [] [] :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hee hcolm hκm
  set U₀ := Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc) with hU₀
  have hU₀m : U₀ ∈ (Kc).maps [] [Z₀] := zeroPairUnit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e
  have hωκ : K.ω [Z₀] [] κe = (c * star c) • (K.ω [] [Z₀] U₀)ᴴ := by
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
  have hval : c' = (c * star c) * (star w ⬝ᵥ σ) := by
    rw [hc6, pqChart_trace_eq_dot, hu, star_smul, smul_dotProduct, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2, hPσ, smul_eq_mul, mul_assoc]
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

set_option maxHeartbeats 1100000 in
/-- A morphism with the required two readings, physical and signed. -/
theorem chart_dual_closure (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ)
    {A : FinSuperStarAlgebra} (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ))
    {c : ℂ} (hu : A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q')
    (h6 : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (pieceChartN M xfer roots conj keep positive d lxfer hpc R e
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) a) = c' • leftMulR (frobRegAlg R) e →
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace)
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
      ∀ y : Fin A.N → ℂ, ∑ t, ((K.ω [Z₀] [] (Lw [] e * κ) * J) *ᵥ y) t = c * (Φ.Φ.symm y).trace := by
  refine ⟨(c * star c) • zeroPairCounit M xfer roots conj keep positive d hpc (k := k),
    zeroPairCounit_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (c * star c), ?_,
    ?_⟩
  · intro a ha hpt n n' u u'
    obtain ⟨c', hc'⟩ := hscal a ha hpt
    exact chart_dual_counit_points M xfer roots conj keep positive d lxfer hpc hper R hc K x i j J h1 h2 c hu Φ h6 a ha hpt c'
      hc' n n' u u'
  · intro y
    rw [← smul_smul, Matrix.mul_smul, map_smul, Matrix.smul_mul, Matrix.smul_mulVec,
      ← zeroPairCounit_reading M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 K J c hu Φ y, Finset.mul_sum]
    rfl

end SymPlGH.Paper.Section15Steps

