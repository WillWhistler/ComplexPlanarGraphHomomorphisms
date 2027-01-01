module

public import SymPlGH.Paper.Section15T2eFullOfRuns
public import SymPlGH.Paper.Section15T2eRightCloseReadStep
public import SymPlGH.Paper.Section15T2eRightClosePairing
public import SymPlGH.Paper.Section15SameKindRightIndex
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut
public import SymPlGH.Paper.Section15PiecesChartAppendVector
public import SymPlGH.Paper.Section15PiecesChartSignedAppendUnit
public import SymPlGH.Paper.Section15PiecesChartCloseUnitAppend
public import SymPlGH.Paper.Section15PiecesChartDomainTransport
public import SymPlGH.Paper.Section15PiecesChartStringDomainCalc
public import SymPlGH.Paper.Section15PiecesChartInsertUnitPass
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnit
public import SymPlGH.Paper.Section15PiecesChartDomainAppend
public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartStringIdem
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# Lemma 15.75 (T2e): inserting a map before the unit of the last letters

For `T = T₁ T′` at the cut `e`, with `τ` the inverse of the transport along `T₁` from the cut `ẽ = f`:

* `chart_insert_right_tail`: for `b` in the domain of `T₁`, the chart on `eT` of `b` followed by the unit of `T′`
  carried to `e` is `(Ch_{T₁}(b) ⊗ 1) · P_T`;
* `chart_close_pairing_right_tail`: pairing such a chart with a chart on `eT` is pairing `Ch_{T₁}(b)` with the closure
  of the letters of `T′` from the right;
* `chart_right_close_mem`, `chart_right_close_fix`: the contraction of a map of the domain of `T` with the unit of `T′`
  is a map of the domain of `T₁`.

Paper: Lemma 15.75 (T2e), *the rest of a string*.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uvec" => unitVecNil M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dmn" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dw" => fun n : ℕ => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wh" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "insT" => fun b : Matrix (LL k V₁) (LL k []) ℂ =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Dw) (xs ++ ys).length) ((Dw) (xs ++ ys).length) ℂ)) *
    PS (xs ++ ys) * Ot ys xs (Ch f ys (Uv b)) * PS (xs ++ ys)


set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Met" => ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R


set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Krd" => koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par V₁) par₁ Ξ₁ Ξ'

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((PL₀).choose_spec.choose * (PL₀).chooseᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "hfl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RestI" => RestInputs M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "Raw" => fun (n : ℕ) => VC (zw n) (chartPure UN (Su (uF) n))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WLw" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "An" => fun (U : List Obj) => Equiv.cast (congrArg (LL k) (List.append_nil U))

/-! ### The vector of a column, and the unit on the last letters -/

/-- **The vector of the column of a vector is the vector.** -/
theorem chart_mapUnitVec_vecCol (U : List Obj) (w : LL k U → ℂ) : Uv (VC U w) = w := by
  funext p
  have h := chart_append_column M xfer roots conj keep positive d lxfer hpc R U w UN p
  have h1 : Lw U UN = 1 := by
    unfold wordLeft
    rw [leftMulR_unit', Matrix.one_kronecker_one]
  rw [h1, Matrix.one_mulVec] at h
  rw [← h]
  simp only [mapUnitVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ t : Unit, _ = _
  rw [Fintype.sum_unique]

/-- **A column followed by the raw unit of the last letters** is the vector with the unit on its tail. -/
theorem chart_append_raw_tail (xs ys : List (Cs.X pieceSort)) (v : LL k W₁ → ℂ) :
    Uv ((LP (VC W₁ v) ((Raw) ys.length)).submatrix ((Ka) xs ys) id) =
      tailUnitVec M xfer roots conj keep positive d hpc (uF) xs ys v := by
  funext ⟨i, w⟩
  obtain ⟨⟨a, β⟩, rfl⟩ : ∃ ab, (wsplit M xfer roots conj keep positive d hpc xs ys).symm ab = w :=
    ⟨_, Equiv.symm_apply_apply _ w⟩
  refine (chart_append_vector M xfer roots conj keep positive d lxfer hpc R xs ys v ((Raw) ys.length) i a β).trans ?_
  simp only [tailUnitVec, Equiv.apply_symm_apply]
  rw [chart_mapUnitVec_vecCol]
  have hf : (fun j => chartPure UN (Su (uF) ys.length) (j, β)) = Su (uF) ys.length β • UN := by
    funext j
    simp only [chartPure, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hf]
  unfold wordLeft
  rw [leftMulR_smul', leftMulR_unit', Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### Reindexing -/

private theorem sub_symm_mul_sub {A B C : Type} [Fintype A] [Fintype B] (e : B ≃ A) (F : Matrix B B ℂ)
    (X : Matrix A C ℂ) : (F.submatrix e.symm e.symm * X).submatrix e id = F * X.submatrix e id := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Equiv.symm_apply_apply, id]
  exact Fintype.sum_equiv e.symm _ _ (fun a => by simp)

private theorem sub_mul_sub_symm {A B C : Type} [Fintype A] [Fintype B] (e : A ≃ B) (F : Matrix B B ℂ)
    (X : Matrix A C ℂ) : (F.submatrix e e * X).submatrix e.symm id = F * X.submatrix e.symm id := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Equiv.apply_symm_apply, id]
  exact Fintype.sum_equiv e _ _ (fun a => by simp)

private theorem wordL_cons_cast (B : Obj) {U U' : List Obj} (h : U' = U) (x : B.L) (w : WLw U') :
    ((x, cast (congrArg WLw h) w) : WLw (B :: U)) = cast (congrArg WLw (congrArg (B :: ·) h)) ((x, w) : WLw (B :: U')) := by
  subst h
  rfl

/-- The first coordinates of a word followed by the empty word. -/
theorem wordAppend_nil_right_fst : ∀ (U : List Obj) (w : WLw (U ++ [])),
    (wordAppend M xfer roots conj keep positive d hpc U [] w).1 = cast (congrArg WLw (List.append_nil U)) w
  | [], _ => Subsingleton.elim _ _
  | B :: U, (x, w) => by
    change ((x, (wordAppend M xfer roots conj keep positive d hpc U [] w).1) : WLw (B :: U)) = _
    rw [wordAppend_nil_right_fst U w]
    exact wordL_cons_cast M xfer roots conj keep positive d hpc B (List.append_nil U) x w

private theorem liftL_equivCast_apply {X X' : List Obj} (h : X = X') (i : Fin k) (w : WLw X) :
    Equiv.cast (congrArg (LL k) h) ((i, w) : LL k X) = ((i, cast (congrArg WLw h) w) : LL k X') := by
  subst h
  rfl

/-- **The product with the identity of the empty word** is the map itself, reindexed. -/
theorem liftWordProd_one_nil_right (U : List Obj) (F : Matrix (LL k U) (LL k U) ℂ) :
    LP F (1 : Matrix (LL k []) (LL k []) ℂ) = F.submatrix ((An) U) ((An) U) := by
  rw [liftWordProd_one_right]
  ext ⟨i, w⟩ ⟨i', w'⟩
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change F (i, (wordAppend M xfer roots conj keep positive d hpc U [] w).1)
      (i', (wordAppend M xfer roots conj keep positive d hpc U [] w').1) *
    (1 : Matrix (WLw []) (WLw []) ℂ) (wordAppend M xfer roots conj keep positive d hpc U [] w).2
      (wordAppend M xfer roots conj keep positive d hpc U [] w').2 = _
  rw [wordAppend_nil_right_fst, wordAppend_nil_right_fst, liftL_equivCast_apply (h := List.append_nil U),
    liftL_equivCast_apply (h := List.append_nil U)]
  have h1 : (1 : Matrix (WLw []) (WLw []) ℂ) (wordAppend M xfer roots conj keep positive d hpc U [] w).2
      (wordAppend M xfer roots conj keep positive d hpc U [] w').2 = 1 := by
    rw [Subsingleton.elim (wordAppend M xfer roots conj keep positive d hpc U [] w).2
      (wordAppend M xfer roots conj keep positive d hpc U [] w').2, Matrix.one_apply_eq]
  rw [h1, mul_one]

private theorem maps_nil_cast {e : Fin k → ℂ} {X X' : List Obj} (h : X = X') {A : Matrix (LL k X) (LL k []) ℂ}
    (hA : A ∈ (Kc e).maps [] X) : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm id ∈ (Kc e).maps [] X' := by
  subst h
  exact hA

/-! ### Inserting a map before the unit of the last letters -/

/-- **The chart of a map of the domain of `T₁` followed by the unit of `T′` carried to `e`** is the chart of the map,
beside the identity of the letters of `T′`, followed by the pieces of `T`. -/
theorem chart_insert_right_tail (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (hiw : InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ)
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA)
    (hfac : ∀ v : LL k T₁ → ℂ, Ch e (xs ++ ys) (DP e (xs ++ ys).length (chartAppendPairs xs ys p p') *ᵥ v) =
      Ch e (xs ++ ys) v)
    (b : Matrix (LL k W₁) (LL k []) ℂ) (hb : b ∈ (Kc e).maps [] W₁) (hfb : DP e xs.length p * b = b) :
    Ch e (xs ++ ys) (Uv ((LP b (τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p')))).submatrix ((Ka) xs ys) id)) =
      (Ch e xs (Uv b) ⊗ₖ (1 : Matrix ((Dw) ys.length) ((Dw) ys.length) ℂ)).submatrix (numSplit xs ys)
        (numSplit xs ys) * PS (xs ++ ys) := by
  have ht : τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p')) = DP e ys.length p' * (Raw) ys.length :=
    (chart_unit_transport M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc hC hf hF τ xs hch hinv hiw
      ys.length p').trans
      (chart_close_unit_factor M xfer roots conj keep positive d lxfer hpc hper R O hc hC (uF) ys.length p')
  have hDP : LP (DP e xs.length p) (DP e ys.length p') =
      (DP e (xs ++ ys).length (chartAppendPairs xs ys p p')).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm := by
    rw [chart_domain_append_transport M xfer roots conj keep positive d lxfer hpc hper R O hc hC hf hF τ xs ys hch
      hinv hiw p p', chart_domain_transport M xfer roots conj keep positive d lxfer hpc hper R O hc hC hf hF τ xs hch
      hinv hiw ys.length p']
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hQ := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length p'
  have hbR := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hb).2
  have hQL := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hQ).1
  have hmul := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R (DP e xs.length p) b
    (DP e ys.length p') ((Raw) ys.length) hbR hQL
  rw [hfb] at hmul
  rw [ht, hmul, hDP, sub_symm_mul_sub]
  change Ch e (xs ++ ys) ((DP e (xs ++ ys).length (chartAppendPairs xs ys p p') *
    (LP b ((Raw) ys.length)).submatrix ((Ka) xs ys) id) *ᵥ fun p => (frobRegAlg R).unit p.1) = _
  rw [← Matrix.mulVec_mulVec, hfac]
  have hbv := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hb
  calc Ch e (xs ++ ys) ((LP b ((Raw) ys.length)).submatrix ((Ka) xs ys) id *ᵥ fun p => (frobRegAlg R).unit p.1)
      = Ch e (xs ++ ys) (Uv ((LP (VC W₁ (Uv b)) ((Raw) ys.length)).submatrix ((Ka) xs ys) id)) := by
        rw [hbv]; rfl
    _ = _ := by
        rw [chart_append_raw_tail, pieceStringChart_tailUnit M xfer roots conj keep positive d lxfer hpc R
          (chart_insert_unit_pass M xfer roots conj keep positive d lxfer hpc hfl₀)
          (chart_physical_slices_unit M xfer roots conj keep positive d lxfer hpc hfl₀) e xs ys (Uv b)]

/-- **Pairing with a map beside the identity of the last letters** is pairing with the closure of those letters from
the right. -/
theorem chart_close_pairing_right_tail {e : Fin k → ℂ} (xs ys : List (Cs.X pieceSort))
    (Y : Matrix (Fin k × (Dw) xs.length) (Fin k × (Dw) xs.length) ℂ) (v : LL k T₁ → ℂ) :
    (((Y ⊗ₖ (1 : Matrix ((Dw) ys.length) ((Dw) ys.length) ℂ)).submatrix (numSplit xs ys) (numSplit xs ys) *
        PS (xs ++ ys))ᴴ * Ch e (xs ++ ys) v).trace =
      (Yᴴ * closeRightStr (q := q) xs ys (Ch e (xs ++ ys) v)).trace := by
  rw [← stringSplitRight_eq_numSplit]
  change ((oneTensorRight (q := q) xs ys Y * PS (xs ++ ys))ᴴ * Ch e (xs ++ ys) v).trace = _
  rw [← trace_oneTensorRight_closeRight, Matrix.conjTranspose_mul,
    chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R (xs ++ ys), Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc]
  congr 2
  unfold pieceStringChart
  rw [Matrix.mul_assoc _ (PS (xs ++ ys)) (PS (xs ++ ys)),
    chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R (xs ++ ys)]

/-! ### Closing the unit of the last letters -/

private theorem right_close_mem_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    {U V T : List Obj} (h : T = U ++ V) (u : Matrix (LL k V) (LL k []) ℂ) (z : Matrix (LL k T) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] V) (hz : z ∈ (Kc e).maps [] T) :
    LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id ∈
      (Kc e).maps [] (U ++ []) := by
  subst T
  change LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z ∈ _
  have hcW := chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC
  have hu' := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 hu
  have hi := cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e U
  have hm := cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R
    hc.2.1 hc.1 hcW hi hu'
  have he : LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z = LP ((Kc e).idm U) uᴴ * z := by
    change _ = LP (Lw U e) uᴴ * z
    rw [liftWordProd_wordLeft_left M xfer roots conj keep positive d lxfer hpc R U uᴴ
      (cutLiftCalc_map_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hc.1 hu'),
      Matrix.mul_assoc, cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hz]
  rw [he]
  exact cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hz hm

/-- **The contraction of a map of `T` with a map of `T′` from the unit** is a map of `T₁` from the unit. -/
theorem chart_right_close_mem (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    (xs ys : List (Cs.X pieceSort)) (u : Matrix (LL k V₁) (LL k []) ℂ) (z : Matrix (LL k T₁) (LL k []) ℂ)
    (hu : u ∈ (Kc e).maps [] V₁) (hz : z ∈ (Kc e).maps [] T₁) :
    (LP (1 : Matrix (LL k W₁) (LL k W₁) ℂ) uᴴ * z.submatrix ((Ka) xs ys).symm id).submatrix
      ((An) W₁).symm id ∈ (Kc e).maps [] W₁ :=
  maps_nil_cast M xfer roots conj keep positive d lxfer hpc hper R (List.append_nil W₁)
    (right_close_mem_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC (Za xs ys) u z hu hz)

private theorem right_close_fix_cast (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    {U V T : List Obj} (h : T = U ++ V) (A : Matrix (LL k T) (LL k T) ℂ)
    (F : Matrix (LL k U) (LL k U) ℂ) (G : Matrix (LL k V) (LL k V) ℂ)
    (ha : A.submatrix (Equiv.cast (congrArg (LL k) h)).symm (Equiv.cast (congrArg (LL k) h)).symm = LP F G)
    (hF : F ∈ (Kc e).maps U U) (hi : F * F = F)
    (u : Matrix (LL k V) (LL k []) ℂ) (hu : u ∈ (Kc e).maps [] V)
    (z : Matrix (LL k T) (LL k []) ℂ) (hfz : A * z = z) :
    LP F (1 : Matrix (LL k []) (LL k []) ℂ) *
        (LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id) =
      LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id := by
  subst T
  change A = LP F G at ha
  change LP F (1 : Matrix (LL k []) (LL k []) ℂ) * (LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z) =
    LP (1 : Matrix (LL k U) (LL k U) ℂ) uᴴ * z
  rw [ha] at hfz
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hu' := cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 hu
  have hfr := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hF).2
  have hul := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hu').1
  have hfirst : LP F (1 : Matrix (LL k V) (LL k V) ℂ) * z = z := by
    have hmul := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
      F F (1 : Matrix (LL k V) (LL k V) ℂ) G hfr (fun _ => by rw [Matrix.one_mul, Matrix.mul_one])
    rw [hi, Matrix.one_mul] at hmul
    have hh := congrArg (fun B => B * z) hmul
    simp only at hh
    rw [Matrix.mul_assoc, hfz] at hh
    exact hh.symm
  have h1 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    F (1 : Matrix (LL k U) (LL k U) ℂ) (1 : Matrix (LL k []) (LL k []) ℂ) uᴴ
    (fun _ => by rw [Matrix.one_mul, Matrix.mul_one]) (fun _ => by rw [Matrix.one_mul, Matrix.mul_one])
  have h2 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (1 : Matrix (LL k U) (LL k U) ℂ) F uᴴ (1 : Matrix (LL k V) (LL k V) ℂ) hfr hul
  rw [Matrix.mul_one, Matrix.one_mul] at h1 h2
  rw [← Matrix.mul_assoc, ← h1, h2, Matrix.mul_assoc, hfirst]

/-- **The contraction of a map of the domain of `T` with a map of `T′` from the unit** lies in the domain of `T₁`. -/
theorem chart_right_close_fix (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e)
    (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (u : Matrix (LL k V₁) (LL k []) ℂ) (hu : u ∈ (Kc e).maps [] V₁)
    (z : Matrix (LL k T₁) (LL k []) ℂ) (hfz : DP e (xs ++ ys).length pT * z = z) :
    DP e xs.length p * (LP (1 : Matrix (LL k W₁) (LL k W₁) ℂ) uᴴ * z.submatrix ((Ka) xs ys).symm id).submatrix
      ((An) W₁).symm id =
      (LP (1 : Matrix (LL k W₁) (LL k W₁) ℂ) uᴴ * z.submatrix ((Ka) xs ys).symm id).submatrix ((An) W₁).symm id := by
  rw [← sub_mul_sub_symm, ← liftWordProd_one_nil_right M xfer roots conj keep positive d lxfer hpc R,
    right_close_fix_cast M xfer roots conj keep positive d lxfer hpc hper R O hc hC (Za xs ys) _ _ _ happ
      (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs.length p) hP
      u hu z hfz]

end SymPlGH.Paper.Section15Steps
