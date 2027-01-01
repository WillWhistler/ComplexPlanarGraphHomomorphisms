module

public import SymPlGH.Paper.Section15PiecesChartInsertAlong
public import SymPlGH.Paper.Section15PiecesChartPhysicalRep
public import SymPlGH.Paper.Section15Lemma1575StringProductMap
public import SymPlGH.Paper.Section15PiecesChartMulLift
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut
public import SymPlGH.Paper.Section15PiecesT3_1572CellBridge
public import SymPlGH.Paper.Section15PiecesChartStringRight
public import SymPlGH.Paper.Section15PiecesChartStringDomainCalc
public import SymPlGH.Paper.Section15PiecesT3_1572ArcLift
public import SymPlGH.Paper.Section15PiecesChartStringRangeCut
public import SymPlGH.Paper.Section15PiecesDual1572
public import SymPlGH.Paper.Section15Lemma1575ReadingAssembly
public import SymPlGH.Paper.Section15CutsActionsAlike

/-!
# Lemma 15.76 ((T3) insertion): the chart of a product across a system of labelled arcs

For strings `M₁` and `M₂` of pieces, a map `h₁` of the calculus at the cut `e` from the unit into the word of `M₁`
and a map `g` at `e` into the word of `M₂` whose transport along `M₁` is `b` at the cut `ẽ` reached after `M₁`, the
operator `(ch_e(h₁) ⊗ 1)(1_{M₁} ⊗_𝒩 ch_ẽ(b))` is the chart at `e` of a map of the calculus at `e` from the unit into
the word of `M₁ M₂`: the product, in the algebra of the string, of `h₁ ⊗_𝒩 u₂` and `u₁ ⊗_𝒩 g`.

Paper: Lemma 15.76, the proof; Lemma 15.75 (T2d), (T2e).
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
open SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "OT" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "QA" => qAfter M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
  (zeroAlgPairBundle M xfer roots conj keep positive d hpc)

/-! ### The operators of the algebra of a string -/

/-- `L_e ⊗ 1` on `𝒩 ⊗ (Vᵛ V)^(A B)` is `L_e ⊗ 1` on `𝒩 ⊗ (Vᵛ V)^A` placed in front of `B`. -/
theorem arcProduct_leftMul_placeHead (A B : List (Cs.X pieceSort)) (z : Fin k → ℂ) :
    (LA z ⊗ₖ (1 : Matrix ((Tn) (A ++ B).length) ((Tn) (A ++ B).length) ℂ)) =
      placeHead (cP) A A B (LA z ⊗ₖ (1 : Matrix ((Tn) A.length) ((Tn) A.length) ℂ)) := by
  rw [kron_one_numSplit A B]
  rfl

/-- `1_A ⊗_𝒩 X` is multiplicative. -/
theorem arcProduct_qAfter_mul {ι : Type} (A B : List ι) (X Y : Matrix (Fin k × (Tn) B.length) (Fin k × (Tn) B.length) ℂ) :
    QA B A X * QA B A Y = QA B A (X * Y) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  rw [qAfter_eq_passOver, qAfter_eq_passOver, qAfter_eq_passOver, Matrix.submatrix_mul_equiv,
    passOver_mul (numPassString_unitary hc A).2]

/-- **The chart of a vector whose column is a map of the calculus commutes with the left actions**: the vector has
equal actions, and the uncut chart carries the right action to the right multiplication. -/
theorem chart_leftLinear_of_calc {e f : Fin k → ℂ} (hf : Cp f) (he : regAlgProd (frobRegAlg R) e e = e)
    (xs : List (Cs.X pieceSort)) {v : LL k (zw xs.length) → ℂ}
    (hv : vc (zw xs.length) v ∈ (Kc e).maps [] (zw xs.length)) (z : Fin k → ℂ) :
    (LA z ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * Ch f xs v =
      Ch f xs v * (LA z ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) := by
  have hra := (cutLiftCalc_unit_actions M xfer roots conj keep positive d lxfer hpc hper R he hv).1 z
  have hL := passLeft_of_passMul (frobRegAlg R) _
    (frobRefPass_productLaw R (stringCarrier M xfer roots conj keep positive d lxfer hpc xs.length))
  have hU := frobRefPass_unit R (stringCarrier M xfer roots conj keep positive d lxfer hpc xs.length)
  have hUC : (LA z ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * UC xs.length v =
      UC xs.length v * (LA z ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) := by
    unfold stringChartU
    rw [← liftChart_left _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU _ z v,
      ← liftChart_right _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU
        (wordNumPass M xfer roots conj keep positive d lxfer hpc R xs.length) _
        (chart_string_natural M xfer roots conj keep positive d lxfer hpc R xs.length) z v]
    exact congrArg _ hra.symm
  have hPS := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs z
  have hLf : (LA z ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) *
      (LA f ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) =
      (LA f ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) *
        (LA z ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central hf.1]
  rw [chart_string_eq_uncut]
  exact (Commute.mul_right hLf (Commute.mul_right (Commute.mul_right hPS.symm hUC) hPS.symm)).eq

/-- **A chart at a cut absorbs the identity of the algebra of the string** from the right. -/
theorem chart_mul_cutString {e : Fin k → ℂ} (hc : Cp e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
      (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (xs : List (Cs.X pieceSort)) (v : LL k (zw xs.length) → ℂ) :
    Ch e xs v * ((LA e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * PS xs) = Ch e xs v := by
  have hPS := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e
  have hUC := chart_uncut_comm_e M xfer roots conj keep positive d lxfer hpc R hc he xs.length v
  have hLL := chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc xs
  have hPP := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs
  rw [chart_string_eq_uncut]
  set L := LA e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)
  have h1 : PS xs * (L * PS xs) = L * PS xs := by rw [← Matrix.mul_assoc, hPS, Matrix.mul_assoc, hPP]
  calc L * (PS xs * UC xs.length v * PS xs) * (L * PS xs)
      = L * (PS xs * (UC xs.length v * (PS xs * (L * PS xs)))) := by simp only [Matrix.mul_assoc]
    _ = L * (PS xs * (L * (UC xs.length v * PS xs))) := by
        rw [h1, ← Matrix.mul_assoc (UC xs.length v) L, ← hUC, Matrix.mul_assoc]
    _ = L * (L * (PS xs * (UC xs.length v * PS xs))) := by
        rw [← Matrix.mul_assoc (PS xs) L, hPS, Matrix.mul_assoc]
    _ = L * (PS xs * UC xs.length v * PS xs) := by
        rw [← Matrix.mul_assoc L L, hLL]; simp only [Matrix.mul_assoc]

/-- **The product of `ch(h₁) ⊗ 1` and the chart `(L_e ⊗ 1) T (1_{M₁} ⊗_𝒩 C₂) T`** of `u₁ ⊗_𝒩 g` is
`(ch(h₁) ⊗ 1)(1_{M₁} ⊗_𝒩 C₂)`, for a right-linear `C₁` on `M₁` absorbing `T₁` and the cut, and a left-linear `C₂`
on `M₂` absorbing `T₂` on both sides; `T`, `T₁`, `T₂` the strings of pieces of `M₁ M₂`, `M₁`, `M₂`. -/
theorem chart_product_assemble (M₁ M₂ : List (Cs.X pieceSort)) (e : Fin k → ℂ)
    (C₁ : Matrix (Fin k × (Tn) M₁.length) (Fin k × (Tn) M₁.length) ℂ)
    (C₂ : Matrix (Fin k × (Tn) M₂.length) (Fin k × (Tn) M₂.length) ℂ)
    (h1P : C₁ * PS M₁ = C₁) (h1e : C₁ * (LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) = C₁)
    (h1R : ∀ z, C₁ * Nr M₁.length z = Nr M₁.length z * C₁)
    (h2P : PS M₂ * C₂ = C₂) (h2P' : C₂ * PS M₂ = C₂)
    (h2L : ∀ z, (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * C₂ =
      C₂ * (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ))) :
    (placeHead (cP) M₁ M₁ M₂ C₁ * PS (M₁ ++ M₂)) *
        ((LA e ⊗ₖ (1 : Matrix ((Tn) (M₁ ++ M₂).length) ((Tn) (M₁ ++ M₂).length) ℂ)) * PS (M₁ ++ M₂) *
          OT M₂ M₁ C₂ * PS (M₁ ++ M₂)) =
      placeHead (cP) M₁ M₁ M₂ C₁ * OT M₂ M₁ C₂ := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set T := PS (M₁ ++ M₂)
  set H := placeHead (cP) M₁ M₁ M₂ C₁
  set Q2 := QA M₂ M₁ (PS M₂)
  set H1 := placeHead (cP) M₁ M₁ M₂ (PS M₁)
  rw [oneTensorStr_eq_qAfter M xfer roots conj keep positive d lxfer hpc R M₂ M₁ C₂]
  set X := QA M₂ M₁ C₂
  set L := LA e ⊗ₖ (1 : Matrix ((Tn) (M₁ ++ M₂).length) ((Tn) (M₁ ++ M₂).length) ℂ)
  have hT : T = Q2 * H1 := pieceString_append_after M xfer roots conj keep positive d lxfer hpc R M₁ M₂
  have hTL : T * L = L * T := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (M₁ ++ M₂) e
  have hTT : T * T = T := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R (M₁ ++ M₂)
  have hHL : H * L = H := by
    change H * (LA e ⊗ₖ (1 : Matrix ((Tn) (M₁ ++ M₂).length) ((Tn) (M₁ ++ M₂).length) ℂ)) = H
    rw [arcProduct_leftMul_placeHead]
    exact (placeBetween_mul hc.2 [] M₁ M₁ M₁ M₂ C₁ _).trans (by rw [h1e]; rfl)
  have hHQ : H * Q2 = Q2 * H :=
    (qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂
      (rightLinStr_of_numRight M xfer roots conj keep positive d lxfer hpc R h1R)
      (fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R M₂ z).symm)).symm
  have hHH1 : H * H1 = H := (placeBetween_mul hc.2 [] M₁ M₁ M₁ M₂ C₁ _).trans (by rw [h1P]; rfl)
  have hQX : Q2 * X = X := by
    rw [arcProduct_qAfter_mul M xfer roots conj keep positive d lxfer hpc R M₁ M₂, h2P]
  have hXQ : X * Q2 = X := by
    rw [arcProduct_qAfter_mul M xfer roots conj keep positive d lxfer hpc R M₁ M₂, h2P']
  have hXH1 : X * H1 = H1 * X := by
    exact qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂
      (pieceString_rightLinStr M xfer roots conj keep positive d lxfer hpc R M₁) h2L
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T L, hTL]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H L, hHL, ← Matrix.mul_assoc T T, hTT, hT]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H Q2, hHQ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H H1, hHH1, ← Matrix.mul_assoc X Q2, hXQ, hXH1, ← Matrix.mul_assoc H H1, hHH1,
    ← Matrix.mul_assoc, ← hHQ, Matrix.mul_assoc, hQX]


/-! ### The vectors `h₁ ⊗_𝒩 u₂` and `u₁ ⊗_𝒩 g` -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZC" => zwCast M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

/-- The coordinates of the word of `A B`, cast to the concatenation of the words and split, are the split
coordinates. -/
theorem arcProduct_wordAppend_cast (B : List (Cs.X pieceSort)) : ∀ (A : List (Cs.X pieceSort)) (w : WL (zw (A ++ B).length)),
    wordAppend M xfer roots conj keep positive d hpc (zw A.length) (zw B.length)
        (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w) =
      wsplit M xfer roots conj keep positive d hpc A B w
  | [], w => rfl
  | y :: A, ⟨l, w⟩ => by
    rw [wordAppend_cast_cons M xfer roots conj keep positive d lxfer hpc B A y l w,
      arcProduct_wordAppend_cast B A w]
    rfl

/-- The weight of the unit on the first letters of the word of `A B` is the unit on the word of `A`. -/
theorem arcProduct_gapWeightI {ι : Type} (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (B : List ι) : ∀ (A : List ι) (w : WL (zw (A ++ B).length)),
    gapWeightI M xfer roots conj keep positive d hpc u B A w =
      Su u A.length (wsplit M xfer roots conj keep positive d hpc A B w).1
  | [], w => rfl
  | y :: A, ⟨l, w⟩ => by
    change u l * gapWeightI M xfer roots conj keep positive d hpc u B A w = u l * _
    rw [arcProduct_gapWeightI u B A w]
    rfl

/-- The coordinates of the word of `A B` with those of `A` removed are the split coordinates of `B`. -/
theorem arcProduct_gapDropI {ι : Type} (B : List ι) : ∀ (A : List ι) (w : WL (zw (A ++ B).length)),
    gapDropI M xfer roots conj keep positive d hpc B A w = (wsplit M xfer roots conj keep positive d hpc A B w).2
  | [], w => rfl
  | y :: A, ⟨l, w⟩ => by
    change gapDropI M xfer roots conj keep positive d hpc B A w = _
    rw [arcProduct_gapDropI B A w]
    rfl

/-- A map of the calculus from the unit, read on a word equal to its own, is a map of the calculus. -/
theorem arcProduct_calc_cast_mem {e : Fin k → ℂ} {U V : List (LiftObj M xfer roots conj keep positive d hpc)} (h : V = U)
    {x : Matrix (LL k U) (LL k []) ℂ} (hx : x ∈ (Kc e).maps [] U) :
    x.submatrix (Equiv.cast (congrArg (fun W => LL k W) h)) id ∈ (Kc e).maps [] V := by
  subst h
  exact hx

/-- The value at the unit of `f ⊗_𝒩 g`, for maps from the unit: `(f ⊗_𝒩 1)` applied to the vector of `g`. -/
theorem arcProduct_unitVec_lwp {U V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (f : Matrix (LL k U) (LL k []) ℂ) (g : Matrix (LL k V) (LL k []) ℂ) :
    Uv (LWP f g) = LWP f (1 : Matrix (LL k V) (LL k V) ℂ) *ᵥ Uv g := by
  have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f (1 : Matrix (LL k []) (LL k []) ℂ)
    (1 : Matrix (LL k V) (LL k V) ℂ) g (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
    (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, Matrix.one_mul] at h
  unfold mapUnitVec
  rw [h, ← Matrix.mulVec_mulVec, liftWordProd_nil_left]

/-- The value at the unit of `(f ⊗_𝒩 1) g`, for maps `f`, `g` from the unit: the entries of `f` at the unit of `𝒩`
weighted by the vector of `g`. -/
theorem arcProduct_unitVec_lwp_apply {U V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (f : Matrix (LL k U) (LL k []) ℂ) (g : Matrix (LL k V) (LL k []) ℂ) (i : Fin k) (w : WL (U ++ V)) :
    Uv (LWP f g) (i, w) =
      ∑ b, f (i, (wordAppend M xfer roots conj keep positive d hpc U V w).1) (b, ()) *
        Uv g (b, (wordAppend M xfer roots conj keep positive d hpc U V w).2) := by
  rw [arcProduct_unitVec_lwp]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [liftWordProd_one_right_apply, wordAppend_nil_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {fl : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
    (unitBundle M xfer roots conj keep positive d hpc).L ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc
  (zeroAlgPairBundle M xfer roots conj keep positive d hpc) fl y ()

/-- **The vector of `h₁ ⊗_𝒩 u₂`** on the word of `M₁ M₂` is the vector of `h₁` with the unit on the letters of
`M₂`. -/
theorem mapUnitVec_prod_unit_right (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (M₁ M₂ : List (Cs.X pieceSort)) (h₁ : Matrix (LL k (zw M₁.length)) (LL k []) ℂ) :
    Uv ((LWP h₁ (vc (zw M₂.length) (chartPure (frobRegAlg R).unit (Su u M₂.length)))).submatrix (ZC M₁ M₂) id) =
      tailUnitVec M xfer roots conj keep positive d hpc u M₁ M₂ (Uv h₁) := by
  funext ⟨i, w⟩
  change Uv (LWP h₁ (vc (zw M₂.length) (chartPure (frobRegAlg R).unit (Su u M₂.length)))) (ZC M₁ M₂ (i, w)) = _
  rw [show ZC M₁ M₂ (i, w) = (i, cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc
      M₁ M₂)) w) from liftL_cast_apply M xfer roots conj keep positive d hpc
      (zw_append M xfer roots conj keep positive d lxfer hpc M₁ M₂) i w,
    arcProduct_unitVec_lwp_apply, arcProduct_wordAppend_cast]
  have hg : Uv (vc (zw M₂.length) (chartPure (frobRegAlg R).unit (Su u M₂.length))) =
      chartPure (frobRegAlg R).unit (Su u M₂.length) :=
    vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R _ _
  rw [hg]
  simp only [tailUnitVec, chartPure, mapUnitVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sum_wordL_nil M xfer roots conj keep positive d hpc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The vector of `(L_e ⊗ 1) u₁ ⊗_𝒩 g`** on the word of `M₁ M₂`, `g` a map of the calculus at `e`, is the vector
of `g` with the unit inserted on the letters of `M₁`. -/
theorem mapUnitVec_prod_unit_left (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e)
    (M₁ M₂ : List (Cs.X pieceSort)) {g : Matrix (LL k (zw M₂.length)) (LL k []) ℂ}
    (hg : g ∈ (Kc e).maps [] (zw M₂.length)) :
    Uv ((LWP (Lf (zw M₁.length) e * vc (zw M₁.length) (chartPure (frobRegAlg R).unit (Su u M₁.length))) g).submatrix
        (ZC M₁ M₂) id) =
      insUnit M xfer roots conj keep positive d hpc u [] M₁ M₂ (Uv g) := by
  have hcut : Lf (zw M₂.length) e *ᵥ Uv g = Uv g := by
    unfold mapUnitVec
    rw [Matrix.mulVec_mulVec, cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R he hg]
  funext ⟨i, w⟩
  change Uv (LWP (Lf (zw M₁.length) e * vc (zw M₁.length) (chartPure (frobRegAlg R).unit (Su u M₁.length))) g)
    (ZC M₁ M₂ (i, w)) = _
  rw [show ZC M₁ M₂ (i, w) = (i, cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc
      M₁ M₂)) w) from liftL_cast_apply M xfer roots conj keep positive d hpc
      (zw_append M xfer roots conj keep positive d lxfer hpc M₁ M₂) i w,
    arcProduct_unitVec_lwp_apply, arcProduct_wordAppend_cast, chart_vecCol_pure]
  simp only [insUnit, gapWeight, gapDrop, arcProduct_gapWeightI, arcProduct_gapDropI]
  have hc := congrFun hcut (i, (wsplit M xfer roots conj keep positive d hpc M₁ M₂ w).2)
  rw [← hc]
  simp only [wordLeft, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.one_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun c _ => if_neg hb) (by simp)]
  simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ]
  ring


/-! ### The chart of a product across a string -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPv" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

variable (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base (Z₀).base
    (pairsUnit₀ d true (Z₀).X.incl) fl)
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, (uF) l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then (uF) l'' else 0)
  (hB : ∑ l, (uF) l • B₀ l = 1)
  (O : OuterOpening (shoreFamily M)) {dd : ℂ} (hdd : dd ≠ 0)
  (hcl : ∀ a : Cs.X pieceSort,
    Codes.ptrL ((CPv) * pieceProj M xfer roots conj keep positive d lxfer hpc R a * (CPv)ᴴ) =
      dd • LA (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R a)))
  (honto : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O)
  {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ} {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
  (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
    (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
  (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)

include hfl hu hB hdd hcl honto hU hml in
/-- **The chart of a product across a string** (Lemma 15.76, the proof; Lemma 15.75 (T2e)): for strings `M₁`, `M₂`,
a cut `e` reaching `ẽ` after `M₁`, a map `h₁` of the calculus at `e` from the unit into the word of `M₁`, and a map
`g` at `e` into the word of `M₂` with the transport `b` at `ẽ` along `M₁`, the operator
`(ch_e(h₁) ⊗ 1)(1_{M₁} ⊗_𝒩 ch_ẽ(b))` is the chart at `e` of a map of the calculus at `e` from the unit into the word
of `M₁ M₂`: the product, in the algebra of the string, of `h₁ ⊗_𝒩 u₂` and `u₁ ⊗_𝒩 g`. -/
theorem chart_product_across {e f : Fin k → ℂ} (hc : Cp e) (hf : Cp f)
    (he : LA e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (hRL : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = Lf W e)
    (M₁ M₂ : List (Cs.X pieceSort)) (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O M₁ e f)
    {h₁ : Matrix (LL k (zw M₁.length)) (LL k []) ℂ} (hh₁ : h₁ ∈ (Kc e).maps [] (zw M₁.length))
    {g : Matrix (LL k (zw M₂.length)) (LL k []) ℂ} (hg : g ∈ (Kc e).maps [] (zw M₂.length))
    {b : Matrix (LL k (zw M₂.length)) (LL k []) ℂ} (hb : b ∈ (Kc f).maps [] (zw M₂.length))
    (hr : StrRelW M xfer roots conj keep positive d lxfer hpc R M₁ [] (zw M₂.length) e g b) :
    ∃ h ∈ (Kc e).maps [] (zw (M₁ ++ M₂).length),
      Ch e (M₁ ++ M₂) (Uv h) =
        (Ch e M₁ (Uv h₁) ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)).submatrix (numSplit M₁ M₂)
            (numSplit M₁ M₂) *
          OT M₂ M₁ (Ch f M₂ (Uv b)) := by
  set u₁ := vc (zw M₁.length) (chartPure (frobRegAlg R).unit (Su (uF) M₁.length))
  set u₂ := vc (zw M₂.length) (chartPure (frobRegAlg R).unit (Su (uF) M₂.length))
  have hu₁ : Lf (zw M₁.length) e * u₁ ∈ (Kc e).maps [] (zw M₁.length) :=
    Submodule.subset_span ⟨_, chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl
      M₁.length, rfl⟩
  have hu₂ : Lf (zw M₂.length) e * u₂ ∈ (Kc e).maps [] (zw M₂.length) :=
    Submodule.subset_span ⟨_, chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl
      M₂.length, rfl⟩
  have hza := zw_append M xfer roots conj keep positive d lxfer hpc M₁ M₂
  set A := (LWP h₁ (Lf (zw M₂.length) e * u₂)).submatrix (ZC M₁ M₂) id
  set B := (LWP (Lf (zw M₁.length) e * u₁) g).submatrix (ZC M₁ M₂) id
  have hA : A ∈ (Kc e).maps [] (zw (M₁ ++ M₂).length) :=
    arcProduct_calc_cast_mem M xfer roots conj keep positive d lxfer hpc hper R hza
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 hRL hh₁ hu₂)
  have hB' : B ∈ (Kc e).maps [] (zw (M₁ ++ M₂).length) :=
    arcProduct_calc_cast_mem M xfer roots conj keep positive d lxfer hpc hper R hza
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 hRL hu₁ hg)
  have hvA := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hA
  have hvB := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hB'
  refine ⟨strProdMap M xfer roots conj keep positive d lxfer hpc R e (ml * Uᴴ) (M₁ ++ M₂).length * LWP A B,
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 hRL hA hB')
      (chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R hU hml e _), ?_⟩
  have hprod := strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 (ml * Uᴴ)
    (M₁ ++ M₂).length (v := Uv A) (w := Uv B) (by rw [hvA]; exact hA) (by rw [hvB]; exact hB')
  rw [hvA, hvB] at hprod
  rw [show Uv (strProdMap M xfer roots conj keep positive d lxfer hpc R e (ml * Uᴴ) (M₁ ++ M₂).length * LWP A B) =
      liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R (M₁ ++ M₂).length)
        (stringMul M xfer roots conj keep positive d hpc (ml * Uᴴ) (M₁ ++ M₂).length) (Uv A) (Uv B) from by
      rw [hprod]; exact vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R _ _,
    ← chart_physical_rep_mul M xfer roots conj keep positive d lxfer hpc R hU hml hc he (M₁ ++ M₂) (Uv A) (Uv B)]
  have hv₁ := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hh₁
  have hA₁ : LWP h₁ (Lf (zw M₂.length) e * u₂) = LWP h₁ u₂ := by
    have hxr : ∀ w, vc (zw M₁.length) (Uv h₁) * wordRight M xfer roots conj keep positive d lxfer hpc R [] w =
        wordRight M xfer roots conj keep positive d lxfer hpc R (zw M₁.length) w * vc (zw M₁.length) (Uv h₁) := by
      intro w; rw [hv₁]; exact cutLiftCalc_comm_wordRight M xfer roots conj keep positive d lxfer hpc hper R hh₁ w
    have hxe : Lf (zw M₁.length) e * vc (zw M₁.length) (Uv h₁) = vc (zw M₁.length) (Uv h₁) := by
      rw [hv₁]; exact cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hh₁
    have := liftWordProd_vecCol_cut M xfer roots conj keep positive d lxfer hpc R e (Uv h₁)
      (chartPure (frobRegAlg R).unit (Su (uF) M₂.length)) hxr hxe
    rwa [hv₁] at this
  have hUA : Uv A = tailUnitVec M xfer roots conj keep positive d hpc (uF) M₁ M₂ (Uv h₁) := by
    change Uv ((LWP h₁ (Lf (zw M₂.length) e * u₂)).submatrix (ZC M₁ M₂) id) = _
    rw [hA₁]
    exact mapUnitVec_prod_unit_right M xfer roots conj keep positive d lxfer hpc R (uF) M₁ M₂ h₁
  have hUB : Uv B = insUnit M xfer roots conj keep positive d hpc (uF) [] M₁ M₂ (Uv g) :=
    mapUnitVec_prod_unit_left M xfer roots conj keep positive d lxfer hpc hper R (uF) hc.2.1 M₁ M₂ hg
  rw [hUA, hUB, pieceStringChart_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB e M₁ M₂ (Uv h₁),
    chart_insert_chain M xfer roots conj keep positive d lxfer hpc hper R hu hB M₁ M₂ O hdd hcl honto hc hch hg hb hr]
  have hPP₁ := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R M₁
  have hPP₂ := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R M₂
  have h1P : Ch e M₁ (Uv h₁) * PS M₁ = Ch e M₁ (Uv h₁) := by
    unfold pieceStringChart; rw [Matrix.mul_assoc, hPP₁]
  have h1e : Ch e M₁ (Uv h₁) * (LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) = Ch e M₁ (Uv h₁) := by
    calc Ch e M₁ (Uv h₁) * (LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ))
        = Ch e M₁ (Uv h₁) * PS M₁ * (LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) := by rw [h1P]
      _ = Ch e M₁ (Uv h₁) * ((LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) * PS M₁) := by
          rw [Matrix.mul_assoc, chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R M₁ e]
      _ = _ := chart_mul_cutString M xfer roots conj keep positive d lxfer hpc R hc he M₁ (Uv h₁)
  have h2P : PS M₂ * Ch f M₂ (Uv b) = Ch f M₂ (Uv b) := by
    unfold pieceStringChart
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R M₂ f, Matrix.mul_assoc _ (PS M₂) (PS M₂),
      hPP₂]
  have h2P' : Ch f M₂ (Uv b) * PS M₂ = Ch f M₂ (Uv b) := by
    unfold pieceStringChart; rw [Matrix.mul_assoc, hPP₂]
  have hvb : vc (zw M₂.length) (Uv b) ∈ (Kc f).maps [] (zw M₂.length) := by
    rw [vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hf.1 hb]; exact hb
  exact chart_product_assemble M xfer roots conj keep positive d lxfer hpc R M₁ M₂ e _ _ h1P h1e
    (chart_string_right M xfer roots conj keep positive d lxfer hpc R e M₁ (Uv h₁)) h2P h2P'
    (chart_leftLinear_of_calc M xfer roots conj keep positive d lxfer hpc hper R hf hf.2.1 M₂ hvb)


/-! ### The side step at the operators of the arcs -/

/-- `(L_z ⊗ 1)^* = L_{z^*} ⊗ 1` and `L_z ⊗ 1 = (L_{z^*} ⊗ 1)^*`. -/
theorem leftMulKron_eq_adj_star {T : Type} [Fintype T] [DecidableEq T] (z : Fin k → ℂ) :
    (LA z ⊗ₖ (1 : Matrix T T ℂ)) = (LA (regAlgStar (frobRegAlg R) z) ⊗ₖ (1 : Matrix T T ℂ))ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← frobRegAlg_leftMulR_adj,
    Matrix.conjTranspose_conjTranspose]

/-- **The adjoint of a map of strings commuting with the left actions commutes with them.** -/
theorem leftLin_conjTranspose {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X : Matrix (Fin k × A) (Fin k × B) ℂ}
    (hX : ∀ z, (LA z ⊗ₖ (1 : Matrix A A ℂ)) * X = X * (LA z ⊗ₖ (1 : Matrix B B ℂ))) (z : Fin k → ℂ) :
    (LA z ⊗ₖ (1 : Matrix B B ℂ)) * Xᴴ = Xᴴ * (LA z ⊗ₖ (1 : Matrix A A ℂ)) := by
  have h := congrArg Matrix.conjTranspose (hX (regAlgStar (frobRegAlg R) z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← leftMulKron_eq_adj_star,
    ← leftMulKron_eq_adj_star] at h
  exact h.symm

/-- `1_A ⊗_𝒩 X` respects adjoints. -/
theorem arcProduct_qAfter_conjTranspose {ι : Type} (A B : List ι)
    (X : Matrix (Fin k × (Tn) B.length) (Fin k × (Tn) B.length) ℂ) :
    (QA B A X)ᴴ = QA B A Xᴴ := by
  rw [qAfter_eq_passOver, qAfter_eq_passOver, Matrix.conjTranspose_submatrix, passOver_conjTranspose]

/-- **The adjoint of a map from `𝒩` placed in front of `B` passes an operator of `B` placed after `A`**, for a
right-linear map and a left-linear operator. -/
theorem arcHead_adj_mul_qAfter (A B : List (Cs.X pieceSort)) (a : Matrix (Fin k × (Tn) A.length) (Fin k × (Tn) 0) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := A) (B := []) a)
    (X : Matrix (Fin k × (Tn) B.length) (Fin k × (Tn) B.length) ℂ)
    (hX : ∀ z, (LA z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)) * X =
      X * (LA z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ))) :
    (arcHead M xfer roots conj keep positive d lxfer hpc R A B a)ᴴ * QA B A X =
      X * (arcHead M xfer roots conj keep positive d lxfer hpc R A B a)ᴴ := by
  have h := qAfter_mul_placeHead M xfer roots conj keep positive d lxfer hpc R A B a hR Xᴴ
    (leftLin_conjTranspose M xfer roots conj keep positive d lxfer hpc R hX)
  have h2 := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, arcProduct_qAfter_conjTranspose] at h2
  simp only [Matrix.conjTranspose_conjTranspose] at h2
  exact h2

/-- **The side step at the operators of the arcs** (Lemma 15.76, the proof): for systems of arcs `f` on `M₁` and `g`
on `M₂`, `f` linear for both actions and `g` for the left one, and central projections `e`, `ẽ` with `eT₁ = T₁ẽ`,
`((L_e ⊗ 1) T₁ (f f^*) T₁ ⊗ 1)(1_{M₁} ⊗_𝒩 (L_ẽ ⊗ 1) T₂ (g g^*) T₂) = (L_e ⊗ 1) T (F F^*) T` for `F = (f ⊗ 1) g`, `T`,
`T₁`, `T₂` the strings of pieces of `M₁ M₂`, `M₁`, `M₂`. -/
theorem arcSide_chart_eq (M₁ M₂ : List (Cs.X pieceSort)) {e e₁ : Fin k → ℂ} (hc : Cp e) (hc₁ : Cp e₁)
    (hT1 : (LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) * PS M₁ = PS M₁ * Nr M₁.length e₁)
    (f : Matrix (Fin k × (Tn) M₁.length) (Fin k × (Tn) 0) ℂ) (g : Matrix (Fin k × (Tn) M₂.length) (Fin k × (Tn) 0) ℂ)
    (hfR : RightLinStr (cP) (frobRegAlg R) (A := M₁) (B := []) f) (hfL : LeftLinStr (frobRegAlg R) (A := M₁) (B := []) f)
    (hgL : LeftLinStr (frobRegAlg R) (A := M₂) (B := []) g) :
    (((LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) * PS M₁ * (f * fᴴ) * PS M₁) ⊗ₖ
        (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)).submatrix (numSplit M₁ M₂) (numSplit M₁ M₂) *
      OT M₂ M₁ ((LA e₁ ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * PS M₂ * (g * gᴴ) * PS M₂) =
    (LA e ⊗ₖ (1 : Matrix ((Tn) (M₁ ++ M₂).length) ((Tn) (M₁ ++ M₂).length) ℂ)) * PS (M₁ ++ M₂) *
      (placeFront (cP) M₁ M₂ f * g * (placeFront (cP) M₁ M₂ f * g)ᴴ) * PS (M₁ ++ M₂) := by
  have hcu := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set T₁ := PS M₁
  set T₂ := PS M₂
  set T := PS (M₁ ++ M₂)
  set L₁ := LA e ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)
  set L₂ := LA e₁ ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)
  set L := LA e ⊗ₖ (1 : Matrix ((Tn) (M₁ ++ M₂).length) ((Tn) (M₁ ++ M₂).length) ℂ)
  set a := T₁ * f
  set Hf := arcHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂ f
  set Hd := arcHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂ a
  have hT₁h : T₁ᴴ = T₁ := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R M₁
  have hT₂h : T₂ᴴ = T₂ := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R M₂
  have hTh : Tᴴ = T := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R (M₁ ++ M₂)
  have hT₂L : ∀ z, (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * T₂ =
      T₂ * (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) :=
    fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R M₂ z).symm
  have hT₁L : ∀ z, (LA z ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) * T₁ =
      T₁ * (LA z ⊗ₖ (1 : Matrix ((Tn) M₁.length) ((Tn) M₁.length) ℂ)) :=
    fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R M₁ z).symm
  -- `L_e` is central and self-adjoint
  have hLc : ∀ {n : ℕ} (z : Fin k → ℂ), (LA z ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
      (LA e₁ ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) =
      (LA e₁ ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) * (LA z ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) := by
    intro n z
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central hc₁.1]
  have hGL : ∀ z, (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * (g * gᴴ) =
      (g * gᴴ) * (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) := by
    intro z
    rw [← Matrix.mul_assoc, hgL z, Matrix.mul_assoc, leftLin_conjTranspose M xfer roots conj keep positive d lxfer hpc R
      hgL z, Matrix.mul_assoc]
  have hC₂L : ∀ z, (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * (L₂ * T₂ * (g * gᴴ) * T₂) =
      (L₂ * T₂ * (g * gᴴ) * T₂) * (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) := by
    intro z
    have hGL' : ∀ N : Matrix (Fin k × (Tn) M₂.length) (Fin k × (Tn) M₂.length) ℂ,
        (LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * (g * (gᴴ * N)) =
          g * (gᴴ * ((LA z ⊗ₖ (1 : Matrix ((Tn) M₂.length) ((Tn) M₂.length) ℂ)) * N)) := by
      intro N
      rw [← Matrix.mul_assoc g, ← Matrix.mul_assoc, hGL]; simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ L₂, hLc, Matrix.mul_assoc, ← Matrix.mul_assoc _ T₂, hT₂L, Matrix.mul_assoc,
      hGL', hT₂L]
  -- the string of pieces of `M₁ M₂` and the arcs placed in front
  have hRa : RightLinStr (cP) (frobRegAlg R) (A := M₁) (B := []) a :=
    RightLinStr.mul (pieceString_rightLinStr M xfer roots conj keep positive d lxfer hpc R M₁) hfR
  have hTHf : T * Hf = Hd * T₂ := by
    rw [show T = placeHead (cP) M₁ M₁ M₂ T₁ * QA M₂ M₁ T₂ from
      pieceString_append M xfer roots conj keep positive d lxfer hpc R M₁ M₂, Matrix.mul_assoc,
      qAfter_mul_placeHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂ f hfR T₂ hT₂L, ← Matrix.mul_assoc]
    congr 1
    exact placeBetween_mul hcu.2 [] M₁ M₁ [] M₂ T₁ f
  have hHfT : Hfᴴ * T = T₂ * Hdᴴ := by
    have h := congrArg Matrix.conjTranspose hTHf
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTh, hT₂h] at h
  have hHdC := arcHead_adj_mul_qAfter M xfer roots conj keep positive d lxfer hpc R M₁ M₂ a hRa _ hC₂L
  have hHdL : L * Hd * L₂ = L * Hd := by
    have h1 : Hd * L₂ = placeHead (cP) M₁ [] M₂ (a * (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ))) := by
      rw [show L₂ = placeHead (cP) ([] : List (Cs.X pieceSort)) [] M₂
          (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) from
        arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R [] M₂ e₁]
      exact placeBetween_mul hcu.2 [] M₁ [] [] M₂ a _
    have h2 : a * (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = L₁ * a := by
      have hfe : f * (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = Nr M₁.length e₁ * f := by
        have h := hfR e₁
        rw [rightString_nil, rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R] at h
        rw [show LA e₁ = rightMulR (frobRegAlg R) e₁ from hc₁.1]
        exact h
      change T₁ * f * _ = L₁ * (T₁ * f)
      rw [Matrix.mul_assoc, hfe, ← Matrix.mul_assoc, ← hT1, Matrix.mul_assoc]
    have h3 : placeHead (cP) M₁ [] M₂ (L₁ * a) = L * Hd := by
      change placeBetween (cP) [] M₁ [] M₂ (L₁ * a) = _
      rw [← placeBetween_mul hcu.2 [] M₁ M₁ [] M₂ L₁ a]
      congr 1
      exact (arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂ e).symm
    rw [Matrix.mul_assoc, h1, h2, h3, ← Matrix.mul_assoc,
      chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc (M₁ ++ M₂)]
  have hC₁ : placeHead (cP) M₁ M₁ M₂ (L₁ * T₁ * (f * fᴴ) * T₁) = L * Hd * Hdᴴ := by
    have h1 : L₁ * T₁ * (f * fᴴ) * T₁ = L₁ * (a * aᴴ) := by
      change _ = L₁ * (T₁ * f * (T₁ * f)ᴴ)
      rw [Matrix.conjTranspose_mul, hT₁h]; simp only [Matrix.mul_assoc]
    rw [h1]
    change placeBetween (cP) [] M₁ M₁ M₂ (L₁ * (a * aᴴ)) = _
    rw [← placeBetween_mul hcu.2 [] M₁ M₁ M₁ M₂ L₁ (a * aᴴ),
      ← placeBetween_mul hcu.2 [] M₁ [] M₁ M₂ a aᴴ, ← placeBetween_conjTranspose,
      show placeBetween (cP) [] M₁ M₁ M₂ L₁ = L from
        (arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R M₁ M₂ e).symm, Matrix.mul_assoc]
    rfl
  change placeHead (cP) M₁ M₁ M₂ (L₁ * T₁ * (f * fᴴ) * T₁) * OT M₂ M₁ (L₂ * T₂ * (g * gᴴ) * T₂) =
    L * T * (Hf * g * (Hf * g)ᴴ) * T
  rw [hC₁, oneTensorStr_eq_qAfter, Matrix.mul_assoc (L * Hd), hHdC]
  calc L * Hd * (L₂ * T₂ * (g * gᴴ) * T₂ * Hdᴴ) = L * Hd * L₂ * (T₂ * (g * gᴴ) * T₂ * Hdᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = L * (Hd * T₂) * (g * gᴴ) * (T₂ * Hdᴴ) := by rw [hHdL]; simp only [Matrix.mul_assoc]
    _ = L * (T * Hf) * (g * gᴴ) * (Hfᴴ * T) := by rw [hTHf, hHfT]
    _ = L * T * (Hf * g * (Hf * g)ᴴ) * T := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]


/-! ### Chains of cuts -/

/-- **The cut reached after a string** (Lemma 15.74 (T1)): along a chain of cuts from the central projection `e` to `ẽ`,
`(L_e ⊗ 1) T = T ẽ`, the right action of `ẽ` on the string `T` of pieces. -/
theorem pieceString_cutChain (xs : List (Cs.X pieceSort)) : ∀ (e f : Fin k → ℂ), Cp e →
    CutChain M xfer roots conj keep positive d lxfer hpc R xs e f →
    (LA e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * PS xs = PS xs * Nr xs.length f := by
  induction xs with
  | nil =>
    intro e f he h
    have hfe : f = e := h
    subst hfe
    change (LA f ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) * 1 = 1 * (rightMulR (frobRegAlg R) f ⊗ₖ _)
    rw [Matrix.mul_one, Matrix.one_mul, show LA f = rightMulR (frobRegAlg R) f from he.1]
  | cons x xs ih =>
    intro e f he h
    obtain ⟨e', he', hsp, hcut, h⟩ := h
    have ih' := ih e' f he' h
    rw [pieceString_rightCut M xfer roots conj keep positive d lxfer hpc R x xs f, ← ih']
    change (LA e ⊗ₖ (1 : Matrix ((Tn) (xs.length + 1)) ((Tn) (xs.length + 1)) ℂ)) *
      ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (PS xs)).submatrix (doubledSplit xs.length) (doubledSplit xs.length) = _
    rw [kron_one_doubledSplit (q := q) xs.length (LA e), Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    refine congrArg (fun X : Matrix ((Fin k × strType q [false, true]) × (Tn) xs.length)
      ((Fin k × strType q [false, true]) × (Tn) xs.length) ℂ =>
        X.submatrix (doubledSplit xs.length) (doubledSplit xs.length)) ?_
    have h1 : (LA e ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x =
        pieceProj M xfer roots conj keep positive d lxfer hpc R x * numRight M xfer roots conj keep positive d lxfer hpc R e' :=
      hcut
    rw [h1, ← Matrix.mul_one (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ), Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_assoc, numRight_afterDoubled, show rightMulR (frobRegAlg R) e' = LA e' from he'.1.symm]

/-- **A chain of cuts along `A B` splits** at the cut reached after `A`. -/
theorem wordChain_append_split (O : OuterOpening (shoreFamily M)) (B : List (Cs.X pieceSort)) :
    ∀ (A : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
      WordChain M xfer roots conj keep positive d lxfer hpc R O (A ++ B) e f →
      ∃ e₁, WordChain M xfer roots conj keep positive d lxfer hpc R O A e e₁ ∧
        WordChain M xfer roots conj keep positive d lxfer hpc R O B e₁ f
  | [], e, f, h => ⟨e, rfl, h⟩
  | x :: A, e, f, ⟨e', h1, h2, h3, h4, h5, h6, h7, h⟩ => by
    obtain ⟨e₁, hA, hB⟩ := wordChain_append_split O B A e' f h
    exact ⟨e₁, ⟨e', h1, h2, h3, h4, h5, h6, h7, hA⟩, hB⟩

/-- **The cut reached along a chain from a cut is a cut.** -/
theorem wordChain_end_cut (O : OuterOpening (shoreFamily M)) :
    ∀ (A : List (Cs.X pieceSort)) {kk e f : Fin k → ℂ},
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O
        kk e →
      WordChain M xfer roots conj keep positive d lxfer hpc R O A e f →
      ∃ kk', IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        R O kk' f
  | [], kk, e, f, he, h => by
    have hfe : f = e := h
    exact ⟨kk, hfe ▸ he⟩
  | x :: A, kk, e, f, he, ⟨e', h1, h2, h3, h4, h5, h6, h7, h⟩ => wordChain_end_cut O A h7 h

/-! ### The vector of two systems of arcs side by side -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "AS" => ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R)

include hfl hu hB hdd hcl honto hU hml in
/-- **The vector of two systems of arcs side by side** (Lemma 15.76, the proof): along a chain of cuts from a cut `e`
through `M₁ M₂`, with `ẽ` the cut reached after `M₁`, the vector at `e` of `(f ⊗ 1) g` is the product, in the algebra
of the string, of the vector of `f` at `e` beside the unit and of the unit beside the map at `e` transported to the
vector of `g` at `ẽ`; every map at `ẽ` is a transport (Lemma 15.75 (T2b)). -/
theorem arcVecSide_of_cut {Sc : (Fin k → ℂ) → Prop} (hSc : ∀ z, Sc z → RegAlgCentral (frobRegAlg R) z)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O) :
    ArcVecSide M xfer roots conj keep positive d lxfer hpc hper R O Sc := by
  intro M₁ M₂ f g hf hg hcf hcg kk e e'' he hch
  obtain ⟨e₁, hch₁, hch₂⟩ := wordChain_append_split M xfer roots conj keep positive d lxfer hpc R O M₂ M₁ e e'' hch
  obtain ⟨kk₁, he₁⟩ := wordChain_end_cut M xfer roots conj keep positive d lxfer hpc R O M₁ he hch₁
  have hc : Cp e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hc₁ : Cp e₁ := ⟨he₁.1.1, he₁.2.2.1, he₁.2.1⟩
  obtain ⟨h₁, hh₁, hch1⟩ := hcf he hch₁
  obtain ⟨h₂, hh₂, hch2⟩ := hcg he₁ hch₂
  obtain ⟨g', hg', hr⟩ := strW_surj M xfer roots conj keep positive d lxfer hpc hper R (O := O) (hsurj [] (zw M₂.length))
    M₁ e e₁ hc hch₁ h₂ hh₂
  have heR := ((inNumberedC_algebra M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O).2.2.2.2.2.2.2 e he.1 (Z₀)).symm
  have hRL := wordRight_eq_wordLeft_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R he.1
  obtain ⟨h, hh, hchart⟩ := chart_product_across M xfer roots conj keep positive d lxfer hpc hper R hfl hu hB O hdd hcl
    honto hU hml hc hc₁ heR hRL M₁ M₂ hch₁ hh₁ hg' hh₂ hr
  refine ⟨h, hh, ?_⟩
  rw [hchart, hch1, hch2]
  obtain ⟨hfR, hfL⟩ := arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R hSc hf
  exact arcSide_chart_eq M xfer roots conj keep positive d lxfer hpc R M₁ M₂ hc hc₁
    (pieceString_cutChain M xfer roots conj keep positive d lxfer hpc R M₁ e e₁ hc
      (cutChain_of_wordChain M xfer roots conj keep positive d lxfer hpc R M₁ e e₁ hch₁))
    f g hfR hfL (arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R hSc hg).2



/-! ### Tools for the enclosure -/

/-- **The lift of every object of grade zero passes the string of pieces** ((15.arcpass) for the projections of the
pieces, letter by letter). -/
theorem pieceString_arcPassLift : ∀ xs : List (Cs.X pieceSort),
    ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
      (A := xs) (B := xs) (PS xs)
  | [] => by
    intro Z
    have hc := R.carrierPass_unitary (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z)
    change _ * passOver _ (1 : Matrix (Fin k × (Tn) 0) (Fin k × (Tn) 0) ℂ) =
      ((1 : Matrix (Fin k × (Tn) 0) (Fin k × (Tn) 0) ℂ) ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * _
    rw [passOver_one hc.1, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  | x :: xs => by
    have h1 := ArcPassLift.placeHead M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc) R xs
      (pieceProj_arcPassLift M xfer roots conj keep positive d lxfer hpc R x x)
    have h2 := ArcPassLift.cons M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc) R x (pieceString_arcPassLift xs)
    have h1' : ArcPassLift M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
        (A := x :: xs) (B := x :: xs)
        ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
          (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)).submatrix (doubledSplit xs.length) (doubledSplit xs.length)) := by
      have h1c := h1
      unfold placeHead placeBetween at h1c
      rwa [numSplit_single_eq] at h1c
    have h := ArcPassLift.mul M xfer roots conj keep positive d lxfer hpc
      (partCFamily M xfer roots conj keep positive d hpc) R h1' h2
    have e : PS (x :: xs) = (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
          (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)).submatrix (doubledSplit xs.length) (doubledSplit xs.length) *
        (passOver (cP) (PS xs)).submatrix (doubledSplit xs.length) (doubledSplit xs.length) := by
      change ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
          (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R (PS xs)).submatrix
          (doubledSplit xs.length) (doubledSplit xs.length) = _
      rw [Matrix.submatrix_mul_equiv]
      rfl
    rw [e]
    exact h

/-- **The string of pieces absorbs the string of the middle placed between `U` and `V`.** -/
theorem pieceString_mul_placeBetween_mid (U Mi V : List (Cs.X pieceSort)) :
    PS (U ++ (Mi ++ V)) * placeBetween (cP) U Mi Mi V (PS Mi) = PS (U ++ (Mi ++ V)) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  rw [placeBetween_eq_oneTensorStr M xfer roots conj keep positive d lxfer hpc R Mi V (PS Mi) U,
    oneTensorStr_eq_qAfter, pieceString_append M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V),
    Matrix.mul_assoc, arcProduct_qAfter_mul]
  congr 2
  rw [pieceString_append_after M xfer roots conj keep positive d lxfer hpc R Mi V, Matrix.mul_assoc]
  congr 1
  exact (placeBetween_mul hc.2 [] Mi Mi Mi V _ _).trans (by
    rw [chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R Mi]; rfl)

/-- **`L_z ⊗ 1` placed after `A` is the right action of `z` on `A` placed in front**, for a central `z`. -/
theorem qAfter_leftMul_central (A X : List (Cs.X pieceSort)) {z : Fin k → ℂ}
    (hz : RegAlgCentral (frobRegAlg R) z) :
    QA X A (LA z ⊗ₖ (1 : Matrix ((Tn) X.length) ((Tn) X.length) ℂ)) = placeHead (cP) A A X (Nr A.length z) := by
  rw [qAfter_eq_passOver, passOver_kron_one_right, show LA z = rightMulR (frobRegAlg R) z from hz,
    ← rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R z A]
  rfl

/-- **Two cuts with the same action on a map into `𝒩` not vanishing on them are equal**: for cuts `e₁`, `e₂` and
`a (L_{e₁} ⊗ 1) = a (L_{e₂} ⊗ 1) ≠ 0`, the product `e₂ e₁` is a nonzero projection of `𝒞` below both, hence both. -/
theorem cut_eq_of_same_action {kk₁ kk₂ e₁ e₂ : Fin k → ℂ} {T : Type} [Fintype T] [DecidableEq T]
    (h₁ : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk₁ e₁)
    (h₂ : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk₂ e₂)
    (a : Matrix T (Fin k × (Tn) 0) ℂ)
    (hsame : a * (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = a * (LA e₂ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)))
    (hne : a * (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) ≠ 0) : e₁ = e₂ := by
  set A := frobRegAlg R
  have hA := frobRegAlg_assoc R
  have hAlg := inNumberedC_algebra M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O
  set p := regAlgProd A e₂ e₁
  have hinj : ∀ x y : Fin k → ℂ, leftMulR A x = leftMulR A y → x = y := by
    intro x y hxy
    rw [← StepsBimoduleMaps.leftMulR_mulVec_unit A (frobRegAlg_mul_unit R) x,
      ← StepsBimoduleMaps.leftMulR_mulVec_unit A (frobRegAlg_mul_unit R) y, hxy]
  have hL₁₁ : leftMulR A e₁ * leftMulR A e₁ = leftMulR A e₁ := by
    rw [← leftMulR_regAlgProd A hA, h₁.2.2.1]
  have hL₂₂ : leftMulR A e₂ * leftMulR A e₂ = leftMulR A e₂ := by
    rw [← leftMulR_regAlgProd A hA, h₂.2.2.1]
  have hcomm : leftMulR A e₂ * leftMulR A e₁ = leftMulR A e₁ * leftMulR A e₂ := by
    rw [← leftMulR_regAlgProd A hA, ← leftMulR_regAlgProd A hA, regAlgProd_comm_of_central h₁.1.1]
  have hLp : leftMulR A p = leftMulR A e₂ * leftMulR A e₁ := leftMulR_regAlgProd A hA e₂ e₁
  have hpC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O p :=
    hAlg.2.2.2.2.1 e₂ e₁ h₂.1 h₁.1
  have hps : regAlgStar A p = p := by
    apply hinj
    rw [(hAlg.2.2.2.2.2.1 p hpC).2, hLp, Matrix.conjTranspose_mul, ← (hAlg.2.2.2.2.2.1 e₁ h₁.1).2,
      ← (hAlg.2.2.2.2.2.1 e₂ h₂.1).2, h₁.2.1, h₂.2.1, hcomm]
  have hpp : regAlgProd A p p = p := by
    apply hinj
    rw [leftMulR_regAlgProd A hA, hLp, Matrix.mul_assoc, ← Matrix.mul_assoc (leftMulR A e₁), ← hcomm,
      Matrix.mul_assoc, hL₁₁, ← Matrix.mul_assoc, hL₂₂]
  have hp₁ : regAlgProd A p e₁ = p := by
    apply hinj
    rw [leftMulR_regAlgProd A hA, hLp, Matrix.mul_assoc, hL₁₁]
  have hp₂ : regAlgProd A p e₂ = p := by
    apply hinj
    rw [leftMulR_regAlgProd A hA, hLp, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hL₂₂]
  have hkey : a * (LA e₁ ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = a * (LA p ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) := by
    rw [hLp, ← Matrix.mul_one (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ), Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ← hsame,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hL₁₁, Matrix.mul_one]
  have hp0 : p ≠ 0 := by
    intro h0
    apply hne
    rw [hkey, h0, leftMulR_zero'', Matrix.zero_kronecker, Matrix.mul_zero]
  have e1 := (h₁.2.2.2.2.2 p hpC hps hpp hp₁).resolve_left hp0
  have e2 := (h₂.2.2.2.2.2 p hpC hps hpp hp₂).resolve_left hp0
  rw [← e1, e2]

/-- **Two chains of cuts join** along `A B`. -/
theorem wordChain_append_join (O : OuterOpening (shoreFamily M)) (B : List (Cs.X pieceSort)) :
    ∀ (A : List (Cs.X pieceSort)) (e e₁ f : Fin k → ℂ),
      WordChain M xfer roots conj keep positive d lxfer hpc R O A e e₁ →
      WordChain M xfer roots conj keep positive d lxfer hpc R O B e₁ f →
      WordChain M xfer roots conj keep positive d lxfer hpc R O (A ++ B) e f
  | [], e, e₁, f, hA, hB => by
    have h : e₁ = e := hA
    subst h
    exact hB
  | x :: A, e, e₁, f, ⟨e', h1, h2, h3, h4, h5, h6, h7, hA⟩, hB =>
    ⟨e', h1, h2, h3, h4, h5, h6, h7, wordChain_append_join O B A e' e₁ f hA hB⟩

/-- **A system of arcs not vanishing on a cut returns to the cut** (Lemma 15.76, the proof; Lemma 15.74 (T1)): for a
map `f` from `𝒩` into a string `M₁` of pieces commuting with the two actions, a cut `e` and a chain of cuts from `e`
along `M₁` reaching `ẽ`, if `T₁ f` does not vanish on `e` (`T₁` the string of pieces), then `ẽ = e`. -/
theorem wordChain_closed_of_arc {kk e e' : Fin k → ℂ} {M₁ : List (Cs.X pieceSort)}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O M₁ e e')
    (f : Matrix (Fin k × (Tn) M₁.length) (Fin k × (Tn) 0) ℂ)
    (hfR : RightLinStr (cP) (frobRegAlg R) (A := M₁) (B := []) f) (hfL : LeftLinStr (frobRegAlg R) (A := M₁) (B := []) f)
    (hne : PS M₁ * f * (LA e ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) ≠ 0) : e' = e := by
  obtain ⟨kk', he'⟩ := wordChain_end_cut M xfer roots conj keep positive d lxfer hpc R O M₁ he hch
  have hc : Cp e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hc' : Cp e' := ⟨he'.1.1, he'.2.2.1, he'.2.1⟩
  have hT1 := pieceString_cutChain M xfer roots conj keep positive d lxfer hpc R M₁ e e' hc
    (cutChain_of_wordChain M xfer roots conj keep positive d lxfer hpc R M₁ e e' hch)
  have hfe : f * (LA e' ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = Nr M₁.length e' * f := by
    have h := hfR e'
    rw [rightString_nil, rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R] at h
    rw [show LA e' = rightMulR (frobRegAlg R) e' from hc'.1]
    exact h
  have hsame : PS M₁ * f * (LA e ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) =
      PS M₁ * f * (LA e' ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hfe, ← hfL e, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R M₁ e, hT1]
  exact (cut_eq_of_same_action M xfer roots conj keep positive d lxfer hpc R O he he' _ hsame hne).symm


/-! ### The vector `ι x` as the value of a map of the calculus -/

/-- A cast of the right part of the coordinates of a concatenation of words, split. -/
theorem wordAppend_cast_right (X : List (LiftObj M xfer roots conj keep positive d hpc))
    {Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : Y = Y') (w : WL (X ++ Y)) :
    wordAppend M xfer roots conj keep positive d hpc X Y' (cast (congrArg (fun T => WL (X ++ T)) h) w) =
      ((wordAppend M xfer roots conj keep positive d hpc X Y w).1,
        cast (congrArg (fun T => WL T) h) (wordAppend M xfer roots conj keep positive d hpc X Y w).2) := by
  subst h
  rfl

/-- The coordinates of the word of `U Mi V`, cast to the concatenation of the three words, split. -/
theorem wordAppend_cast_split3 (U Mi V : List (Cs.X pieceSort)) (w : WL (zw (U ++ (Mi ++ V)).length)) :
    wordAppend M xfer roots conj keep positive d hpc (zw U.length) (zw Mi.length ++ zw V.length)
        (cast (congrArg (fun T => WL T) (zeroWord_split3 M xfer roots conj keep positive d hpc U Mi V)) w) =
      ((wsplit M xfer roots conj keep positive d hpc U (Mi ++ V) w).1,
        cast (congrArg (fun T => WL T) (zw_append M xfer roots conj keep positive d lxfer hpc Mi V))
          (wsplit M xfer roots conj keep positive d hpc U (Mi ++ V) w).2) := by
  have hc : (cast (congrArg (fun T => WL T) (zeroWord_split3 M xfer roots conj keep positive d hpc U Mi V)) w :
      WL (zw U.length ++ (zw Mi.length ++ zw V.length))) =
      cast (congrArg (fun T => WL (zw U.length ++ T)) (zw_append M xfer roots conj keep positive d lxfer hpc Mi V))
        (cast (congrArg (fun T => WL T) (zw_append M xfer roots conj keep positive d lxfer hpc U (Mi ++ V))) w) := by
    rw [cast_cast]
  rw [hc, wordAppend_cast_right M xfer roots conj keep positive d hpc (zw U.length)
    (zw_append M xfer roots conj keep positive d lxfer hpc Mi V), arcProduct_wordAppend_cast]

/-- The coordinates of the word of `U V`, cast to `U ∅ V` and split. -/
theorem wordAppend_cast_split2 (U V : List (Cs.X pieceSort)) (w : WL (zw (U ++ V).length)) :
    wordAppend M xfer roots conj keep positive d hpc (zw U.length) ([] ++ zw V.length)
        (cast (congrArg (fun T => WL T) (zeroWord_split2 M xfer roots conj keep positive d hpc U V)) w) =
      wsplit M xfer roots conj keep positive d hpc U V w :=
  arcProduct_wordAppend_cast M xfer roots conj keep positive d lxfer hpc V U w

/-- The weight of the unit on the letters of `Mi` in the word of `U Mi V`, through the split coordinates. -/
theorem gapWeight_eq_wsplit {ι : Type} (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (Mi V : List ι) : ∀ (U : List ι) (w : WL (zw (U ++ (Mi ++ V)).length)),
    gapWeight M xfer roots conj keep positive d hpc u Mi V U w =
      Su u Mi.length (wsplit M xfer roots conj keep positive d hpc Mi V
        (wsplit M xfer roots conj keep positive d hpc U (Mi ++ V) w).2).1
  | [], w => arcProduct_gapWeightI M xfer roots conj keep positive d hpc u V Mi w
  | y :: U, ⟨l, w⟩ => gapWeight_eq_wsplit u Mi V U w

/-- The coordinates of the word of `U Mi V` with those of `Mi` removed, through the split coordinates. -/
theorem gapDrop_eq_wsplit {ι : Type} (Mi V : List ι) : ∀ (U : List ι) (w : WL (zw (U ++ (Mi ++ V)).length)),
    gapDrop M xfer roots conj keep positive d hpc Mi V U w =
      (wsplit M xfer roots conj keep positive d hpc U V).symm
        ((wsplit M xfer roots conj keep positive d hpc U (Mi ++ V) w).1,
          (wsplit M xfer roots conj keep positive d hpc Mi V
            (wsplit M xfer roots conj keep positive d hpc U (Mi ++ V) w).2).2)
  | [], w => arcProduct_gapDropI M xfer roots conj keep positive d hpc V Mi w
  | y :: U, ⟨l, w⟩ => by
    change (l, gapDrop M xfer roots conj keep positive d hpc Mi V U w) = _
    rw [gapDrop_eq_wsplit Mi V U w]
    rfl

set_option maxHeartbeats 1000000 in
/-- **The unit inserted in the gap is the value of a placement**: `(1_U ⊗_𝒩 u_{Mi} ⊗_𝒩 1_V) x = ι x`. -/
theorem placeMid_unit_mulVec (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (U Mi V : List (Cs.X pieceSort)) (x : LL k (zw (U ++ V).length) → ℂ) :
    placeMid M xfer roots conj keep positive d lxfer hpc R U Mi V
        (vc (zw Mi.length) (chartPure (frobRegAlg R).unit (Su u Mi.length))) *ᵥ x =
      insUnit M xfer roots conj keep positive d hpc u U Mi V x := by
  have h1 : ∀ X : List (LiftObj M xfer roots conj keep positive d hpc),
      (1 : Matrix (LL k X) (LL k X) ℂ) = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (1 : Matrix (WL X) (WL X) ℂ) :=
    fun X => Matrix.one_kronecker_one.symm
  unfold placeMid
  rw [chart_vecCol_pure, h1 (zw V.length), liftWordProd_one_kron_both, h1 (zw U.length), liftWordProd_one_kron_both]
  funext ⟨i, w⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, liftCast, Equiv.cast_apply]
  rw [liftL_cast_apply M xfer roots conj keep positive d hpc (zeroWord_split3 M xfer roots conj keep positive d hpc U Mi V),
    Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by
    rw [liftL_cast_apply M xfer roots conj keep positive d hpc
      (zeroWord_split2 M xfer roots conj keep positive d hpc U V) j y]).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun y _ => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hj), zero_mul, zero_mul]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  rw [← (wsplit M xfer roots conj keep positive d hpc U V).symm.sum_comp, Fintype.sum_prod_type]
  simp only [wordTensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [wordAppend_cast_split3, arcProduct_wordAppend_cast]
  refine (Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by
    rw [wordAppend_cast_split2, Equiv.apply_symm_apply]).trans ?_
  simp only [wordAppend_nil_apply, Matrix.one_apply, Matrix.of_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [insUnit, gapWeight_eq_wsplit, gapDrop_eq_wsplit]


/-- A map of the lifts of words read on words equal to its own is a map of the lifts. -/
theorem isWordLiftMap_submatrix_liftCast {X X' Y Y' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (h : X' = X) (h' : Y' = Y) {g : Matrix (LL k X) (LL k Y) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (g.submatrix (liftCast M xfer roots conj keep positive d hpc h) (liftCast M xfer roots conj keep positive d hpc h')) := by
  subst h
  subst h'
  exact hg

/-- The left action of `𝒩` passes the insertion of the unit. -/
theorem wordLeft_mulVec_insUnit (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (U Mi V : List (Cs.X pieceSort)) (z : Fin k → ℂ) (x : LL k (zw (U ++ V).length) → ℂ) :
    Lf (zw (U ++ (Mi ++ V)).length) z *ᵥ insUnit M xfer roots conj keep positive d hpc u U Mi V x =
      insUnit M xfer roots conj keep positive d hpc u U Mi V (Lf (zw (U ++ V).length) z *ᵥ x) := by
  funext ⟨i, w⟩
  simp only [insUnit, wordLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

include hfl in
/-- **The vector `ι x` of a map of the calculus with the unit inserted is the vector of a map of the calculus**
(Lemma 15.76): `(L_e ⊗ 1)(1_U ⊗_𝒩 u_{Mi} ⊗_𝒩 1_V) h`. -/
theorem insUnit_realise {e : Fin k → ℂ} (hc : Cp e) (U Mi V : List (Cs.X pieceSort))
    {h : Matrix (LL k (zw (U ++ V).length)) (LL k []) ℂ} (hh : h ∈ (Kc e).maps [] (zw (U ++ V).length)) :
    ∃ A ∈ (Kc e).maps [] (zw (U ++ (Mi ++ V)).length),
      Uv A = insUnit M xfer roots conj keep positive d hpc (uF) U Mi V (Uv h) := by
  set P := placeMid M xfer roots conj keep positive d lxfer hpc R U Mi V
    (vc (zw Mi.length) (chartPure (frobRegAlg R).unit (Su (uF) Mi.length)))
  have hP : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R P :=
    isWordLiftMap_submatrix_liftCast M xfer roots conj keep positive d lxfer hpc hper R _ _
      (isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R
        (isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R _)
        (isWordLiftMap_liftWordProd M xfer roots conj keep positive d lxfer hpc hper R
          (chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl Mi.length)
          (isWordLiftMap_one M xfer roots conj keep positive d lxfer hpc hper R _)))
  refine ⟨Lf (zw (U ++ (Mi ++ V)).length) e * P * h,
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hh
      (Submodule.subset_span ⟨P, hP, rfl⟩), ?_⟩
  have hcut : Lf (zw (U ++ V).length) e *ᵥ Uv h = Uv h := by
    unfold mapUnitVec
    rw [Matrix.mulVec_mulVec, cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hh]
  change (Lf (zw (U ++ (Mi ++ V)).length) e * P * h) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change Lf (zw (U ++ (Mi ++ V)).length) e *ᵥ (P *ᵥ Uv h) = _
  rw [placeMid_unit_mulVec, wordLeft_mulVec_insUnit, hcut]

include hU hml in
/-- **The product, in the algebra of a string, of the vectors of two maps of the calculus at a cut is the vector of
a map of the calculus** (Lemma 15.75 (T2e), *the algebra of a string*): its chart is the product of the charts. -/
theorem chart_product_realise {e : Fin k → ℂ} (hc : Cp e)
    (he : LA e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (hRL : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc),
      wordRight M xfer roots conj keep positive d lxfer hpc R W e = Lf W e)
    (xs : List (Cs.X pieceSort)) {A B : Matrix (LL k (zw xs.length)) (LL k []) ℂ}
    (hA : A ∈ (Kc e).maps [] (zw xs.length)) (hB : B ∈ (Kc e).maps [] (zw xs.length)) :
    ∃ h ∈ (Kc e).maps [] (zw xs.length), Ch e xs (Uv h) = Ch e xs (Uv A) * Ch e xs (Uv B) := by
  have hvA := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hA
  have hvB := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc.1 hB
  refine ⟨strProdMap M xfer roots conj keep positive d lxfer hpc R e (ml * Uᴴ) xs.length * LWP A B,
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 hRL hA hB)
      (chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R hU hml e _), ?_⟩
  have hprod := strProdMap_vecCol M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 (ml * Uᴴ)
    xs.length (v := Uv A) (w := Uv B) (by rw [hvA]; exact hA) (by rw [hvB]; exact hB)
  rw [hvA, hvB] at hprod
  rw [show Uv (strProdMap M xfer roots conj keep positive d lxfer hpc R e (ml * Uᴴ) xs.length * LWP A B) =
      liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R xs.length)
        (stringMul M xfer roots conj keep positive d hpc (ml * Uᴴ) xs.length) (Uv A) (Uv B) from by
      rw [hprod]; exact vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R _ _]
  exact (chart_physical_rep_mul M xfer roots conj keep positive d lxfer hpc R hU hml hc he xs (Uv A) (Uv B)).symm


/-- **The enclosure at the operators of the arcs** (Lemma 15.76, the proof): for systems of arcs `f` on `U V` and `g`
on `Mi`, a cut `e` reaching `ẽ` after `U` (`eT_U = T_U ẽ`), `J = 1_U ⊗ (T_{Mi} g) ⊗ 1_V`, an operator `C` on
`U Mi V` absorbing `(L_e ⊗ 1) T` with `J D = C J` for `D = (L_e ⊗ 1) T_{UV} (f f^*) T_{UV}`, the operator `C` followed
by the chart `(L_e ⊗ 1) T (1_U ⊗_𝒩 (K ⊗ 1) T_{Mi V}) T` of `u_U ⊗ τ(h_g ⊗ u_V)`, `K = (L_ẽ ⊗ 1) T_{Mi} (g g^*) T_{Mi}`,
is `(L_e ⊗ 1) T (F F^*) T` for `F = (1_U ⊗ g ⊗ 1_V) f`. -/
theorem enclose_chart_eq (U Mi V : List (Cs.X pieceSort)) {e e' : Fin k → ℂ} (hc : Cp e) (hc' : Cp e')
    (hT1 : (LA e ⊗ₖ (1 : Matrix ((Tn) U.length) ((Tn) U.length) ℂ)) * PS U = PS U * Nr U.length e')
    (f : Matrix (Fin k × (Tn) (U ++ V).length) (Fin k × (Tn) 0) ℂ)
    (g : Matrix (Fin k × (Tn) Mi.length) (Fin k × (Tn) 0) ℂ)
    (hgR : RightLinStr (cP) (frobRegAlg R) (A := Mi) (B := []) g) (hgL : LeftLinStr (frobRegAlg R) (A := Mi) (B := []) g)
    (C : Matrix (Fin k × (Tn) (U ++ (Mi ++ V)).length) (Fin k × (Tn) (U ++ (Mi ++ V)).length) ℂ)
    (D : Matrix (Fin k × (Tn) (U ++ V).length) (Fin k × (Tn) (U ++ V).length) ℂ)
    (hC : C * ((LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ (Mi ++ V)).length) ((Tn) (U ++ (Mi ++ V)).length) ℂ)) *
      PS (U ++ (Mi ++ V))) = C)
    (hCJ : insJM (cP) U Mi V (PS Mi * g) * D = C * insJM (cP) U Mi V (PS Mi * g))
    (hD : D * PS (U ++ V) = D)
    (hDf : D = (LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ V).length) ((Tn) (U ++ V).length) ℂ)) * PS (U ++ V) * (f * fᴴ) *
      PS (U ++ V)) :
    C * ((LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ (Mi ++ V)).length) ((Tn) (U ++ (Mi ++ V)).length) ℂ)) *
        PS (U ++ (Mi ++ V)) *
        OT (Mi ++ V) U ((((LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) * PS Mi * (g * gᴴ) * PS Mi) ⊗ₖ
          (1 : Matrix ((Tn) V.length) ((Tn) V.length) ℂ)).submatrix (numSplit Mi V) (numSplit Mi V) * PS (Mi ++ V)) *
        PS (U ++ (Mi ++ V))) =
      (LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ (Mi ++ V)).length) ((Tn) (U ++ (Mi ++ V)).length) ℂ)) * PS (U ++ (Mi ++ V)) *
        (placeInside (cP) U Mi V g * f * (placeInside (cP) U Mi V g * f)ᴴ) * PS (U ++ (Mi ++ V)) := by
  have hcu := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set T := PS (U ++ (Mi ++ V))
  set TUV := PS (U ++ V)
  set P := PS (Mi ++ V)
  set TU := PS U
  set TM := PS Mi
  set L := LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ (Mi ++ V)).length) ((Tn) (U ++ (Mi ++ V)).length) ℂ)
  set a := TM * g
  set J := insJM (cP) U Mi V a
  have hTh : Tᴴ = T := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R _
  have hTUVh : TUVᴴ = TUV := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R _
  have hTMh : TMᴴ = TM := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R _
  have hTL : T * L = L * T := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R _ e
  have hTT : T * T = T := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R _
  have hPP : P * P = P := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R _
  have hRa : RightLinStr (cP) (frobRegAlg R) (A := Mi) (B := []) a :=
    RightLinStr.mul (pieceString_rightLinStr M xfer roots conj keep positive d lxfer hpc R Mi) hgR
  have hLa : LeftLinStr (frobRegAlg R) (A := Mi) (B := []) a := by
    intro z
    change _ * (TM * g) = (TM * g) * _
    rw [← Matrix.mul_assoc, ← chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R Mi z,
      Matrix.mul_assoc, hgL z, Matrix.mul_assoc]
  have hΘa : TM * a = a := by
    change TM * (TM * g) = TM * g
    rw [← Matrix.mul_assoc, chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R Mi]
  -- `C` absorbs the cut, the string and the right action of `ẽ` after `U`
  have hCT : C * T = C := by
    rw [← hC, Matrix.mul_assoc, Matrix.mul_assoc, hTT]
  have hCL : C * L = C := by
    calc C * L = C * T * L := by rw [hCT]
      _ = C * (L * T) := by rw [Matrix.mul_assoc, hTL]
      _ = C := hC
  have hTsplit : T = QA (Mi ++ V) U P * placeHead (cP) U U (Mi ++ V) TU :=
    pieceString_append_after M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V)
  have hQPT : QA (Mi ++ V) U P * T = T := by
    rw [hTsplit, ← Matrix.mul_assoc, arcProduct_qAfter_mul, hPP]
  have hLU : L = placeHead (cP) U U (Mi ++ V) (LA e ⊗ₖ (1 : Matrix ((Tn) U.length) ((Tn) U.length) ℂ)) :=
    arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V) e
  have hQL : QA (Mi ++ V) U P * L = L * QA (Mi ++ V) U P := by
    rw [hLU]
    exact qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V)
      (rightLinStr_of_numRight M xfer roots conj keep positive d lxfer hpc R
        (fun w => (numRightString_leftLinear M xfer roots conj keep positive d lxfer hpc R U.length w e).symm))
      (fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (Mi ++ V) z).symm)
  have hCNr : C * placeHead (cP) U U (Mi ++ V) (Nr U.length e') = C := by
    have h1 : placeHead (cP) U U (Mi ++ V) TU * placeHead (cP) U U (Mi ++ V) (Nr U.length e') =
        L * placeHead (cP) U U (Mi ++ V) TU := by
      change placeBetween (cP) [] U U (Mi ++ V) TU * placeBetween (cP) [] U U (Mi ++ V) (Nr U.length e') = _
      rw [placeBetween_mul hcu.2, ← hT1, hLU]
      exact (placeBetween_mul hcu.2 [] U U U (Mi ++ V) _ _).symm
    calc C * placeHead (cP) U U (Mi ++ V) (Nr U.length e')
        = C * QA (Mi ++ V) U P * (placeHead (cP) U U (Mi ++ V) TU *
            placeHead (cP) U U (Mi ++ V) (Nr U.length e')) := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc C, ← hTsplit, hCT]
      _ = C * (QA (Mi ++ V) U P * L) * placeHead (cP) U U (Mi ++ V) TU := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = C * L * T := by rw [hQL, hTsplit]; simp only [Matrix.mul_assoc]
      _ = C := by rw [hCL, hCT]
  -- the chart of `u_U ⊗ τ(h_g ⊗ u_V)` placed after `C`
  have hK : (LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) * TM * (g * gᴴ) * TM =
      (LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) * (a * aᴴ) := by
    change _ = _ * (TM * g * (TM * g)ᴴ)
    rw [Matrix.conjTranspose_mul, hTMh]; simp only [Matrix.mul_assoc]
  have hpK : (((LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) * TM * (g * gᴴ) * TM) ⊗ₖ
      (1 : Matrix ((Tn) V.length) ((Tn) V.length) ℂ)).submatrix (numSplit Mi V) (numSplit Mi V) =
      (LA e' ⊗ₖ (1 : Matrix ((Tn) (Mi ++ V).length) ((Tn) (Mi ++ V).length) ℂ)) *
        placeHead (cP) Mi Mi V (a * aᴴ) := by
    rw [hK, arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R Mi V e']
    exact (placeBetween_mul hcu.2 [] Mi Mi Mi V _ _).symm
  have hQaa : QA (Mi ++ V) U (placeHead (cP) Mi Mi V (a * aᴴ)) = J * Jᴴ := by
    rw [insJM_mul_adj hcu.2, placeBetween_eq_oneTensorStr M xfer roots conj keep positive d lxfer hpc R Mi V _ U,
      oneTensorStr_eq_qAfter]
    rfl
  have hTJ : T * J = J * TUV :=
    pieceString_insJM M xfer roots conj keep positive d lxfer hpc R Mi V a hRa hLa hΘa U
  have hJT : Jᴴ * T = TUV * Jᴴ := by
    have h := congrArg Matrix.conjTranspose hTJ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTh, hTUVh] at h
  have hLHS : C * (L * T * OT (Mi ++ V) U ((((LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) * TM *
      (g * gᴴ) * TM) ⊗ₖ (1 : Matrix ((Tn) V.length) ((Tn) V.length) ℂ)).submatrix (numSplit Mi V) (numSplit Mi V) * P) *
      T) = J * D * Jᴴ := by
    rw [oneTensorStr_eq_qAfter, hpK, ← arcProduct_qAfter_mul, ← arcProduct_qAfter_mul,
      qAfter_leftMul_central M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V) hc'.1, hQaa]
    calc C * (L * T * (placeHead (cP) U U (Mi ++ V) (Nr U.length e') * (J * Jᴴ) * QA (Mi ++ V) U P) * T)
        = (C * (L * T)) * placeHead (cP) U U (Mi ++ V) (Nr U.length e') * (J * Jᴴ) * (QA (Mi ++ V) U P * T) := by
          simp only [Matrix.mul_assoc]
      _ = C * J * (Jᴴ * T) := by rw [hC, hCNr, hQPT]; simp only [Matrix.mul_assoc]
      _ = J * (D * TUV) * Jᴴ := by rw [hJT, ← Matrix.mul_assoc, ← hCJ]; simp only [Matrix.mul_assoc]
      _ = J * D * Jᴴ := by rw [hD]
  -- the operator of the arcs
  have hTpI : T * placeInside (cP) U Mi V g = T * J := by
    change T * placeBetween (cP) U Mi [] V g = T * placeBetween (cP) U Mi [] V (TM * g)
    rw [← placeBetween_mul hcu.2 U Mi Mi [] V TM g, ← Matrix.mul_assoc,
      pieceString_mul_placeBetween_mid M xfer roots conj keep positive d lxfer hpc R U Mi V]
  have hpIT : (placeInside (cP) U Mi V g)ᴴ * T = Jᴴ * T := by
    have h := congrArg Matrix.conjTranspose hTpI
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTh] at h
  have hLJ : L * J = J * (LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ V).length) ((Tn) (U ++ V).length) ℂ)) :=
    LeftLinStr.placeBetween hcu (carrierPass_leftMul_conj_comm R _) U V hLa e
  rw [hLHS, hDf]
  calc J * ((LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ V).length) ((Tn) (U ++ V).length) ℂ)) * TUV * (f * fᴴ) * TUV) * Jᴴ
      = L * (T * J) * (f * fᴴ) * (TUV * Jᴴ) := by
        rw [hTJ, ← Matrix.mul_assoc L J, hLJ]; simp only [Matrix.mul_assoc]
    _ = L * (T * placeInside (cP) U Mi V g) * (f * fᴴ) * ((placeInside (cP) U Mi V g)ᴴ * T) := by
        rw [hTpI, hpIT, hJT]
    _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]


/-- **An enclosed system of arcs vanishing on the cut reached after `U` gives zero** (Lemma 15.76, the proof): if
`T_{Mi} g` vanishes on the cut `ẽ` reached after `U`, then `(L_e ⊗ 1) T (1_U ⊗ g ⊗ 1_V) = 0`. -/
theorem enclose_zero (U Mi V : List (Cs.X pieceSort)) {e e' : Fin k → ℂ} (hc' : Cp e')
    (hT1 : (LA e ⊗ₖ (1 : Matrix ((Tn) U.length) ((Tn) U.length) ℂ)) * PS U = PS U * Nr U.length e')
    (f : Matrix (Fin k × (Tn) (U ++ V).length) (Fin k × (Tn) 0) ℂ)
    (g : Matrix (Fin k × (Tn) Mi.length) (Fin k × (Tn) 0) ℂ)
    (hgL : LeftLinStr (frobRegAlg R) (A := Mi) (B := []) g)
    (h0 : PS Mi * g * (LA e' ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = 0) :
    (LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ (Mi ++ V)).length) ((Tn) (U ++ (Mi ++ V)).length) ℂ)) * PS (U ++ (Mi ++ V)) *
        (placeInside (cP) U Mi V g * f * (placeInside (cP) U Mi V g * f)ᴴ) * PS (U ++ (Mi ++ V)) = 0 := by
  have hcu := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  set T := PS (U ++ (Mi ++ V))
  set P := PS (Mi ++ V)
  set TU := PS U
  set L := LA e ⊗ₖ (1 : Matrix ((Tn) (U ++ (Mi ++ V)).length) ((Tn) (U ++ (Mi ++ V)).length) ℂ)
  set L' := LA e' ⊗ₖ (1 : Matrix ((Tn) (Mi ++ V).length) ((Tn) (Mi ++ V).length) ℂ)
  have hLT : L * T = placeHead (cP) U U (Mi ++ V) TU * QA (Mi ++ V) U L' * QA (Mi ++ V) U P := by
    rw [show T = placeHead (cP) U U (Mi ++ V) TU * QA (Mi ++ V) U P from
      pieceString_append M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V),
      qAfter_leftMul_central M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V) hc'.1, ← Matrix.mul_assoc,
      show L = placeHead (cP) U U (Mi ++ V) (LA e ⊗ₖ (1 : Matrix ((Tn) U.length) ((Tn) U.length) ℂ)) from
        arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R U (Mi ++ V) e]
    congr 1
    unfold placeHead
    rw [placeBetween_mul hcu.2, placeBetween_mul hcu.2, hT1]
  have hPL : QA (Mi ++ V) U L' * QA (Mi ++ V) U P = QA (Mi ++ V) U P * QA (Mi ++ V) U L' := by
    rw [arcProduct_qAfter_mul, arcProduct_qAfter_mul,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (Mi ++ V) e']
  have hL'J : QA (Mi ++ V) U L' * placeInside (cP) U Mi V (PS Mi * g) = 0 := by
    rw [show L' = placeHead (cP) Mi Mi V (LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) from
        arcProduct_leftMul_placeHead M xfer roots conj keep positive d lxfer hpc R Mi V e',
      show QA (Mi ++ V) U (placeHead (cP) Mi Mi V (LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ))) =
        placeBetween (cP) U Mi Mi V (LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) from by
          rw [placeBetween_eq_oneTensorStr M xfer roots conj keep positive d lxfer hpc R Mi V _ U,
            oneTensorStr_eq_qAfter]; rfl]
    change placeBetween (cP) U Mi Mi V _ * placeBetween (cP) U Mi [] V (PS Mi * g) = 0
    rw [placeBetween_mul hcu.2]
    have ha : (LA e' ⊗ₖ (1 : Matrix ((Tn) Mi.length) ((Tn) Mi.length) ℂ)) * (PS Mi * g) = 0 := by
      rw [← Matrix.mul_assoc, ← chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R Mi e',
        Matrix.mul_assoc, hgL e', ← Matrix.mul_assoc, h0]
    rw [ha]
    simpa using placeBetween_smul (c := cP) (0 : ℂ) U Mi [] V 0
  have hTpI : T * placeInside (cP) U Mi V g = T * placeInside (cP) U Mi V (PS Mi * g) := by
    change T * placeBetween (cP) U Mi [] V g = T * placeBetween (cP) U Mi [] V (PS Mi * g)
    rw [← placeBetween_mul hcu.2 U Mi Mi [] V (PS Mi) g, ← Matrix.mul_assoc,
      pieceString_mul_placeBetween_mid M xfer roots conj keep positive d lxfer hpc R U Mi V]
  have hz : L * T * placeInside (cP) U Mi V g = 0 := by
    rw [Matrix.mul_assoc, hTpI, ← Matrix.mul_assoc, hLT, Matrix.mul_assoc _ (QA (Mi ++ V) U L'), hPL]
    simp only [Matrix.mul_assoc]
    rw [hL'J, Matrix.mul_zero, Matrix.mul_zero]
  calc L * T * (placeInside (cP) U Mi V g * f * (placeInside (cP) U Mi V g * f)ᴴ) * T
      = (L * T * placeInside (cP) U Mi V g) * (f * (placeInside (cP) U Mi V g * f)ᴴ * T) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hz, Matrix.zero_mul]

/-! ### The vector of a system of arcs enclosing another -/

include hfl hu hB hdd hcl honto hU hml in
/-- **The vector of a system of arcs enclosing another** (Lemma 15.76, the proof): along a chain of cuts from a cut `e`
through `U Mi V`, with `ẽ` the cut reached after `U`, the vector at `e` of `(1_U ⊗ g ⊗ 1_V) f` is the product, in the
algebra of the string, of the vector of `f` at `e` with the unit inserted on `Mi` and of the unit of `U` beside the
map at `e` transported to the vector of `g` at `ẽ` beside the unit of `V`; the arcs `g` close at `ẽ`
(`T_{Mi} g ẽ ≠ 0` returns the cut), and otherwise the vector is zero. -/
theorem arcVecEnclose_of_cut {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ z, Sc z →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O) :
    ArcVecEnclose M xfer roots conj keep positive d lxfer hpc hper R O Sc := by
  intro U V Mi f g hf hg hcf hcg kk e e'' he hch
  obtain ⟨e', hchU, hchMV⟩ := wordChain_append_split M xfer roots conj keep positive d lxfer hpc R O (Mi ++ V) U e e'' hch
  obtain ⟨e₂, hchMi, hchV⟩ := wordChain_append_split M xfer roots conj keep positive d lxfer hpc R O V Mi e' e'' hchMV
  obtain ⟨kk', he'⟩ := wordChain_end_cut M xfer roots conj keep positive d lxfer hpc R O U he hchU
  have hc : Cp e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hc' : Cp e' := ⟨he'.1.1, he'.2.2.1, he'.2.1⟩
  have heR := ((inNumberedC_algebra M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) R O).2.2.2.2.2.2.2 e he.1 (Z₀)).symm
  have hRL := wordRight_eq_wordLeft_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R he.1
  have hRL' := wordRight_eq_wordLeft_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R he'.1
  obtain ⟨hgR, hgL⟩ := arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R
    (fun z hz => (hSc z hz).1) hg
  have hT1U := pieceString_cutChain M xfer roots conj keep positive d lxfer hpc R U e e' hc
    (cutChain_of_wordChain M xfer roots conj keep positive d lxfer hpc R U e e' hchU)
  by_cases h0 : PS Mi * g * (LA e' ⊗ₖ (1 : Matrix ((Tn) 0) ((Tn) 0) ℂ)) = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [enclose_zero M xfer roots conj keep positive d lxfer hpc R U Mi V hc' hT1U f g hgL h0]
    unfold mapUnitVec
    rw [Matrix.zero_mulVec, chart_string_eq_uncut, map_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
  have he₂ : e₂ = e' := wordChain_closed_of_arc M xfer roots conj keep positive d lxfer hpc R O he' hchMi g hgR hgL h0
  subst he₂
  have hchUV := wordChain_append_join M xfer roots conj keep positive d lxfer hpc R O V U e e₂ e'' hchU hchV
  obtain ⟨hf_, hhf, hcf'⟩ := hcf he hchUV
  obtain ⟨hg_, hhg, hcg'⟩ := hcg he' hchMi
  obtain ⟨A, hA, hUA⟩ := insUnit_realise M xfer roots conj keep positive d lxfer hpc hper R hfl hc U Mi V hhf
  -- the vector of `g` at `ẽ` beside the unit of `V`
  set uV := vc (zw V.length) (chartPure (frobRegAlg R).unit (Su (uF) V.length))
  have huV : Lf (zw V.length) e₂ * uV ∈ (Kc e₂).maps [] (zw V.length) :=
    Submodule.subset_span ⟨_, chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl
      V.length, rfl⟩
  set b := (LWP hg_ (Lf (zw V.length) e₂ * uV)).submatrix (ZC Mi V) id
  have hb : b ∈ (Kc e₂).maps [] (zw (Mi ++ V).length) :=
    arcProduct_calc_cast_mem M xfer roots conj keep positive d lxfer hpc hper R
      (zw_append M xfer roots conj keep positive d lxfer hpc Mi V)
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc'.2.1 hc'.1 hRL' hhg huV)
  have hvg := vecCol_mapUnitVec_of_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R hc'.1 hhg
  have hUb : Uv b = tailUnitVec M xfer roots conj keep positive d hpc (uF) Mi V (Uv hg_) := by
    have hxr : ∀ w, vc (zw Mi.length) (Uv hg_) * wordRight M xfer roots conj keep positive d lxfer hpc R [] w =
        wordRight M xfer roots conj keep positive d lxfer hpc R (zw Mi.length) w * vc (zw Mi.length) (Uv hg_) := by
      intro w; rw [hvg]; exact cutLiftCalc_comm_wordRight M xfer roots conj keep positive d lxfer hpc hper R hhg w
    have hxe : Lf (zw Mi.length) e₂ * vc (zw Mi.length) (Uv hg_) = vc (zw Mi.length) (Uv hg_) := by
      rw [hvg]; exact cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc'.2.1 hhg
    have h1 := liftWordProd_vecCol_cut M xfer roots conj keep positive d lxfer hpc R e₂ (Uv hg_)
      (chartPure (frobRegAlg R).unit (Su (uF) V.length)) hxr hxe
    rw [hvg] at h1
    change Uv ((LWP hg_ (Lf (zw V.length) e₂ * uV)).submatrix (ZC Mi V) id) = _
    rw [h1]
    exact mapUnitVec_prod_unit_right M xfer roots conj keep positive d lxfer hpc R (uF) Mi V hg_
  -- the map at `e` transported to `b` along `U`, beside the unit of `U`
  obtain ⟨g', hg', hr⟩ := strW_surj M xfer roots conj keep positive d lxfer hpc hper R (O := O)
    (hsurj [] (zw (Mi ++ V).length)) U e e₂ hc hchU b hb
  set uU := vc (zw U.length) (chartPure (frobRegAlg R).unit (Su (uF) U.length))
  have huU : Lf (zw U.length) e * uU ∈ (Kc e).maps [] (zw U.length) :=
    Submodule.subset_span ⟨_, chart_string_unit_col_lift M xfer roots conj keep positive d lxfer hpc hper R hfl
      U.length, rfl⟩
  set B' := (LWP (Lf (zw U.length) e * uU) g').submatrix (ZC U (Mi ++ V)) id
  have hB' : B' ∈ (Kc e).maps [] (zw (U ++ (Mi ++ V)).length) :=
    arcProduct_calc_cast_mem M xfer roots conj keep positive d lxfer hpc hper R
      (zw_append M xfer roots conj keep positive d lxfer hpc U (Mi ++ V))
      (cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1 hRL huU hg')
  have hUB : Uv B' = insUnit M xfer roots conj keep positive d hpc (uF) [] U (Mi ++ V) (Uv g') :=
    mapUnitVec_prod_unit_left M xfer roots conj keep positive d lxfer hpc hper R (uF) hc.2.1 U (Mi ++ V) hg'
  obtain ⟨h, hh, hchart⟩ := chart_product_realise M xfer roots conj keep positive d lxfer hpc hper R hU hml hc heR hRL
    (U ++ (Mi ++ V)) hA hB'
  refine ⟨h, hh, ?_⟩
  rw [hchart, hUA, hUB,
    chart_insert_chain M xfer roots conj keep positive d lxfer hpc hper R hu hB U (Mi ++ V) O hdd hcl honto hc hchU hg' hb hr,
    hUb, pieceStringChart_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB e₂ Mi V (Uv hg_), hcg']
  -- the gap law for the arcs `T_{Mi} g`
  have hRa : RightLinStr (cP) (frobRegAlg R) (A := Mi) (B := []) (PS Mi * g) :=
    RightLinStr.mul (pieceString_rightLinStr M xfer roots conj keep positive d lxfer hpc R Mi) hgR
  have hLa : LeftLinStr (frobRegAlg R) (A := Mi) (B := []) (PS Mi * g) := by
    intro z
    rw [← Matrix.mul_assoc, ← chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R Mi z,
      Matrix.mul_assoc, hgL z, Matrix.mul_assoc]
  have hΘa : PS Mi * (PS Mi * g) = PS Mi * g := by
    rw [← Matrix.mul_assoc, chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R Mi]
  have harc := wordArcCoeff_of_arcPassLift M xfer roots conj keep positive d lxfer hpc R Mi V (PS Mi * g)
    (ArcPassLift.mul M xfer roots conj keep positive d lxfer hpc (partCFamily M xfer roots conj keep positive d hpc) R
      (pieceString_arcPassLift M xfer roots conj keep positive d lxfer hpc R Mi)
      (arcSystemM_printed_liftPass M xfer roots conj keep positive d lxfer hpc R O hSc hg))
  have hCJ := gap_chart M xfer roots conj keep positive d lxfer hpc R hu hB Mi V (PS Mi * g) hRa hLa hΘa harc e U (Uv hf_)
  have hD : Ch e (U ++ V) (Uv hf_) * PS (U ++ V) = Ch e (U ++ V) (Uv hf_) := by
    unfold pieceStringChart
    rw [Matrix.mul_assoc, chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R (U ++ V)]
  exact enclose_chart_eq M xfer roots conj keep positive d lxfer hpc R U Mi V hc hc' hT1U f g hgR hgL _ _
    (chart_mul_cutString M xfer roots conj keep positive d lxfer hpc R hc heR _ _) hCJ hD hcf'

end SymPlGH.Paper.Section15Steps
