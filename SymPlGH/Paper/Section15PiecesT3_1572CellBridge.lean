module

public import SymPlGH.Paper.Section15PiecesT3_1572AtCellsInputs
public import SymPlGH.Paper.Section15PiecesChartRegularLetterUnitCol
public import SymPlGH.Paper.Section15PiecesLiftGenerators

/-!
# Lemma 15.76 ((T3) insertion): the placed operators of the reading of (T2e)

* `placeBetween_eq_oneTensorStr`: an operator `X` on the lift of `T_I` placed between `T₁` and `T₂` is
  `1_{T₁} ⊗_𝒩 (X ⊗ 1_{T₂})`;
* `vecCol_unit_append`: the column of the unit of `𝖠₀` on the word of `A B` is the product over `𝒩` of the columns
  of the units on the words of `A` and of `B`;
* `placeMid_mul_vecCol_unit`: the column of `ι x` for the unit `x` of `𝖠₀` on `T₁ T₂` is `u₁ ⊗_𝒩 g ⊗_𝒩 u₂`;
* `insVec_unit_eq`: `x′` inserted in the gap of the unit is the value at the unit of `u₁ ⊗_𝒩 (x′ ⊗_𝒩 u₂)`;
* `insVec_unit_chart_of_display`: the display of (T3) from the display of (T2e);
* `transport_vecCol_unit`: the transport of `z ⊗_𝒩 u₂` is `x′ ⊗_𝒩 u₂`.

Paper: Lemma 15.76, the proof; Lemma 15.75 (T2e).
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **An operator placed between two strings is placed after the first** (Lemma 15.76, the proof): for an operator
`X` on the lift of `T_I`, `1_{T₁} ⊗ X ⊗ 1_{T₂} = 1_{T₁} ⊗_𝒩 (X ⊗ 1_{T₂})`, the algebra `𝒩` carried past the doubled
wires of `T₁` by its passage. -/
theorem placeBetween_eq_oneTensorStr (TI T₂ : List (Cs.X pieceSort))
    (X : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord TI.length)) ℂ) :
    ∀ T₁ : List (Cs.X pieceSort),
      placeBetween (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI TI T₂ X =
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          ((X ⊗ₖ (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)).submatrix
            (numSplit TI T₂) (numSplit TI T₂))
  | [] => rfl
  | _ :: T₁ => by
    rw [placeBetween, oneTensorStr, ← placeBetween_eq_oneTensorStr TI T₂ X T₁]
    rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "vc" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

/-- A cast of the coordinates of a word along an equality of words, on a coordinate with a first letter. -/
theorem wordL_cast_cons_of_eq (B : LO) {X Y : List LO} (h : X = Y) (h' : B :: X = B :: Y) (l : B.L) (w : WL X) :
    (cast (congrArg (fun U => WL U) h') ((l, w) : WL (B :: X)) : WL (B :: Y)) =
      ((l, cast (congrArg (fun U => WL U) h) w) : B.L × WL Y) := by
  subst h
  rfl

/-- A cast of the coordinates of a lift along an equality of words keeps the numbering. -/
theorem liftL_cast_apply {X Y : List LO} (h : X = Y) (i : Fin k) (w : WL X) :
    (cast (congrArg (fun U => LL k U) h) ((i, w) : LL k X) : LL k Y) = (i, cast (congrArg (fun U => WL U) h) w) := by
  subst h
  rfl

/-- **The coordinates of the word of `A B`, cast to the concatenation of the words, split**, for `A` with a first
letter: the first letter, then the split coordinates of the rest. -/
theorem wordAppend_cast_cons (B A : List (Cs.X pieceSort)) (y : Cs.X pieceSort)
    (l : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) (w : WL (zw (A ++ B).length)) :
    wordAppend M xfer roots conj keep positive d hpc (zw (y :: A).length) (zw B.length)
        (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc (y :: A) B))
          ((l, w) : WL (zw ((y :: A) ++ B).length))) =
      ((l, (wordAppend M xfer roots conj keep positive d hpc (zw A.length) (zw B.length)
          (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w)).1),
        (wordAppend M xfer roots conj keep positive d hpc (zw A.length) (zw B.length)
          (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w)).2) := by
  rw [show (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc (y :: A) B))
      ((l, w) : WL (zw ((y :: A) ++ B).length)) : WL (zw (y :: A).length ++ zw B.length)) =
      ((l, cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w) :
        (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L × WL (zw A.length ++ zw B.length)) from
    wordL_cast_cons_of_eq M xfer roots conj keep positive d hpc _ (zw_append M xfer roots conj keep positive d lxfer hpc A B)
      (zw_append M xfer roots conj keep positive d lxfer hpc (y :: A) B) l w]
  rfl

/-- **The unit of `𝖠₀` on the word of `A B`** at coordinates cast to the concatenation of the words is the product of
the units on the two words. -/
theorem stringUnitVec_cast_append (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (B : List (Cs.X pieceSort)) : ∀ (A : List (Cs.X pieceSort)) (w : WL (zw (A ++ B).length)),
    Su u (A ++ B).length w =
      Su u A.length (wordAppend M xfer roots conj keep positive d hpc (zw A.length) (zw B.length)
          (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w)).1 *
        Su u B.length (wordAppend M xfer roots conj keep positive d hpc (zw A.length) (zw B.length)
          (cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w)).2
  | [], w => by
    change Su u B.length w = 1 * Su u B.length w
    rw [one_mul]
  | y :: A, ⟨l, w⟩ => by
    rw [wordAppend_cast_cons M xfer roots conj keep positive d lxfer hpc B A y l w]
    change u l * Su u (A ++ B).length w = (u l * _) * _
    rw [stringUnitVec_cast_append u B A w, mul_assoc]

/-- **The column of the unit of `𝖠₀` on the word of `A B`** is the product over `𝒩` of the columns of the units on
the words of `A` and of `B`. -/
theorem vecCol_unit_append (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (A B : List (Cs.X pieceSort)) :
    (vc (zw (A ++ B).length) (chartPure (frobRegAlg R).unit (Su u (A ++ B).length))).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc A B))).symm id =
      LWP (vc (zw A.length) (chartPure (frobRegAlg R).unit (Su u A.length)))
        (vc (zw B.length) (chartPure (frobRegAlg R).unit (Su u B.length))) := by
  rw [chart_vecCol_pure, chart_vecCol_pure, chart_vecCol_pure, liftWordProd_one_kron_both]
  ext ⟨i, w⟩ ⟨j, t⟩
  obtain ⟨w', rfl⟩ := (Equiv.cast (congrArg (fun U => WL U)
    (zw_append M xfer roots conj keep positive d lxfer hpc A B))).surjective w
  have hc : (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc A B))).symm
      (i, Equiv.cast (congrArg (fun U => WL U) (zw_append M xfer roots conj keep positive d lxfer hpc A B)) w') =
      (i, w') := by
    rw [Equiv.symm_apply_eq]
    exact (liftL_cast_apply M xfer roots conj keep positive d hpc
      (zw_append M xfer roots conj keep positive d lxfer hpc A B) i w').symm
  rw [Matrix.submatrix_apply, hc]
  simp only [wordTensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, id]
  rw [stringUnitVec_cast_append M xfer roots conj keep positive d lxfer hpc u B A w']
  rfl

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

/-- `(X ⊗_𝒩 1)(Y ⊗_𝒩 1) = XY ⊗_𝒩 1`. -/
theorem liftWordProd_one_right_mul {U U' U'' V : List LO} (X : Matrix (LL k U'') (LL k U') ℂ)
    (Y : Matrix (LL k U') (LL k U) ℂ) :
    LWP X (1 : Matrix (LL k V) (LL k V) ℂ) * LWP Y (1 : Matrix (LL k V) (LL k V) ℂ) =
      LWP (X * Y) (1 : Matrix (LL k V) (LL k V) ℂ) := by
  unfold liftWordProd
  simp only [carriedPast_one, Matrix.mul_one]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **`f ⊗_𝒩 1` commutes with the left actions** when `f` does. -/
theorem liftWordProd_one_right_leftLin {U U' V : List LO} (f : Matrix (LL k U') (LL k U) ℂ)
    (hf : ∀ z, f * Lf U z = Lf U' z * f) (z : Fin k → ℂ) :
    LWP f (1 : Matrix (LL k V) (LL k V) ℂ) * Lf (U ++ V) z = Lf (U' ++ V) z * LWP f (1 : Matrix (LL k V) (LL k V) ℂ) := by
  rw [wordLeft_append, wordLeft_append, liftWordProd_one_right_mul, liftWordProd_one_right_mul, hf z]

/-- The vector `x` with `z` inserted in the gap is the value at the unit of `placeMid z · x`. -/
theorem insVec_eq_mapUnitVec (T₁ TI T₂ : List (Cs.X pieceSort)) (x : LL k (zw (T₁ ++ T₂).length) → ℂ)
    (z : LL k (zw TI.length) → ℂ) :
    insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x z =
      mapUnitVec M xfer roots conj keep positive d lxfer hpc R
        (placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (vc _ z) * vc _ x) := by
  funext p
  simp only [insVec, mapUnitVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_unique (ι := WL [])]
  rfl

/-- **The column of the vector `ι x` for the unit of `𝖠₀`** (Lemma 15.76): `1_{T₁} ⊗ g ⊗ 1_{T₂}` applied to the
column of the unit on `T₁ T₂` is `u₁ ⊗_𝒩 g ⊗_𝒩 u₂`, `uᵢ` the columns of the units on the words of `T₁` and of `T₂`. -/
theorem placeMid_mul_vecCol_unit (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (T₁ TI T₂ : List (Cs.X pieceSort)) (g : Matrix (LL k (zw TI.length)) (LL k []) ℂ)
    (hg : ∀ z, g * Lf [] z = Lf (zw TI.length) z * g)
    (har : ∀ w, vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)) * Rt [] w =
      Rt (zw T₁.length) w * vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length))) :
    placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ g *
        vc (zw (T₁ ++ T₂).length) (chartPure (frobRegAlg R).unit (Su u (T₁ ++ T₂).length)) =
      (LWP (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
          (LWP g (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length))))).submatrix
        (liftCast M xfer roots conj keep positive d hpc (zeroWord_split3 M xfer roots conj keep positive d hpc T₁ TI T₂))
        id := by
  have hU := vecCol_unit_append M xfer roots conj keep positive d lxfer hpc R u T₁ T₂
  have hV : vc (zw (T₁ ++ T₂).length) (chartPure (frobRegAlg R).unit (Su u (T₁ ++ T₂).length)) =
      (LWP (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
        (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
        (liftCast M xfer roots conj keep positive d hpc (zeroWord_split2 M xfer roots conj keep positive d hpc T₁ T₂)) id := by
    rw [← hU]
    ext p r
    simp only [Matrix.submatrix_apply, id]
    congr 1
    exact (Equiv.symm_apply_apply _ p).symm
  have h1 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
    (1 : Matrix (LL k (zw T₁.length)) (LL k (zw T₁.length)) ℂ)
    (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
    (LWP g (1 : Matrix (LL k (zw T₂.length)) (LL k (zw T₂.length)) ℂ))
    (LWP (1 : Matrix (LL k []) (LL k []) ℂ) (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))) har
    (liftWordProd_one_right_leftLin M xfer roots conj keep positive d lxfer hpc R g hg)
  have h2 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R g (1 : Matrix (LL k []) (LL k []) ℂ)
    (1 : Matrix (LL k (zw T₂.length)) (LL k (zw T₂.length)) ℂ)
    (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))
    (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [← h2, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, liftWordProd_nil_left] at h1
  rw [hV, placeMid, Matrix.submatrix_mul_equiv, ← h1]

/-- The product over `𝒩` with a map whose word of values is cast along an equality of words. -/
theorem liftWordProd_cast_right {U U' V W X : List LO} (f : Matrix (LL k U') (LL k U) ℂ) (h : V = W)
    (Y : Matrix (LL k W) (LL k X) ℂ) :
    LWP f (Y.submatrix (Equiv.cast (congrArg (fun T => LL k T) h)) id) =
      (LWP f Y).submatrix (Equiv.cast (congrArg (fun T => LL k (U' ++ T)) h)) id := by
  subst h
  rfl

/-- **The vector `ι x` for the unit `x` of `𝖠₀` on `T₁ T₂`** (Lemma 15.76): `x′` inserted in the gap of the unit is
the value at the unit of `u₁ ⊗_𝒩 (x′ ⊗_𝒩 u₂)`, read on the word of `T₁ T_I T₂` as that of `T₁` followed by that of
`T_I T₂`. -/
theorem insVec_unit_eq (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (T₁ TI T₂ : List (Cs.X pieceSort)) (x' : LL k (zw TI.length) → ℂ)
    (har : ∀ w, vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)) * Rt [] w =
      Rt (zw T₁.length) w * vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length))) :
    insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (chartPure (frobRegAlg R).unit (Su u (T₁ ++ T₂).length))
        x' =
      mapUnitVec M xfer roots conj keep positive d lxfer hpc R
        ((LWP (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
          ((LWP (vc (zw TI.length) x') (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id)).submatrix
          (Equiv.cast (congrArg (fun U => LL k U)
            (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id) := by
  rw [insVec_eq_mapUnitVec, placeMid_mul_vecCol_unit M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ _
    (vecCol_leftLinear M xfer roots conj keep positive d lxfer hpc R _ x') har,
    liftWordProd_cast_right M xfer roots conj keep positive d lxfer hpc R _
      (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂), Matrix.submatrix_submatrix]
  have he : ∀ p, liftCast M xfer roots conj keep positive d hpc (zeroWord_split3 M xfer roots conj keep positive d hpc T₁ TI T₂) p =
      Equiv.cast (congrArg (fun T => LL k (zw T₁.length ++ T)) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂))) p) := by
    intro p
    simp only [liftCast, Equiv.cast_apply, cast_cast]
  refine congrArg (mapUnitVec M xfer roots conj keep positive d lxfer hpc R) ?_
  ext p r
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Function.comp_apply, he]
  rfl

/-- **The display of (T3) from the display of (T2e)** (Lemma 15.76, the proof): the chart at `e` of the unit of `T₁ T₂`
with `x′` inserted in the gap is `(L_e ⊗ 1) T · (1_{T₁} ⊗ ch_ẽ(z) ⊗ 1_{T₂})`, once the chart of `u₁ ⊗_𝒩 x″`,
`x″ = x′ ⊗_𝒩 u₂`, is that of `one₁ ⊗_𝒩 x″` (the unit of the algebra of `T₁`), the display of (T2e) reads the latter
as `(L_e ⊗ 1) T (1_{T₁} ⊗ ch_ẽ(b)) T` for a map `b` at `ẽ`, and the chart of `b` placed after `T₁` is that of
`ch_ẽ(z) ⊗ 1_{T₂}`. -/
theorem insVec_unit_chart_of_display (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (T₁ TI T₂ : List (Cs.X pieceSort)) (e et : Fin k → ℂ) (z x' : LL k (zw TI.length) → ℂ)
    (one₁ : LL k (zw T₁.length) → ℂ) (b : Matrix (LL k (zw (TI ++ T₂).length)) (LL k []) ℂ)
    (har : ∀ w, vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)) * Rt [] w =
      Rt (zw T₁.length) w * vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
    (hone : pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
          ((LWP (vc (zw T₁.length) one₁)
            ((LWP (vc (zw TI.length) x') (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
              (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id)).submatrix
            (Equiv.cast (congrArg (fun U => LL k U)
              (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id)) =
      pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
          ((LWP (vc (zw T₁.length) (chartPure (frobRegAlg R).unit (Su u T₁.length)))
            ((LWP (vc (zw TI.length) x') (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
              (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id)).submatrix
            (Equiv.cast (congrArg (fun U => LL k U)
              (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id)))
    (hdisp : pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (mapUnitVec M xfer roots conj keep positive d lxfer hpc R
          ((LWP (vc (zw T₁.length) one₁)
            ((LWP (vc (zw TI.length) x') (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
              (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id)).submatrix
            (Equiv.cast (congrArg (fun U => LL k U)
              (zw_append M xfer roots conj keep positive d lxfer hpc T₁ (TI ++ T₂)))) id)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et (TI ++ T₂)
            (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)))
    (htail : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et (TI ++ T₂)
            (mapUnitVec M xfer roots conj keep positive d lxfer hpc R b)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          ((pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z ⊗ₖ
            (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)).submatrix
              (numSplit TI T₂) (numSplit TI T₂))) :
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
        (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (Su u (T₁ ++ T₂).length)) x') =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
          (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂)) *
        placeBetween (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)) T₁ TI TI T₂
          (pieceStringChart M xfer roots conj keep positive d lxfer hpc R et TI z) := by
  rw [insVec_unit_eq M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ x' har, ← hone, hdisp, htail,
    placeBetween_eq_oneTensorStr]

/-- A linear map on the matrices of the lifts of every pair of words commutes with a cast of the word of values. -/
theorem wordMaps_cast_right
    (τ : ∀ U U' : List LO, Matrix (LL k U') (LL k U) ℂ →ₗ[ℂ] Matrix (LL k U') (LL k U) ℂ)
    {X V W : List LO} (h : V = W) (Y : Matrix (LL k W) (LL k X) ℂ) :
    τ X V (Y.submatrix (Equiv.cast (congrArg (fun T => LL k T) h)) id) =
      (τ X W Y).submatrix (Equiv.cast (congrArg (fun T => LL k T) h)) id := by
  subst h
  rfl

/-- **The cut of the second factor is absorbed by a first factor cut by `e`**: for columns `f`, `g` from `𝒩`, `f`
cut by `e` and commuting with the right actions, `f ⊗_𝒩 ((L_e ⊗ 1) g) = f ⊗_𝒩 g`. -/
theorem liftWordProd_vecCol_cut {W V : List LO} (e : Fin k → ℂ) (x : LL k W → ℂ) (y : LL k V → ℂ)
    (hxr : ∀ w, vc W x * Rt [] w = Rt W w * vc W x) (hxe : Lf W e * vc W x = vc W x) :
    LWP (vc W x) (Lf V e * vc V y) = LWP (vc W x) (vc V y) := by
  have hyl := vecCol_leftLinear M xfer roots conj keep positive d lxfer hpc R V y
  have hxl := vecCol_leftLinear M xfer roots conj keep positive d lxfer hpc R W x
  have h1 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R (vc W x) (1 : Matrix (LL k []) (LL k []) ℂ)
    (vc V y) (Lf [] e) (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hyl
  rw [Matrix.mul_one, liftWordProd_nil_left] at h1
  have h2 := liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hxl hxr hyl e
  have h3 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R (Lf W e) (vc W x)
    (1 : Matrix (LL k V) (LL k V) ℂ) (vc V y) hxr (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [hxe, Matrix.one_mul, ← wordLeft_append] at h3
  rw [← hyl e, h1]
  exact h2.trans h3.symm

/-- **The transport of `z ⊗_𝒩 u₂`** (Lemma 15.76, the proof): for a reading `τ` respecting products over `𝒩`, with
`τ(z) = x′` and `τ(u₂ ẽ) = u₂ e` (the unit of `𝖠₀` on the word of `T₂`, cut), and `x′` cut by `e` and commuting with the
right actions, `τ(z ⊗_𝒩 u₂ ẽ) = x′ ⊗_𝒩 u₂`. -/
theorem transport_vecCol_unit (u : (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L → ℂ)
    (TI T₂ : List (Cs.X pieceSort)) (e : Fin k → ℂ)
    (τ : ∀ U U' : List LO, Matrix (LL k U') (LL k U) ℂ →ₗ[ℂ] Matrix (LL k U') (LL k U) ℂ)
    (bz : Matrix (LL k (zw TI.length)) (LL k []) ℂ) (bu : Matrix (LL k (zw T₂.length)) (LL k []) ℂ)
    (hprod : τ [] (zw TI.length ++ zw T₂.length) (LWP bz bu) =
      LWP (τ [] (zw TI.length) bz) (τ [] (zw T₂.length) bu))
    (x' : LL k (zw TI.length) → ℂ) (hz : τ [] (zw TI.length) bz = vc (zw TI.length) x')
    (hu : τ [] (zw T₂.length) bu =
      Lf (zw T₂.length) e * vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))
    (hxr : ∀ w, vc (zw TI.length) x' * Rt [] w = Rt (zw TI.length) w * vc (zw TI.length) x')
    (hxe : Lf (zw TI.length) e * vc (zw TI.length) x' = vc (zw TI.length) x') :
    τ [] (zw (TI ++ T₂).length) ((LWP bz bu).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id) =
      (LWP (vc (zw TI.length) x') (vc (zw T₂.length) (chartPure (frobRegAlg R).unit (Su u T₂.length)))).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id := by
  rw [wordMaps_cast_right M xfer roots conj keep positive d hpc τ
    (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂), hprod, hz, hu,
    liftWordProd_vecCol_cut M xfer roots conj keep positive d lxfer hpc R e x' _ hxr hxe]

end SymPlGH.Paper.Section15Steps
