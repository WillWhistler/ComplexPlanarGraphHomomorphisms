module

public import SymPlGH.Paper.Section15PiecesT3_1572InsTail
public import SymPlGH.Paper.Section15PiecesT3_1572GapPieces
public import SymPlGH.Paper.Section15PiecesChartStringRight
public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15PiecesChartUncutComm
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the unit on the tail of a cut string

* `rightString_eq_numRightString`: the right action on a string through the passage of `𝒩`, wire after wire, is the
  right action of the string;
* `qAfter_comm_placeHead`: a left-linear operator of `B` placed after `A` commutes with a right-linear operator of `A`
  placed in front of `B`;
* `pieceString_append_after`: the string of pieces of `A B` is that of `B` placed after `A`, then that of `A`;
* `pieceStringChart_tailUnit`: the chart at a cut of `z ⊗ u` on `A B` is the chart of `z` on `A` beside the identity,
  followed (or preceded) by the string of pieces of `A B`.

Paper: Lemma 15.76, the proof; Lemma 15.75, *the algebra of a string*.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "QA" => qAfter M xfer roots conj keep positive d lxfer hpc R

/-! ### Right-linear maps of strings -/

/-- **The right action through the passage of `𝒩`, wire after wire, is the right action of the string.** -/
theorem rightString_eq_numRightString {ι : Type} (w : Fin k → ℂ) : ∀ L : List ι,
    rightString (cP) (frobRegAlg R) L w = Nr L.length w
  | [] => rightString_nil w
  | y :: L => by
    rw [show y :: L = [y] ++ L from rfl, rightString_append, rightString_eq_numRightString w L]
    exact (qAfter_eq_passOver M xfer roots conj keep positive d lxfer hpc R L [y] (Nr L.length w)).symm

/-- A map of strings commuting with the right action of the string is right-linear. -/
theorem rightLinStr_of_numRight {ι : Type} {A : List ι}
    {f : Matrix (Fin k × (Tn) A.length) (Fin k × (Tn) A.length) ℂ}
    (hf : ∀ w, f * Nr A.length w = Nr A.length w * f) :
    RightLinStr (cP) (frobRegAlg R) (A := A) (B := A) f := by
  intro w
  rw [rightString_eq_numRightString]
  exact hf w

/-- **A left-linear operator of `B` placed after `A` commutes with a right-linear operator of `A` placed in front of
`B`.** -/
theorem qAfter_comm_placeHead {ι : Type} (A B : List ι) {f : Matrix (Fin k × (Tn) A.length) (Fin k × (Tn) A.length) ℂ}
    (hR : RightLinStr (cP) (frobRegAlg R) (A := A) (B := A) f)
    {X : Matrix (Fin k × (Tn) B.length) (Fin k × (Tn) B.length) ℂ}
    (hX : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)) * X =
      X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ))) :
    QA B A X * placeHead (cP) A A B f = placeHead (cP) A A B f * QA B A X := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  obtain ⟨hA, hA'⟩ := numPassString_unitary hc A
  have key := passOver_interchange (frobRegAlg R) hA hA' hA hA' (passString_comm_of_rightString hc hR) hX
  have hpH : placeHead (cP) A A B f = (f ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix
      (numSplit A B) (numSplit A B) := rfl
  rw [qAfter_eq_passOver, hpH, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

/-- Operators placed in front of a string compose as the operators. -/
theorem placeHead_mul {ι : Type} (A B : List ι) (f g : Matrix (Fin k × (Tn) A.length) (Fin k × (Tn) A.length) ℂ) :
    placeHead (cP) A A B f * placeHead (cP) A A B g = placeHead (cP) A A B (f * g) :=
  placeBetween_mul (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)).2 [] A A A B f g

/-- **A string of pieces is right-linear.** -/
theorem pieceString_rightLinStr (A : List (Cs.X pieceSort)) :
    RightLinStr (cP) (frobRegAlg R) (A := A) (B := A) (PS A) :=
  rightLinStr_of_numRight M xfer roots conj keep positive d lxfer hpc R
    (chart_pieceString_right M xfer roots conj keep positive d lxfer hpc R A)

/-- **The string of pieces of `A B`**: the string of `B` placed after `A`, then the string of `A` in front of `B`. -/
theorem pieceString_append_after (A B : List (Cs.X pieceSort)) :
    PS (A ++ B) = QA B A (PS B) * placeHead (cP) A A B (PS A) := by
  rw [pieceString_append, qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R A B
    (pieceString_rightLinStr M xfer roots conj keep positive d lxfer hpc R A)
    (fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R B z).symm)]


/-! ### The chart of a vector with the unit on the tail -/

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CH" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TV" => tailUnitVec M xfer roots conj keep positive d hpc u

/-- The chart at a cut is the cut of the uncut action followed by the string of pieces. -/
theorem chart_eq_cut_uncut_pieces (e : Fin k → ℂ) (xs : List (Cs.X pieceSort)) (v : LL k (zw xs.length) → ℂ) :
    CH e xs v = (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * UC xs.length v * PS xs := by
  rw [chart_string_eq_uncut, chart_uncut_piece_comm, Matrix.mul_assoc (UC xs.length v),
    chart_pieceString_idem, Matrix.mul_assoc]

include hu hB in
/-- **The chart at a cut of a vector of `A` with the unit on the letters of `B`** is the chart of the vector on `A`,
beside the identity of the doubled wires of `B`, followed by the string of pieces of `A B`. -/
theorem pieceStringChart_tailUnit (e : Fin k → ℂ) (A B : List (Cs.X pieceSort)) (z : LL k (zw A.length) → ℂ) :
    CH e (A ++ B) (TV A B z) =
      (CH e A z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (numSplit A B) (numSplit A B) *
        PS (A ++ B) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hk : ∀ X Y : Matrix (Fin k × (Tn) A.length) (Fin k × (Tn) A.length) ℂ,
      (X * Y) ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ) =
        (X ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)) * (Y ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)) :=
    fun X Y => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [chart_eq_cut_uncut_pieces, chart_eq_cut_uncut_pieces, hk, hk, ← Matrix.submatrix_mul_equiv _ _ _ (numSplit A B) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (numSplit A B) _, ← kron_one_numSplit A B,
    ← stringChartU_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB A B z]
  have hpH : (PS A ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (numSplit A B) (numSplit A B) =
      placeHead (cP) A A B (PS A) := rfl
  have hPP : placeHead (cP) A A B (PS A) * PS (A ++ B) = PS (A ++ B) := by
    conv_lhs => rw [pieceString_append, ← Matrix.mul_assoc, placeHead_mul, chart_pieceString_idem,
      ← pieceString_append]
  rw [hpH, Matrix.mul_assoc _ (placeHead (cP) A A B (PS A)), hPP]

include hu hB in
/-- **The chart at a cut of a vector of `A` with the unit on the letters of `B`**, the string of pieces of `A B`
first. -/
theorem pieceStringChart_tailUnit_left (e : Fin k → ℂ) (A B : List (Cs.X pieceSort)) (z : LL k (zw A.length) → ℂ) :
    CH e (A ++ B) (TV A B z) =
      PS (A ++ B) *
        (CH e A z ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (numSplit A B) (numSplit A B) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hL := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R (A ++ B) e
  have hU := chart_uncut_piece_comm M xfer roots conj keep positive d lxfer hpc R (A ++ B) (TV A B z)
  have hk : ∀ X Y : Matrix (Fin k × (Tn) A.length) (Fin k × (Tn) A.length) ℂ,
      (X * Y) ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ) =
        (X ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)) * (Y ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)) :=
    fun X Y => by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [chart_eq_cut_uncut_pieces, chart_eq_cut_uncut_pieces, hk, hk, ← Matrix.submatrix_mul_equiv _ _ _ (numSplit A B) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (numSplit A B) _, ← kron_one_numSplit A B,
    ← stringChartU_tailUnit M xfer roots conj keep positive d lxfer hpc R hu hB A B z]
  have hpH : (PS A ⊗ₖ (1 : Matrix ((Tn) B.length) ((Tn) B.length) ℂ)).submatrix (numSplit A B) (numSplit A B) =
      placeHead (cP) A A B (PS A) := rfl
  have hPP : PS (A ++ B) * placeHead (cP) A A B (PS A) = PS (A ++ B) := by
    conv_lhs => rw [pieceString_append_after, Matrix.mul_assoc, placeHead_mul, chart_pieceString_idem,
      ← pieceString_append_after]
  rw [hpH]
  conv_lhs => rw [← hPP]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (PS (A ++ B)) (leftMulR (frobRegAlg R) e ⊗ₖ _), hL, Matrix.mul_assoc,
    ← Matrix.mul_assoc (PS (A ++ B)) (UC (A ++ B).length (TV A B z)), hU, Matrix.mul_assoc]


/-! ### The column of a vector of `T_I` beside the unit column of `T₂` -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

/-- **The coordinates of the word of `A ++ B`, read along an equality of words, are split by `wsplit`.** -/
theorem wordAppend_cast_zw {ι : Type} (B : List ι) : ∀ (A : List ι)
    (h : zw (A ++ B).length = zw A.length ++ zw B.length) (V : WL (zw (A ++ B).length)),
    wordAppend M xfer roots conj keep positive d hpc (zw A.length) (zw B.length) (Equiv.cast (congrArg WL h) V) =
      wsplit M xfer roots conj keep positive d hpc A B V
  | [], h, V => rfl
  | y :: A, h, V => by
    obtain ⟨⟨l, V'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc (A ++ B).length).surjective V
    have h' : zw (A ++ B).length = zw A.length ++ zw B.length := by
      simp only [zeroWord, List.length_append, List.replicate_add]
    have e1 : Equiv.cast (congrArg WL h) (zcons M xfer roots conj keep positive d hpc (A ++ B).length (l, V')) =
        ((l, Equiv.cast (congrArg WL h') V') : WL (Z₀ :: (zw A.length ++ zw B.length))) :=
      cast_wordL_cons_gap M xfer roots conj keep positive d hpc (Z₀) h' (congrArg WL h) l V'
    rw [e1]
    change wordAppend M xfer roots conj keep positive d hpc (Z₀ :: zw A.length) (zw B.length)
      (l, Equiv.cast (congrArg WL h') V') = _
    rw [wordAppend_cons_apply, wordAppend_cast_zw B A h' V']
    rfl

/-- The column of a vector at the unit of `𝒩` is the vector. -/
theorem vecCol_mulVec_unit (U : List (LiftObj M xfer roots conj keep positive d hpc)) (v : LL k U → ℂ) :
    VC U v *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R = v := by
  have h : VC U v *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R =
      (leftMulR (frobRegAlg R) (frobRegAlg R).unit ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) *ᵥ v := by
    rw [leftMulR_eq_sum_single M xfer roots conj keep positive d lxfer hpc R (frobRegAlg R).unit]
    funext p
    simp only [vecCol, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, unitVecNil,
      sum_wordL_nil M xfer roots conj keep positive d hpc, Matrix.kroneckerMap_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [h, leftMulR_unit', Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- The coordinates of the empty word are a point. -/
instance wordL_nil_unique_tailCut : Unique (wordL M xfer roots conj keep positive d hpc []) := inferInstanceAs (Unique Unit)

/-- The left multiplication by `z` carries the unit of `𝒩` to `z`. -/
theorem frobLeftMulR_unit_mulVec (z : Fin k → ℂ) : leftMulR (frobRegAlg R) z *ᵥ (frobRegAlg R).unit = z := by
  funext i
  simp only [leftMulR, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ a, ∑ b, (frobRegAlg R).mul i (a, b) * z a * (frobRegAlg R).unit b = z a * (if i = a then 1 else 0) := by
    intro a
    rw [← frobRegAlg_mul_unit R i a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The vector of `b ⊗_𝒩 (L_ẽ 1 ⊗ u)`** (a map `b` from `𝒩` into the lift of the word of `T_I`, beside the unit
column of `T₂` cut by `ẽ`) is the vector `b ẽ` of `T_I` with the unit on the letters of `T₂`. -/
theorem mapUnitVec_tailColumn (TI T₂ : List (Cs.X pieceSort)) (bz : Matrix (LL k (zw TI.length)) (LL k []) ℂ)
    (et : Fin k → ℂ) :
    MU ((LWP bz (Lf (zw T₂.length) et *
        VC (zw T₂.length) (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length)))).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id) =
      TV TI T₂ (bz *ᵥ fun p => et p.1) := by
  have hG : (Lf (zw T₂.length) et *
      VC (zw T₂.length) (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length))) *ᵥ
        unitVecNil M xfer roots conj keep positive d lxfer hpc R =
      chartPure et (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length) := by
    rw [← Matrix.mulVec_mulVec, vecCol_mulVec_unit]
    funext ⟨j, w⟩
    simp only [wordLeft, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      chartPure, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    exact congrFun (frobLeftMulR_unit_mulVec M xfer roots conj keep positive d lxfer hpc R et) j
  funext ⟨i, V⟩
  have hc : (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) (i, V) =
      (i, Equiv.cast (congrArg WL (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂)) V) :=
    liftCast_mk M xfer roots conj keep positive d hpc (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂) i V
  have hw := wordAppend_cast_zw M xfer roots conj keep positive d hpc T₂ TI
    (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂) V
  change ((LWP bz _).submatrix _ id *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R) (i, V) = _
  rw [show ((LWP bz (Lf (zw T₂.length) et *
        VC (zw T₂.length) (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length)))).submatrix
        (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id *ᵥ
        unitVecNil M xfer roots conj keep positive d lxfer hpc R) (i, V) =
      ((LWP bz (Lf (zw T₂.length) et *
        VC (zw T₂.length) (chartPure (frobRegAlg R).unit (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length)))) *ᵥ
        unitVecNil M xfer roots conj keep positive d lxfer hpc R)
        ((Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) (i, V)) from rfl,
    hc, liftWordProd_split, liftWordProd_nil_left, ← Matrix.mulVec_mulVec, hG]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftWordProd_one_right_apply, tailUnitVec, chartPure,
    hw, wordAppend_nil_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Fintype.sum_unique]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hd : (default : wordL M xfer roots conj keep positive d hpc []) = () := rfl
  rw [hd]
  ring

/-! ### The tail column placed after `T₁`, read at the cuts -/

/-- `1_{T₁} ⊗_𝒩 X` letter by letter is `X` placed after `T₁`. -/
theorem oneTensorStr_eq_qAfter (T' : List (Cs.X pieceSort)) : ∀ (T₁ : List (Cs.X pieceSort))
    (X : Matrix (Fin k × (Tn) T'.length) (Fin k × (Tn) T'.length) ℂ),
    oneTensorStr M xfer roots conj keep positive d lxfer hpc R T' T₁ X = QA T' T₁ X
  | [], _ => rfl
  | _ :: T₁, X => by
    change (afterDoubled M xfer roots conj keep positive d lxfer hpc R
      (oneTensorStr M xfer roots conj keep positive d lxfer hpc R T' T₁ X)).submatrix _ _ = _
    rw [oneTensorStr_eq_qAfter T' T₁ X]
    rfl

/-- **Operators placed after a string compose as the operators.** -/
theorem qAfter_mul {ι : Type} (B A : List ι) (X Y : Matrix (Fin k × (Tn) B.length) (Fin k × (Tn) B.length) ℂ) :
    QA B A (X * Y) = QA B A X * QA B A Y := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  obtain ⟨_, hA'⟩ := numPassString_unitary hc A
  rw [qAfter_eq_passOver, qAfter_eq_passOver, qAfter_eq_passOver, ← passOver_mul hA', Matrix.submatrix_mul_equiv]

/-- **The chart at a cut `ẽ` of a vector cut by `ẽ`** is the chart of the vector. -/
theorem chart_wordLeft_cut {et : Fin k → ℂ} (hct : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (xs : List (Cs.X pieceSort)) (v : LL k (zw xs.length) → ℂ) :
    CH et xs (Lf (zw xs.length) et *ᵥ v) = CH et xs v := by
  have hL := passLeft_of_passMul (frobRegAlg R) _ (frobRefPass_productLaw R (stringCarrier M xfer roots conj keep positive
    d lxfer hpc xs.length))
  have hU := frobRefPass_unit R (stringCarrier M xfer roots conj keep positive d lxfer hpc xs.length)
  have hUC : UC xs.length (Lf (zw xs.length) et *ᵥ v) =
      (leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * UC xs.length v :=
    liftChart_left (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ hL hU _ et v
  have hee : (leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) *
      (leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) =
      leftMulR (frobRegAlg R) et ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hct.2.1]
  rw [chart_eq_cut_uncut_pieces, chart_eq_cut_uncut_pieces, hUC, ← Matrix.mul_assoc, hee]

/-- A map from `𝒩` commuting with the left actions, at `ẽ`, is the left action of `ẽ` on its vector. -/
theorem leftLinear_mulVec_cut (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (bz : Matrix (LL k U) (LL k []) ℂ) (hbz : ∀ a, bz * Lf [] a = Lf U a * bz) (et : Fin k → ℂ) :
    bz *ᵥ (fun p => et p.1) = Lf U et *ᵥ MU bz := by
  have h1 : (fun p : LL k [] => et p.1) = Lf [] et *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R := by
    funext ⟨j, t⟩
    simp only [wordLeft, unitVecNil, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := congrFun (frobLeftMulR_unit_mulVec M xfer roots conj keep positive d lxfer hpc R et) j
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Fintype.sum_congr _ _ fun x => by rw [Fintype.sum_unique]]
    exact this.symm
  rw [h1, Matrix.mulVec_mulVec, hbz, ← Matrix.mulVec_mulVec]
  rfl

include hu hB in
/-- **The tail column of `T₂` beside a map into `T_I`, placed after `T₁`, read at the cuts** (Lemma 15.76, the proof):
for a map `b_z` from `𝒩` into the lift of the word of `T_I` commuting with the left actions, with the vector `z` whose
chart `E = ch_ẽ(z)` at the cut `ẽ` is left-linear, the chart at `ẽ` on `T_I T₂` of the vector of
`b_z ⊗_𝒩 (L_ẽ 1 ⊗ u)`, placed after `T₁` and cut by `(L_e ⊗ 1) T` on the left and by `T` on the right, is
`E ⊗ 1` placed after `T₁` and cut on the left. -/
theorem tailColumn_htail (e et : Fin k → ℂ) (hct : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R et)
    (T₁ TI T₂ : List (Cs.X pieceSort)) (bz : Matrix (LL k (zw TI.length)) (LL k []) ℂ)
    (hbz : ∀ a, bz * Lf [] a = Lf (zw TI.length) a * bz) (z : LL k (zw TI.length) → ℂ) (hz : MU bz = z)
    (hEL : LeftLinStr (frobRegAlg R) (A := TI) (B := TI) (CH et TI z)) :
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ)) *
        PS (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          (CH et (TI ++ T₂) (MU ((LWP bz (Lf (zw T₂.length) et *
            VC (zw T₂.length) (chartPure (frobRegAlg R).unit
              (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length)))).submatrix
            (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id))) *
        PS (T₁ ++ (TI ++ T₂)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ)) *
        PS (T₁ ++ (TI ++ T₂)) *
        oneTensorStr M xfer roots conj keep positive d lxfer hpc R (TI ++ T₂) T₁
          ((CH et TI z ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)).submatrix (numSplit TI T₂) (numSplit TI T₂)) := by
  have hb : MU ((LWP bz (Lf (zw T₂.length) et *
      VC (zw T₂.length) (chartPure (frobRegAlg R).unit
        (stringUnitVec M xfer roots conj keep positive d hpc u T₂.length)))).submatrix
      (Equiv.cast (congrArg (fun U => LL k U) (zw_append M xfer roots conj keep positive d lxfer hpc TI T₂))) id) =
      TV TI T₂ (Lf (zw TI.length) et *ᵥ z) := by
    rw [mapUnitVec_tailColumn, leftLinear_mulVec_cut M xfer roots conj keep positive d lxfer hpc R _ bz hbz, hz]
  have hch : CH et (TI ++ T₂) (TV TI T₂ (Lf (zw TI.length) et *ᵥ z)) =
      PS (TI ++ T₂) * placeHead (cP) TI TI T₂ (CH et TI z) := by
    rw [pieceStringChart_tailUnit_left M xfer roots conj keep positive d lxfer hpc R hu hB,
      chart_wordLeft_cut M xfer roots conj keep positive d lxfer hpc R hct]
    rfl
  have hR := fun w => chart_string_right M xfer roots conj keep positive d lxfer hpc R et TI z w
  have hER : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := TI) (CH et TI z) :=
    rightLinStr_of_numRight M xfer roots conj keep positive d lxfer hpc R hR
  have hEP : CH et TI z * PS TI = CH et TI z := by
    rw [chart_eq_cut_uncut_pieces, Matrix.mul_assoc, chart_pieceString_idem]
  have hPE : PS TI * CH et TI z = CH et TI z := by
    rw [chart_eq_cut_uncut_pieces, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R TI et, Matrix.mul_assoc _ (PS TI),
      chart_uncut_piece_comm, ← Matrix.mul_assoc, Matrix.mul_assoc _ (PS TI) (PS TI), chart_pieceString_idem]
  have hX2 : ∀ w, (leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)) * PS T₂ =
      PS T₂ * (leftMulR (frobRegAlg R) w ⊗ₖ (1 : Matrix ((Tn) T₂.length) ((Tn) T₂.length) ℂ)) :=
    fun w => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R T₂ w).symm
  have hYQ := qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R TI T₂ hER hX2
  have hYP : placeHead (cP) TI TI T₂ (CH et TI z) * PS (TI ++ T₂) =
      PS (TI ++ T₂) * placeHead (cP) TI TI T₂ (CH et TI z) := by
    conv_lhs => rw [pieceString_append, ← Matrix.mul_assoc, placeHead_mul, hEP]
    conv_rhs => rw [pieceString_append_after, Matrix.mul_assoc, placeHead_mul, hPE]
    exact hYQ.symm
  have hYl : ∀ x, (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix ((Tn) (TI ++ T₂).length) ((Tn) (TI ++ T₂).length) ℂ)) *
      placeHead (cP) TI TI T₂ (CH et TI z) =
      placeHead (cP) TI TI T₂ (CH et TI z) *
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix ((Tn) (TI ++ T₂).length) ((Tn) (TI ++ T₂).length) ℂ)) :=
    placeFront_leftLin (c := cP) (frobRegAlg R) TI TI T₂ hEL
  have hTY : QA (TI ++ T₂) T₁ (placeHead (cP) TI TI T₂ (CH et TI z)) * PS (T₁ ++ (TI ++ T₂)) =
      PS (T₁ ++ (TI ++ T₂)) * QA (TI ++ T₂) T₁ (placeHead (cP) TI TI T₂ (CH et TI z)) := by
    rw [pieceString_append, ← Matrix.mul_assoc, qAfter_comm_placeHead M xfer roots conj keep positive d lxfer hpc R T₁
      (TI ++ T₂) (pieceString_rightLinStr M xfer roots conj keep positive d lxfer hpc R T₁) hYl, Matrix.mul_assoc,
      ← qAfter_mul, hYP, qAfter_mul, Matrix.mul_assoc]
  have hTP : PS (T₁ ++ (TI ++ T₂)) * QA (TI ++ T₂) T₁ (PS (TI ++ T₂)) = PS (T₁ ++ (TI ++ T₂)) := by
    conv_lhs => rw [pieceString_append, Matrix.mul_assoc, ← qAfter_mul, chart_pieceString_idem, ← pieceString_append]
  rw [oneTensorStr_eq_qAfter, oneTensorStr_eq_qAfter, hb, hch, qAfter_mul]
  change _ = _ * QA (TI ++ T₂) T₁ (placeHead (cP) TI TI T₂ (CH et TI z))
  simp only [Matrix.mul_assoc]
  rw [hTY, ← Matrix.mul_assoc (PS (T₁ ++ (TI ++ T₂))) (QA (TI ++ T₂) T₁ (PS (TI ++ T₂))), hTP,
    ← Matrix.mul_assoc (PS (T₁ ++ (TI ++ T₂))) (PS (T₁ ++ (TI ++ T₂))), chart_pieceString_idem]

end SymPlGH.Paper.Section15Steps
