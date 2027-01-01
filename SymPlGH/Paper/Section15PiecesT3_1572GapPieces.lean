module

public import SymPlGH.Paper.Section15PiecesT3_1572GapDefs
public import SymPlGH.Paper.Section15PiecesChartStringIdem

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the pieces of the string and the insertion of arcs

* `qAfter`: an operator of `T₂` placed after `T_I`;
* `pieceString_append`: the string of pieces of `T_I T₂` is that of `T_I` in front of `T₂`, followed by that of `T₂`
  placed after `T_I`;
* `pieceString_insJM`: the insertion of a system of arcs fixed by its pieces commutes with the pieces of the string.

Paper: Lemma 15.76, the proof.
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
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "aD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dw" => fun n => strType q (doubledWord n)


/-! ### An operator of `T₂` placed after `T_I` -/

/-- **An operator `X` of `𝒩 ⊗ T₂` placed after the string `T_I`**, doubled wire after doubled wire: `1_{T_I} ⊗_𝒩 X`. -/
def qAfter {ι : Type} (T₂ : List ι) : (TI : List ι) → Matrix (Fin k × (Dw) T₂.length) (Fin k × (Dw) T₂.length) ℂ →
    Matrix (Fin k × (Dw) (TI ++ T₂).length) (Fin k × (Dw) (TI ++ T₂).length) ℂ
  | [], X => X
  | _ :: TI, X => (aD (qAfter T₂ TI X)).submatrix (doubledSplit (TI ++ T₂).length) (doubledSplit (TI ++ T₂).length)

theorem kron_one_submatrix' {A B A' B' U : Type} [Fintype U] [DecidableEq U] (X : Matrix A B ℂ) (e : A' → A)
    (f : B' → B) :
    (X.submatrix e f) ⊗ₖ (1 : Matrix U U ℂ) = (X ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Prod.map e id) (Prod.map f id) := by
  ext ⟨a, u⟩ ⟨b, u'⟩
  rfl

/-- **An operator beside an identity on `A ≃ B × C`** is the operator beside the identities on `B` and `C`. -/
theorem kron_one_equiv {X X' A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (F : Matrix X X' ℂ) (e : A ≃ B × C) :
    F ⊗ₖ (1 : Matrix A A ℂ) = ((F ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ)).submatrix
      (fun p => ((p.1, (e p.2).1), (e p.2).2)) (fun p => ((p.1, (e p.2).1), (e p.2).2)) := by
  ext ⟨x, a⟩ ⟨x', a'⟩
  have h : (a = a') ↔ ((e a).1 = (e a').1 ∧ (e a).2 = (e a').2) := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a = a'
  · have := h.1 ha; simp [ha]
  · have : ¬ ((e a).1 = (e a').1 ∧ (e a).2 = (e a').2) := fun h' => ha (h.2 h')
    rw [if_neg ha]
    by_cases h1 : (e a).1 = (e a').1
    · rw [if_pos h1, if_neg fun h2 => this ⟨h1, h2⟩]; ring
    · rw [if_neg h1]; ring

/-- The reindexing of a placement in front of `T₂` of an operator on a string `x T_I`. -/
def headSplit {ι : Type} (x : ι) (TI T₂ : List ι) :
    Fin k × (Dw) ((x :: TI) ++ T₂).length ≃ ((Fin k × strType q [false, true]) × (Dw) TI.length) × (Dw) T₂.length :=
  (numSplit (x :: TI) T₂).trans (Equiv.prodCongr (doubledSplit TI.length) (Equiv.refl _))

/-- **Placing `F ⊗ 1` followed by `Z` after the first doubled wire in front of `T₂`.** -/
theorem placeHead_cons_after {ι : Type} (x : ι) (TI T₂ : List ι)
    (F : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (Z : Matrix (Fin k × (Dw) TI.length) (Fin k × (Dw) TI.length) ℂ) :
    placeHead (cP) (x :: TI) (x :: TI) T₂
        (((F ⊗ₖ (1 : Matrix ((Dw) TI.length) ((Dw) TI.length) ℂ)) * aD Z).submatrix (doubledSplit TI.length)
          (doubledSplit TI.length)) =
      ((F ⊗ₖ (1 : Matrix ((Dw) (TI ++ T₂).length) ((Dw) (TI ++ T₂).length) ℂ)) *
        aD (placeHead (cP) TI TI T₂ Z)).submatrix (doubledSplit (TI ++ T₂).length) (doubledSplit (TI ++ T₂).length) := by
  have e1 : placeHead (cP) (x :: TI) (x :: TI) T₂
      (((F ⊗ₖ (1 : Matrix ((Dw) TI.length) ((Dw) TI.length) ℂ)) * aD Z).submatrix (doubledSplit TI.length)
        (doubledSplit TI.length)) =
      (((F ⊗ₖ (1 : Matrix ((Dw) TI.length) ((Dw) TI.length) ℂ)) ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)) *
        (aD Z ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ))).submatrix
        (headSplit x TI T₂) (headSplit x TI T₂) := by
    unfold placeHead placeBetween
    rw [kron_one_submatrix', ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rfl
  have e2 : ((F ⊗ₖ (1 : Matrix ((Dw) TI.length) ((Dw) TI.length) ℂ)) ⊗ₖ
      (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)).submatrix (headSplit x TI T₂) (headSplit x TI T₂) =
      (F ⊗ₖ (1 : Matrix ((Dw) (TI ++ T₂).length) ((Dw) (TI ++ T₂).length) ℂ)).submatrix
        (doubledSplit (TI ++ T₂).length) (doubledSplit (TI ++ T₂).length) := by
    rw [kron_one_equiv F (dwSplit TI T₂), Matrix.submatrix_submatrix]
    congr 1 <;> (funext ⟨i, y₁, y₂, b⟩; rfl)
  have e3 : (aD Z ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)).submatrix (headSplit x TI T₂)
      (headSplit x TI T₂) =
      (aD (placeHead (cP) TI TI T₂ Z)).submatrix (doubledSplit (TI ++ T₂).length)
        (doubledSplit (TI ++ T₂).length) := by
    change ((passOver (cP) Z) ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)).submatrix _ _ =
      (passOver (cP) (placeHead (cP) TI TI T₂ Z)).submatrix _ _
    set W := (Z ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm with hW
    have k1 := passOver_kron_one (U := (Dw) T₂.length) (cP) Z
    have hpH : placeHead (cP) TI TI T₂ Z = W.submatrix (Prod.map id (dwSplit TI T₂)) (Prod.map id (dwSplit TI T₂)) :=
      rfl
    have k2 : (passOver (cP) Z ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)) =
        (passOver (cP) W).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      rw [hW, k1, Matrix.submatrix_submatrix]
      simp
    rw [k2, hpH, passOver_submatrix, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
    congr 1 <;> (funext ⟨i, y₁, y₂, b⟩; rfl)
  rw [e1, ← Matrix.submatrix_mul_equiv _ _ _ (headSplit x TI T₂) _, e2, e3, Matrix.submatrix_mul_equiv]

/-- An operator of `T₂` placed after `T_I` is carried past the whole string `T_I`. -/
theorem qAfter_eq_passOver {ι : Type} (T₂ : List ι) : ∀ (TI : List ι)
    (X : Matrix (Fin k × (Dw) T₂.length) (Fin k × (Dw) T₂.length) ℂ),
    qAfter M xfer roots conj keep positive d lxfer hpc R T₂ TI X =
      (passOver (numPassString (cP) TI) X).submatrix (numSplit TI T₂) (numSplit TI T₂)
  | [], X => (passOver_passNil X).symm
  | _ :: TI, X => by
    change (passOver (cP) (qAfter M xfer roots conj keep positive d lxfer hpc R T₂ TI X)).submatrix
      (doubledSplit (TI ++ T₂).length) (doubledSplit (TI ++ T₂).length) = _
    rw [qAfter_eq_passOver T₂ TI X]
    rw [show (passOver (numPassString (cP) TI) X).submatrix (numSplit TI T₂) (numSplit TI T₂) =
        ((passOver (numPassString (cP) TI) X).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm).submatrix (Prod.map id (dwSplit TI T₂)) (Prod.map id (dwSplit TI T₂)) from rfl,
      passOver_submatrix, passOver_passOver]
    rw [numPassString.eq_2]
    refine Eq.trans ?_ (congrArg (fun Mt => Matrix.submatrix Mt (numSplit (_ :: TI) T₂) (numSplit (_ :: TI) T₂))
      (passOver_reindexPassage' (passComp (cP) (numPassString (cP) TI)) (dwCons TI.length) X)).symm
    ext ⟨a, y⟩ ⟨a', y'⟩
    rfl

/-- A map from `𝒩` into the string `T_I` placed in front of `T₂`: `a ⊗ 1_{T₂}`. -/
def arcHead {ι : Type} (TI T₂ : List ι) (a : Matrix (Fin k × (Dw) TI.length) (Fin k × (Dw) 0) ℂ) :
    Matrix (Fin k × (Dw) (TI ++ T₂).length) (Fin k × (Dw) T₂.length) ℂ :=
  placeHead (cP) TI ([] : List ι) T₂ a

/-- **An operator of `T₂` placed after `T_I` follows a map from `𝒩` into `T_I` placed in front of `T₂`**, for a
right-linear map and a left-linear operator. -/
theorem qAfter_mul_placeHead {ι : Type} (TI T₂ : List ι)
    (a : Matrix (Fin k × (Dw) TI.length) (Fin k × (Dw) 0) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := ([] : List ι)) a)
    (X : Matrix (Fin k × (Dw) T₂.length) (Fin k × (Dw) T₂.length) ℂ)
    (hX : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)) * X =
      X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ))) :
    qAfter M xfer roots conj keep positive d lxfer hpc R T₂ TI X * arcHead M xfer roots conj keep positive d lxfer hpc R TI T₂ a =
      arcHead M xfer roots conj keep positive d lxfer hpc R TI T₂ a * X := by
  unfold arcHead
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  obtain ⟨hA, hA'⟩ := numPassString_unitary hc TI
  obtain ⟨hB, hB'⟩ := numPassString_unitary hc ([] : List ι)
  have key := passOver_interchange (frobRegAlg R) hA hA' hB hB' (passString_comm_of_rightString hc hR) hX
  have hX0 : (passOver (passNil (k := k)) X).submatrix (numSplit ([] : List ι) T₂) (numSplit ([] : List ι) T₂) = X :=
    passOver_passNil X
  have hpH : placeHead (cP) TI ([] : List ι) T₂ a = (a ⊗ₖ (1 : Matrix ((Dw) T₂.length) ((Dw) T₂.length) ℂ)).submatrix
      (numSplit TI T₂) (numSplit ([] : List ι) T₂) := rfl
  rw [qAfter_eq_passOver, hpH, Matrix.submatrix_mul_equiv]
  conv_rhs => rw [← hX0]
  rw [← key]
  exact (Matrix.submatrix_mul_equiv _ _ _ (numSplit ([] : List ι) T₂) _).symm

/-- **The string of pieces of `T_I T₂`**: the string of `T_I` in front of `T₂`, then the string of `T₂` placed after
`T_I`. -/
theorem pieceString_append (TI T₂ : List (Cs.X pieceSort)) :
    PS (TI ++ T₂) = placeHead (cP) TI TI T₂ (PS TI) * qAfter M xfer roots conj keep positive d lxfer hpc R T₂ TI (PS T₂) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  induction TI with
  | nil =>
    rw [show placeHead (cP) ([] : List (Cs.X pieceSort)) [] T₂ (PS []) = 1 from placeBetween_one hc.1 [] [] T₂]
    exact (Matrix.one_mul _).symm
  | cons x TI ih =>
    show PS (x :: (TI ++ T₂)) = placeHead (cP) (x :: TI) (x :: TI) T₂ (PS (x :: TI)) *
      qAfter M xfer roots conj keep positive d lxfer hpc R T₂ (x :: TI) (PS T₂)
    rw [pieceString, pieceString, qAfter]
    have hm : ∀ (A B : Matrix (Fin k × (Dw) (TI ++ T₂).length) (Fin k × (Dw) (TI ++ T₂).length) ℂ),
        aD (A * B) = aD A * aD B := fun A B => (passOver_mul hc.2 A B).symm
    rw [placeHead_cons_after, Matrix.submatrix_mul_equiv, ih, hm, Matrix.mul_assoc]

/-- **A piece is right-linear**: carried past the doubled wire it commutes with the right multiplications. -/
theorem pieceProj_passRight (x : Cs.X pieceSort) (w : Fin k → ℂ) :
    cP * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cP)ᴴ *
        ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
        (cP * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cP)ᴴ) := by
  have hT' := pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
  rw [numRight_eq_conj] at hT'
  obtain ⟨h1, h2⟩ := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  calc cP * pieceProj M xfer roots conj keep positive d lxfer hpc R x * (cP)ᴴ *
        ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w)
      = cP * (pieceProj M xfer roots conj keep positive d lxfer hpc R x *
          ((cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP)) * (cP)ᴴ := by
        simp only [Matrix.mul_assoc]; rw [h2, Matrix.mul_one]
    _ = cP * (((cP)ᴴ * ((1 : Matrix (strType q [false, true]) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cP) *
          pieceProj M xfer roots conj keep positive d lxfer hpc R x) * (cP)ᴴ := by rw [hT']
    _ = _ := by
        simp only [← Matrix.mul_assoc]; rw [h2, Matrix.one_mul]

/-- **The pieces of `T_I T₂` and a map from `𝒩` into `T_I` fixed by the pieces of `T_I`**:
`T(T_I T₂) (a ⊗ 1) = (a ⊗ 1) T(T₂)`. -/
theorem pieceString_arcHead (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := ([] : List (Cs.X pieceSort))) a)
    (hΘ : PS TI * a = a) :
    PS (TI ++ T₂) * arcHead M xfer roots conj keep positive d lxfer hpc R TI T₂ a =
      arcHead M xfer roots conj keep positive d lxfer hpc R TI T₂ a * PS T₂ := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  rw [pieceString_append, Matrix.mul_assoc, qAfter_mul_placeHead M xfer roots conj keep positive d lxfer hpc R TI T₂ a hR
    (PS T₂) (fun z => (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R T₂ z).symm),
    ← Matrix.mul_assoc]
  unfold arcHead
  rw [show placeHead (cP) TI TI T₂ (PS TI) * placeHead (cP) TI ([] : List (Cs.X pieceSort)) T₂ a =
      placeHead (cP) TI ([] : List (Cs.X pieceSort)) T₂ (PS TI * a) from placeBetween_mul hc.2 [] TI TI [] T₂ _ _, hΘ]

/-- **The pieces of the string commute with the insertion of a system of arcs fixed by its pieces**:
`T(T₁ T_I T₂) J = J T(T₁ T₂)`. -/
theorem pieceString_insJM (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := ([] : List (Cs.X pieceSort))) a)
    (hLa : LeftLinStr (frobRegAlg R) (A := TI) (B := ([] : List (Cs.X pieceSort))) a)
    (hΘ : PS TI * a = a) :
    ∀ T₁ : List (Cs.X pieceSort),
      PS (T₁ ++ (TI ++ T₂)) * insJM (cP) T₁ TI T₂ a = insJM (cP) T₁ TI T₂ a * PS (T₁ ++ T₂) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  intro T₁
  induction T₁ with
  | nil => exact pieceString_arcHead M xfer roots conj keep positive d lxfer hpc R TI T₂ a hR hΘ
  | cons x T₁ ih =>
    have hJ : LeftLinStr (frobRegAlg R) (A := T₁ ++ (TI ++ T₂)) (B := T₁ ++ ([] ++ T₂)) (insJM (cP) T₁ TI T₂ a) :=
      LeftLinStr.placeBetween hc (carrierPass_leftMul_conj_comm R _) T₁ T₂ hLa
    have hGJ := passOver_interchange (frobRegAlg R) hc.1 hc.2 hc.1 hc.2
      (pieceProj_passRight M xfer roots conj keep positive d lxfer hpc R x) hJ
    have hm : ∀ {A B C : List (Cs.X pieceSort)}
        (P : Matrix (Fin k × strType q (doubledWord A.length)) (Fin k × strType q (doubledWord B.length)) ℂ)
        (Q : Matrix (Fin k × strType q (doubledWord B.length)) (Fin k × strType q (doubledWord C.length)) ℂ),
        passOver (cP) P * passOver (cP) Q = passOver (cP) (P * Q) := fun P Q => passOver_mul hc.2 P Q
    show PS (x :: (T₁ ++ (TI ++ T₂))) * (passOver (cP) (insJM (cP) T₁ TI T₂ a)).submatrix
        (doubledSplit (T₁ ++ (TI ++ T₂)).length) (doubledSplit (T₁ ++ T₂).length) =
      (passOver (cP) (insJM (cP) T₁ TI T₂ a)).submatrix
        (doubledSplit (T₁ ++ (TI ++ T₂)).length) (doubledSplit (T₁ ++ T₂).length) * PS (x :: (T₁ ++ T₂))
    rw [pieceString, pieceString]
    refine (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (T₁ ++ (TI ++ T₂)).length) _).trans ?_
    refine Eq.trans ?_ (Matrix.submatrix_mul_equiv _ _ _ (doubledSplit (T₁ ++ T₂).length) _).symm
    refine congrArg (fun Mt => Matrix.submatrix Mt (doubledSplit (T₁ ++ (TI ++ T₂)).length)
      (doubledSplit (T₁ ++ T₂).length)) ?_
    change _ * passOver (cP) (PS (T₁ ++ (TI ++ T₂))) * _ = _ * (_ * passOver (cP) (PS (T₁ ++ T₂)))
    rw [Matrix.mul_assoc, hm, ih, ← hm, ← Matrix.mul_assoc, hGJ, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
