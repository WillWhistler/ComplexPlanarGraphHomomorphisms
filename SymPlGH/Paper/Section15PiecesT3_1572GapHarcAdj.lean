module

public import SymPlGH.Paper.Section15PiecesT3_1572Lemma
public import SymPlGH.Paper.Section15PiecesT3_1572GapHarcAdjAlg
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsAlg

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the words pass the projection of the arcs

* `arcPassLift_conjTranspose_pass`: the lift of every bundle passes `arc^*` (the adjoint of (15.arcpass), the passages
  being unitary);
* `arcDualPass_bundle`, `arcDualPass_word`: a bundle, and every word letter after letter, pass the coefficients of
  `arc^*`;
* `afterWord_arcKron_adj`: the operators of the coordinates of `T₂` placed after `T_I` follow `arc^* ⊗ 1`;
* `arcProjPass_holds`: **the target `ArcProjPass`**: they commute with `E_arc ⊗ 1 = ϰ⁻¹ (arc ⊗ 1)(arc ⊗ 1)^*`.

Paper: Lemma 15.76, (15.arcpass) and the proof.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {k : ℕ} {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem liftStrandPass_conjTranspose_mul_self {ρ : Matrix (V × U) (U × V) ℂ} (hρ : ρᴴ * ρ = 1) :
    (liftStrandPass (k := k) ρ)ᴴ * liftStrandPass (k := k) ρ = 1 := by
  unfold liftStrandPass
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hρ, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

theorem liftStrandPass_mul_conjTranspose_self {ρ : Matrix (V × U) (U × V) ℂ} (hρ : ρ * ρᴴ = 1) :
    liftStrandPass (k := k) ρ * (liftStrandPass (k := k) ρ)ᴴ = 1 := by
  unfold liftStrandPass
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hρ, Matrix.one_mul, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The inverse passage carries the unit back**: from the unit law `c (1 ⊗ e_y) = e_y ⊗ 1` and `c^* c = 1`,
`c^* (e_y ⊗ 1) = 1 ⊗ e_y`. -/
theorem passInv_unit {C : Matrix (Y × Fin k) (Fin k × Y) ℂ} (hC : Cᴴ * C = 1) (e : Fin k → ℂ)
    (hu : ∀ y' v y, ∑ u, e u * C (y', v) (u, y) = if y' = y then e v else 0) (m : Fin k) (y₁ y : Y) :
    ∑ v, Cᴴ (m, y₁) (y, v) * e v = if y₁ = y then e m else 0 := by
  have hI : ∀ u, ∑ y', ∑ v, Cᴴ (m, y₁) (y', v) * C (y', v) (u, y) = if (m, y₁) = (u, y) then 1 else 0 := by
    intro u
    have := congrFun (congrFun hC (m, y₁)) (u, y)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at this
    exact this
  calc ∑ v, Cᴴ (m, y₁) (y, v) * e v
      = ∑ y', ∑ v, Cᴴ (m, y₁) (y', v) * (if y' = y then e v else 0) := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    _ = ∑ y', ∑ v, Cᴴ (m, y₁) (y', v) * ∑ u, e u * C (y', v) (u, y) := by simp only [hu]
    _ = ∑ u, e u * ∑ y', ∑ v, Cᴴ (m, y₁) (y', v) * C (y', v) (u, y) := by
        simp only [Finset.mul_sum]
        rw [arcVec_sum_rot3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring
    _ = _ := by
        simp only [hI, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
        by_cases hy : y₁ = y
        · subst hy; simp
        · simp [hy]

end Abstract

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wf" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bP" => bundlePassB M xfer roots conj keep positive d

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PSc" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

/-- **The lift of every bundle passes the adjoint of an arc that it passes** (the adjoint of (15.arcpass)):
`R_{Z,∅} (1_Z ⊗_𝒩 arc^*) = (arc^* ⊗ 1_Z) R_{Z,T_I}`, the passages being unitary. -/
theorem arcPassLift_conjTranspose_pass {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a)
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    liftStrandPass (k := k) (coordinateCodeExchange (D := Z.L) (X := Unit)) *
        passOver (R.carrierPass (bundleJointCarrier lxfer (Wf) Z)) aᴴ =
      (aᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * liftStrandPass (k := k) (bP Z (doubledWord TI.length)) := by
  have harc := ha Z
  have hnil : bP Z (doubledWord ([] : List (Cs.X pieceSort)).length) = coordinateCodeExchange (D := Z.L) (X := Unit) :=
    bundlePassB_doubledWord_zero M xfer roots conj keep positive d lxfer hpc Z
  rw [hnil] at harc
  have hu0 := bundlePass_unitary (shoreFamily_mixedLiteral (M := M)) Z.base (doubledWord 0)
  have hu := bundlePass_unitary (shoreFamily_mixedLiteral (M := M)) Z.base (doubledWord TI.length)
  have hcc : coordinateCodeExchange (D := Z.L) (X := Unit) * (coordinateCodeExchange (D := Z.L) (X := Unit))ᴴ = 1 := by
    have e := hu0.2
    rw [show bundlePass Z.base (doubledWord 0) = coordinateCodeExchange (D := Z.L) (X := Unit) from
      bundlePassB_doubledWord_zero M xfer roots conj keep positive d lxfer hpc Z] at e
    exact e
  have h1 := liftStrandPass_conjTranspose_mul_self (k := k) hu.1
  have h2 := liftStrandPass_mul_conjTranspose_self (k := k) hcc
  have hadj := congrArg Matrix.conjTranspose harc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, passOver_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one] at hadj
  set Lρ := liftStrandPass (k := k) (bP Z (doubledWord TI.length))
  set L0 := liftStrandPass (k := k) (coordinateCodeExchange (D := Z.L) (X := Unit))
  set Po := passOver (R.carrierPass (bundleJointCarrier lxfer (Wf) Z)) aᴴ
  calc L0 * Po = L0 * (Po * (Lρᴴ * Lρ)) := by rw [h1, Matrix.mul_one]
    _ = L0 * (Po * Lρᴴ) * Lρ := by simp only [Matrix.mul_assoc]
    _ = L0 * (L0ᴴ * (aᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ))) * Lρ := by rw [hadj]
    _ = (L0 * L0ᴴ) * (aᴴ ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * Lρ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.one_mul]

/-- **A bundle passes the coefficients of `arc^*`** (Lemma 15.76, (15.arcpass) for `arc^*` at one bundle). -/
theorem arcDualPass_bundle {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a)
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    ArcDualPass (bP Z (doubledWord TI.length)) (R.carrierPass (bundleJointCarrier lxfer (Wf) Z))
      (fun y s => ∑ n, (frobRegAlg R).unit n * aᴴ (s, ()) (n, y)) :=
  arcDualPass_of_arc (e := (frobRegAlg R).unit)
    (fun l v h => R.carrierPass_unit (bundleJointCarrier lxfer (Wf) Z) l v h)
    (R.carrierPass_unitary _).2 (arcPassLift_conjTranspose_pass M xfer roots conj keep positive d lxfer hpc R a ha Z)

/-- **Every word passes the coefficients of `arc^*`**, letter after letter. -/
theorem arcDualPass_word {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a) :
    ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    ArcDualPass (wordStrPass M xfer roots conj keep positive d hpc TI.length U)
      (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U))
      (fun y s => ∑ n, (frobRegAlg R).unit n * aᴴ (s, ()) (n, y))
  | [] => by
    have hc := carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc (Wf) R
    refine arcDualPass_nil (wordStrPass M xfer roots conj keep positive d hpc TI.length [])
      (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc [])) (fun y y' => rfl) ?_
    intro i s
    change R.carrierPass (jointLegCarrier lxfer (Wf) []) ((), i) (s, ()) = _
    rw [hc]
    rfl
  | Z :: U => by
    have hc := carrierPass_tensor R (bundleJointCarrier lxfer (Wf) Z)
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)
    refine arcDualPass_cons (wordStrPass M xfer roots conj keep positive d hpc TI.length (Z :: U))
      (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (Z :: U)))
      (fun y l'' w'' h w y' => rfl) ?_ (arcDualPass_bundle M xfer roots conj keep positive d lxfer hpc R a ha Z)
      (arcDualPass_word a ha U)
    intro l'' w'' s i h w
    change R.carrierPass ((bundleJointCarrier lxfer (Wf) Z).tensor
      (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U)) ((l'', w''), s) (i, (h, w)) = _
    rw [hc]
    exact SymPlGH.CopyPartition.successiveCarrierPassage_apply _ _ _ _ _ _ _ _

/-- The coefficients of `arc^* C^*` are those of `arc^*` on `1 ⊗ e_y`, by the unit law of the passage `C`. -/
theorem arcAdj_coeff_eq {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ) (y : strType q (doubledWord TI.length))
    (s : Fin k) :
    ∑ u, (frobRegAlg R).unit u * (aᴴ * (numPassString (cP) TI)ᴴ) (s, ()) (y, u) =
      ∑ n, (frobRegAlg R).unit n * aᴴ (s, ()) (n, y) := by
  have hC := (numPassString_unitary (R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    TI).1
  have hu : ∀ y' v y, ∑ u, (frobRegAlg R).unit u * numPassString (cP) TI (y', v) (u, y) =
      if y' = y then (frobRegAlg R).unit v else 0 := by
    intro y' v y
    have e := R.carrierPass_unit (jointLegCarrier lxfer (Wf) (doubledWord TI.length)) y' v y
    rw [carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc (Wf) R TI] at e
    exact e
  have hI := passInv_unit hC (frobRegAlg R).unit hu
  calc ∑ u, (frobRegAlg R).unit u * (aᴴ * (numPassString (cP) TI)ᴴ) (s, ()) (y, u)
      = ∑ m, ∑ y₁, aᴴ (s, ()) (m, y₁) * ∑ v, (numPassString (cP) TI)ᴴ (m, y₁) (y, v) * (frobRegAlg R).unit v := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
        conv_rhs => rw [arcVec_sum_rot3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          ring
    _ = _ := by
        simp only [hI, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **`arc^* C^*` is of left-multiplication type**, `arc` being right-linear. -/
theorem arcAdj_leftType {TI : List (Cs.X pieceSort)}
    (a : Matrix (Fin k × strType q (doubledWord TI.length))
      (Fin k × strType q (doubledWord ([] : List (Cs.X pieceSort)).length)) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := []) a) (m : Fin k) (y : strType q (doubledWord TI.length))
    (n : Fin k) :
    (aᴴ * (numPassString (cP) TI)ᴴ) (m, ()) (y, n) =
      ∑ s, (∑ u, (frobRegAlg R).unit u * (aᴴ * (numPassString (cP) TI)ᴴ) (s, ()) (y, u)) *
        (frobRegAlg R).mul m (s, n) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hT := passString_comm_of_rightString (𝒩 := frobRegAlg R) hc hR
  set G := numPassString (cP) TI * a * (numPassString (cP) ([] : List (Cs.X pieceSort)))ᴴ with hG
  have hT' : ∀ z, Gᴴ * ((1 : Matrix (strType q (doubledWord TI.length)) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) =
      ((1 : Matrix (strType q (doubledWord ([] : List (Cs.X pieceSort)).length)) _ ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) *
        Gᴴ := by
    intro z
    have e := hT (rightStar (frobRegAlg R) z)
    rw [← SignedCoordsAt.rightMulR_conjTranspose_rightStar R z] at e
    have e2 := congrArg Matrix.conjTranspose e
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] at e2
    simpa only [Matrix.mul_assoc, hG, Matrix.conjTranspose_mul] using e2.symm
  have hpn : ∀ (F : Matrix (Fin k × strType q (doubledWord ([] : List (Cs.X pieceSort)).length))
      (strType q (doubledWord TI.length) × Fin k) ℂ) (m : Fin k)
      (y : strType q (doubledWord TI.length)) (n : Fin k),
      ((numPassString (cP) ([] : List (Cs.X pieceSort))) * F) ((), m) (y, n) = F (m, ()) (y, n) := by
    intro F m y n
    simp [numPassString, passNil, Matrix.mul_apply, Fintype.sum_prod_type]
  have hGe : Gᴴ = numPassString (cP) ([] : List (Cs.X pieceSort)) * (aᴴ * (numPassString (cP) TI)ᴴ) := by
    simp only [hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have e := eq_leftType_of_comm_rightMul (frobRegAlg R) hT' () m y n
  rw [hGe, hpn] at e
  simp only [hpn] at e
  exact e

/-- **The operators of the coordinates of `T₂` follow `arc^* ⊗ 1`** (Lemma 15.76, (15.arcpass) for `arc^*`):
`X_h (arc^* ⊗ 1) = (arc^* ⊗ 1) X_h^{after T_I}`. -/
theorem afterWord_arcKron_adj {TI : List (Cs.X pieceSort)} (T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := []) a)
    (ha : ArcPassLift M xfer roots conj keep positive d lxfer hpc (Wf) R (A := TI) (B := []) a)
    (h : WL (zw T₂.length)) :
    UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h) * arcKronAdj aᴴ =
      arcKronAdj aᴴ * afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
        (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hP := arcDualPass_word M xfer roots conj keep positive d lxfer hpc R a ha (zw T₂.length)
  refine afterWord_arcAdj (frobRegAlg R) (numPassString (cP) TI) (numPassString_unitary hc TI).1
    (PWs M xfer roots conj keep positive d hpc T₂ TI)
    (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))
    (wordNumPass M xfer roots conj keep positive d lxfer hpc R T₂.length).cinv (fun h s => ?_) aᴴ
    (fun y s => ∑ u, (frobRegAlg R).unit u * (aᴴ * (numPassString (cP) TI)ᴴ) (s, ()) (y, u))
    (arcAdj_leftType M xfer roots conj keep positive d lxfer hpc R a hR) (fun h j i y' => ?_) h
  · simp only [stringChartU_unitVecW]
    exact passedSlice_exchange (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _) _ _
      (chart_string_natural M xfer roots conj keep positive d lxfer hpc R T₂.length) h s
  · simp only [arcAdj_coeff_eq M xfer roots conj keep positive d lxfer hpc R a,
      PWs_eq_wordStrPass M xfer roots conj keep positive d lxfer hpc T₂ TI]
    exact arcDualPass_coeff (R.carrierPass_unitary _).1 hP h j i y'

theorem arcKron_mul_conjTranspose {Y T : Type} [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    (a : Matrix (Fin k × Y) (Fin k × Unit) ℂ) :
    (a * aᴴ) ⊗ₖ (1 : Matrix T T ℂ) = arcKron (T := T) a * (arcKron (T := T) a)ᴴ := by
  ext ⟨⟨m, y⟩, t⟩ ⟨⟨m', y'⟩, t'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, arcKron, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, star_mul', star_ite, star_one, star_zero]
  by_cases ht : t = t'
  · subst ht; simp
  · simp [ht]

/-- **The target `ArcProjPass` holds**: the operators of the coordinates of `T₂` placed after `T_I` commute with the
projection `E_arc ⊗ 1` of every system of labelled arcs on `T_I` cut by elements of `𝒞` (Lemma 15.76, (15.arcpass)
for `arc` and `arc^*`). -/
theorem arcProjPass_holds (O : OuterOpening (shoreFamily M)) :
    ArcProjPass M xfer roots conj keep positive d lxfer hpc R O := by
  intro Sc hSc TI a ha κ et z hz T₂ h
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hbim := arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun w hw => (hSc w hw).1) ha
  have hAP := arcSystemM_printed_liftPass M xfer roots conj keep positive d lxfer hpc R O hSc ha
  have harc := wordArcCoeff_holds M xfer roots conj keep positive d lxfer hpc R O hSc ha T₂
  set X := afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
    (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')) with hX
  have hS3 : X * arcKron a = arcKron a * UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h) := by
    refine afterWord_arc (frobRegAlg R) (numPassString (cP) TI) (numPassString_unitary hc TI).1 _ _
      (wordNumPass M xfer roots conj keep positive d lxfer hpc R T₂.length).cinv (fun h s => ?_) a _
      (arc_leftType M xfer roots conj keep positive d lxfer hpc R TI a hbim.1) harc h
    simp only [stringChartU_unitVecW]
    exact passedSlice_exchange (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _) _ _
      (chart_string_natural M xfer roots conj keep positive d lxfer hpc R T₂.length) h s
  have hS4 := afterWord_arcKron_adj M xfer roots conj keep positive d lxfer hpc R T₂ a hbim.1 hAP h
  rw [hz, Matrix.smul_kronecker, arcKron_mul_conjTranspose, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, hS3, Matrix.mul_assoc, arcKron_conjTranspose, hS4, ← Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
