module

public import SymPlGH.Paper.Section15Lemma1576Scalar
public import SymPlGH.Paper.Section15Lemma1576Junction
public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Holds
public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs
public import SymPlGH.Paper.Section15Lemma1572Printed

/-!
# Lemma 15.76: the projection of the arcs and the insertion

* `arcSystemM_mono`: a system of labelled arcs stays one when more cuts are allowed;
* `arc_leftLin`, `arc_rightLin`, `arc_adj_leftLin`, `arc_adj_rightLin`: the arcs and their adjoints commute with the
  two actions;
* `arcProjection_idem`, `arcProj_herm`, `arcProj_stringLiftOp`: `E_arc = ϰ⁻¹ arc arc^*` is a realisable projection on
  `T_I` commuting with the two actions, a map of the lifts on the string;
* `insertion_proj`: for a realisable projection `X` on the string `T₁ T₂` cut by `e`, commuting with the two actions,
  `ins(X)` is `ϰ` times a realisable projection commuting with the two actions.

Paper: Lemma 15.76.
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer Wc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc



set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R


/-- **A system of labelled arcs stays one when more cuts are allowed.** -/
theorem arcSystemM_mono {ι : Type} {c : Matrix (strType q [false, true] × Fin k) (Fin k × strType q [false, true]) ℂ}
    {Θ : ι → Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {𝒩 : RegAlgebra (Fin k) ℂ}
    {Sc Sc' : (Fin k → ℂ) → Prop} (h : ∀ z, Sc z → Sc' z) {Ms : List ι} {a}
    (ha : ArcSystemM c Θ Sc 𝒩 Ms a) : ArcSystemM c Θ Sc' 𝒩 Ms a := by
  induction ha with
  | cup x y => exact .cup x y
  | side _ _ ih1 ih2 => exact .side ih1 ih2
  | enclose _ _ ih1 ih2 => exact .enclose ih1 ih2
  | reader x _ ih => exact .reader x ih
  | cut hz _ ih => exact .cut (h _ hz) ih

section Arcs

variable {Sc : (Fin k → ℂ) → Prop}
  (hSc : ∀ w, Sc w → RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R w)
  {TI : List (Cs.X pieceSort)}
  {a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ}
  (ha : ArcSystemM (cP) (pieceProj M xfer roots conj keep positive d lxfer hpc R) Sc (frobRegAlg R) TI a)

include hSc ha in
theorem arc_leftLin (x : Fin k → ℂ) :
    (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) * a =
      a * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) :=
  (arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun z hz => (hSc z hz).1) ha).2 x

include hSc ha in
theorem arc_rightLin (w : Fin k → ℂ) : a * Nr 0 w = Nr TI.length w * a := by
  have h := (arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun z hz => (hSc z hz).1) ha).1 w
  rw [rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w,
    rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w] at h
  exact h

include hSc ha in
theorem arc_adj_leftLin (x : Fin k → ℂ) :
    aᴴ * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) =
      (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) * aᴴ := by
  have hx : (leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) x))ᴴ = leftMulR (frobRegAlg R) x := by
    rw [frobRegAlg_leftMulR_adj, frobRegAlg_star_star M xfer roots conj keep positive d lxfer hpc R]
  have h := congrArg Matrix.conjTranspose
    (arc_leftLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha (regAlgStar (frobRegAlg R) x))
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hx] at h
  exact h

include hSc ha in
theorem arc_adj_rightLin (w : Fin k → ℂ) : aᴴ * Nr TI.length w = Nr 0 w * aᴴ := by
  have h := congrArg Matrix.conjTranspose
    (arc_rightLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha (rightStar (frobRegAlg R) w))
  simp only [Matrix.conjTranspose_mul, numRightString_conjTranspose,
    frobRegAlg_rightStar_rightStar M xfer roots conj keep positive d lxfer hpc R] at h
  exact h.symm

variable {ϰ : ℝ} (hϰ : ϰ ≠ 0) {kk : Fin k → ℂ}
  (haa : aᴴ * a = (ϰ : ℂ) • (leftMulR (frobRegAlg R) kk ⊗ₖ
    (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))
  (hcut : a * (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) = a)

include hϰ haa hcut in
/-- `E_arc = ϰ⁻¹ arc arc^*` is idempotent. -/
theorem arcProjection_idem : ((ϰ : ℂ)⁻¹ • (a * aᴴ)) * ((ϰ : ℂ)⁻¹ • (a * aᴴ)) = (ϰ : ℂ)⁻¹ • (a * aᴴ) := by
  have hϰ' : (ϰ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϰ
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, haa, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.mul_assoc, hcut, smul_smul]
  congr 1
  field_simp

/-- `E_arc` is self-adjoint. -/
theorem arcProj_herm : ((ϰ : ℂ)⁻¹ • (a * aᴴ))ᴴ = (ϰ : ℂ)⁻¹ • (a * aᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_inv₀,
    Complex.star_def, Complex.conj_ofReal]

include hSc ha in
theorem arcProj_left (x : Fin k → ℂ) :
    (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) *
        ((ϰ : ℂ)⁻¹ • (a * aᴴ)) =
      ((ϰ : ℂ)⁻¹ • (a * aᴴ)) *
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord TI.length)) (strType q (doubledWord TI.length)) ℂ)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, arc_leftLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha,
    Matrix.mul_assoc, ← arc_adj_leftLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha, Matrix.mul_assoc]

include hSc ha in
theorem arcProj_right (w : Fin k → ℂ) :
    ((ϰ : ℂ)⁻¹ • (a * aᴴ)) * Nr TI.length w = Nr TI.length w * ((ϰ : ℂ)⁻¹ • (a * aᴴ)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, arc_adj_rightLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha,
    ← Matrix.mul_assoc, arc_rightLin M xfer roots conj keep positive d lxfer hpc hper R hSc ha, Matrix.mul_assoc]

include positive hSc ha hϰ in
theorem arcProj_realisable :
    LNR (JL (doubledWord TI.length)) (JL (doubledWord TI.length)) (Ls (doubledWord TI.length)) (Ls (doubledWord TI.length))
      ((ϰ : ℂ)⁻¹ • (a * aᴴ)) := by
  have hr := arcSystemM_liftRealisable M xfer roots conj keep positive d lxfer hpc hper R (fun w hw => (hSc w hw).2.2.2) ha
  exact liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R
    (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hr
      (liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R hr))
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hϰ))

include positive hSc ha hϰ haa hcut in
/-- **`E_arc` is a map of the lifts on the string `T_I`** (Lemma 15.76): a realisable projection commuting with the
two actions, passed by the lifts of the objects of grade zero (the projection rule). -/
theorem arcProj_stringLiftOp (O : OuterOpening (shoreFamily M)) :
    StringLiftOp M xfer roots conj keep positive d lxfer hpc hper R TI.length ((ϰ : ℂ)⁻¹ • (a * aᴴ)) := by
  have hreal := arcProj_realisable M xfer roots conj keep positive d lxfer hpc hper R hSc ha hϰ
  have hl := arcProj_left M xfer roots conj keep positive d lxfer hpc hper R hSc ha (ϰ := ϰ)
  have hr := arcProj_right M xfer roots conj keep positive d lxfer hpc hper R hSc ha (ϰ := ϰ)
  refine ⟨hreal, hl, hr, ?_⟩
  exact stringLiftPassed_holds M xfer roots conj keep positive d lxfer hpc hper R O
    (partCFamily_exists_nonempty M xfer roots conj keep positive d hpc) TI.length
    ⟨hreal, arcProjection_idem M xfer roots conj keep positive d lxfer hpc R hϰ haa hcut, hl, hr⟩

set_option maxHeartbeats 1600000 in
include positive hSc ha hϰ haa hcut in
/-- **The insertion of the arcs into a realisable projection on the string** (Lemma 15.76): for a realisable
projection `X` on `T₁ T₂`, cut by `e` and by the pieces (`(L_e ⊗ 1) T₁T₂ X = X`), commuting with the two actions, where
`(L_e ⊗ 1) T₁ = T₁ ρ(k)` for the central projection `k` cutting the arcs, `ins(X) = J X J^*` is `ϰ` times a realisable
projection on `T₁ T_I T₂` commuting with the two actions: `J^* J = ϰ` times the cut by `k` at the junction, which fixes
`X`. -/
theorem insertion_proj (T₁ T₂ : List (Cs.X pieceSort)) (hkk : RegAlgCentral (frobRegAlg R) kk)
    (hkk2 : regAlgProd (frobRegAlg R) kk kk = kk) {e : Fin k → ℂ}
    (hjun : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord T₁.length)) (strType q (doubledWord T₁.length)) ℂ)) *
      Ps T₁ = Ps T₁ * Nr T₁.length kk)
    {X : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ}
    (hXr : LNR (JL (doubledWord (T₁ ++ T₂).length)) (JL (doubledWord (T₁ ++ T₂).length))
      (Ls (doubledWord (T₁ ++ T₂).length)) (Ls (doubledWord (T₁ ++ T₂).length)) X) (hXi : X * X = X)
    (hXe : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
      (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) * Ps (T₁ ++ T₂) * X = X)
    (hXl : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
      (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) * X = X * (leftMulR (frobRegAlg R) z ⊗ₖ
        (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length)) (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)))
    (hXrt : ∀ z, X * Nr (T₁ ++ T₂).length z = Nr (T₁ ++ T₂).length z * X) :
    ∃ Y : Matrix (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
        (Fin k × strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ,
      LNR (JL (doubledWord (T₁ ++ (TI ++ T₂)).length)) (JL (doubledWord (T₁ ++ (TI ++ T₂)).length))
        (Ls (doubledWord (T₁ ++ (TI ++ T₂)).length)) (Ls (doubledWord (T₁ ++ (TI ++ T₂)).length)) Y ∧ Y * Y = Y ∧
      (∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
        (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) * Y = Y * (leftMulR (frobRegAlg R) z ⊗ₖ
          (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ))) ∧
      (∀ z, Y * Nr (T₁ ++ (TI ++ T₂)).length z = Nr (T₁ ++ (TI ++ T₂)).length z * Y) ∧
      insM (cP) T₁ TI T₂ a X = (ϰ : ℂ) • Y := by
  have hϰ' : (ϰ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϰ
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hLR := leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R)
  have hcL : ∀ (y : Cs.X pieceSort) (x w : Fin k → ℂ), numPassString (cP) [y] *
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ)) *
          (numPassString (cP) [y])ᴴ *
        ((1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) =
      ((1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
        (numPassString (cP) [y] *
        (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord [y].length)) (strType q (doubledWord [y].length)) ℂ)) *
          (numPassString (cP) [y])ᴴ) := by
    intro y x w
    rw [← carrierPass_jointLeg_eq M xfer roots conj keep positive d lxfer hpc _ R [y]]
    exact carrierPass_leftMul_conj_comm R _ x w
  have hbim := arcSystemM_printed_bimodule M xfer roots conj keep positive d lxfer hpc R (fun z hz => (hSc z hz).1) ha
  set J := insJM (cP) T₁ TI T₂ a with hJ
  have hJr : LNR (JL (doubledWord (T₁ ++ T₂).length)) (JL (doubledWord (T₁ ++ (TI ++ T₂)).length))
      (Ls (doubledWord (T₁ ++ T₂).length)) (Ls (doubledWord (T₁ ++ (TI ++ T₂)).length)) J :=
    placeBetween_realisable M xfer roots conj keep positive d lxfer hpc hper R T₁ TI [] T₂
      (arcSystemM_liftRealisable M xfer roots conj keep positive d lxfer hpc hper R (fun w hw => (hSc w hw).2.2.2) ha)
  -- `J^* J = ϰ Q`, and `Q X = X`
  set Q : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ :=
    placeBetween (cP) T₁ [] [] T₂
      (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) with hQ
  have hJJ : Jᴴ * J = (ϰ : ℂ) • Q := by
    rw [hJ, insJM_adj_mul hc.2, haa, placeBetween_smul]
  set Le : Matrix (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) (Fin k × strType q (doubledWord (T₁ ++ T₂).length)) ℂ :=
    leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
      (strType q (doubledWord (T₁ ++ T₂).length)) ℂ) with hLe
  have hjc : Q * (Le * Ps (T₁ ++ T₂)) = Le * Ps (T₁ ++ T₂) :=
    junction_cut M xfer roots conj keep positive d lxfer hpc R T₁ T₂ hkk hkk2 hjun
  have hQX : Q * X = X := by
    calc Q * X = Q * (Le * Ps (T₁ ++ T₂) * X) := by rw [hXe]
      _ = Q * (Le * Ps (T₁ ++ T₂)) * X := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hjc, hXe]
  -- linearity of `J` and `J^*`
  have hJl : LeftLinStr (frobRegAlg R) (A := T₁ ++ (TI ++ T₂)) (B := T₁ ++ ([] ++ T₂)) J :=
    LeftLinStr.placeBetween hc (fun x w => carrierPass_leftMul_conj_comm R _ x w) T₁ T₂ hbim.2
  have hJr' : RightLinStr (cP) (frobRegAlg R) (A := T₁ ++ (TI ++ T₂)) (B := T₁ ++ ([] ++ T₂)) J :=
    hbim.1.placeBetween hc hLR hcL T₁ T₂
  have hJrN : ∀ w, J * Nr (T₁ ++ T₂).length w = Nr (T₁ ++ (TI ++ T₂)).length w * J := by
    intro w
    have h := hJr' w
    rw [rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w,
      rightString_eq_numRightString M xfer roots conj keep positive d lxfer hpc R w] at h
    exact h
  have hJlA : ∀ x, Jᴴ * (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length))
        (strType q (doubledWord (T₁ ++ (TI ++ T₂)).length)) ℂ)) =
      (leftMulR (frobRegAlg R) x ⊗ₖ (1 : Matrix (strType q (doubledWord (T₁ ++ T₂).length))
        (strType q (doubledWord (T₁ ++ T₂).length)) ℂ)) * Jᴴ := by
    intro x
    have hx : (leftMulR (frobRegAlg R) (regAlgStar (frobRegAlg R) x))ᴴ = leftMulR (frobRegAlg R) x := by
      rw [frobRegAlg_leftMulR_adj, frobRegAlg_star_star M xfer roots conj keep positive d lxfer hpc R]
    have h := congrArg Matrix.conjTranspose (hJl (regAlgStar (frobRegAlg R) x))
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hx] at h
    exact h
  have hJrA : ∀ w, Jᴴ * Nr (T₁ ++ (TI ++ T₂)).length w = Nr (T₁ ++ T₂).length w * Jᴴ := by
    intro w
    have h := congrArg Matrix.conjTranspose (hJrN (rightStar (frobRegAlg R) w))
    simp only [Matrix.conjTranspose_mul, numRightString_conjTranspose,
      frobRegAlg_rightStar_rightStar M xfer roots conj keep positive d lxfer hpc R] at h
    exact h.symm
  have hins : insM (cP) T₁ TI T₂ a X = J * X * Jᴴ := rfl
  refine ⟨(ϰ : ℂ)⁻¹ • (J * X * Jᴴ), ?_, ?_, ?_, ?_, ?_⟩
  · exact liftNumberingRealisable_smul M xfer roots conj keep positive d lxfer hpc hper R
      (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
        (liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R hJr hXr)
        (liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R hJr))
      (inv_ne_zero hϰ')
  · have e1 : J * X * Jᴴ * (J * X * Jᴴ) = (ϰ : ℂ) • (J * X * Jᴴ) := by
      calc J * X * Jᴴ * (J * X * Jᴴ) = J * X * (Jᴴ * J) * X * Jᴴ := by simp only [Matrix.mul_assoc]
        _ = (ϰ : ℂ) • (J * X * (Q * X) * Jᴴ) := by
            rw [hJJ]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (ϰ : ℂ) • (J * X * Jᴴ) := by rw [hQX, Matrix.mul_assoc J X X, hXi]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e1, smul_smul]
    congr 1
    field_simp
  · intro z
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJl z, Matrix.mul_assoc J, hXl z, ← Matrix.mul_assoc,
      Matrix.mul_assoc (J * X), ← hJlA z, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  · intro z
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_assoc, hJrA z, ← Matrix.mul_assoc, Matrix.mul_assoc J, hXrt z, ← Matrix.mul_assoc, hJrN z,
      Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  · rw [hins, smul_smul, mul_inv_cancel₀ hϰ', one_smul]

end Arcs

end SymPlGH.Paper.Section15Steps
