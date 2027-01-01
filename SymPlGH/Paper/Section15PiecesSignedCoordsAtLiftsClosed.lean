module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsCalc
public import SymPlGH.Paper.Section15Lemma1572ClauseFive

/-!
# The closed diagrams of the lifts are scalars on a cut

At a cut `e` of the calculus of the lifts (`LiftCut`) that is a cut under a projection of `𝒞` (Lemma 15.72(iii)), a map
of the calculus of the lifts at the cut from the empty word to itself is `(L_e ⊗ 1) g` for combinations of maps `g` of
the lifts of the empty word, closed diagrams of the lifts. Such a `g` is a map `T` of `𝒩` commuting with the two actions
and passed by the lift of every bundle; it lies in `𝒞`, and so it is a scalar on `e`.

* `closedLift_passNatural`: a map of the lifts of the empty word is natural for the passage of `𝒩` through every
  bundle;
* `cutLiftCalc_closedScalars`: **the closed diagrams of the lifts are scalars on the cut**, `h = c (L_e ⊗ 1)`;
* `wordLiftCalc_closedScalars_of_cut`: the closed diagrams of the calculus of words over the lifts are scalars.

Paper: the proof of Lemma 15.72 (*the calculus of the lifts*); Lemmas 15.71 and 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- The operator of `𝒩` of a map of the lifts of the empty word. -/
def closedOp (g : Matrix (LL k []) (LL k []) ℂ) : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => g (a, ()) (b, ())

theorem eq_closedOp_kron (g : Matrix (LL k []) (LL k []) ℂ) :
    g = closedOp M xfer roots conj keep positive d hpc g ⊗ₖ
      (1 : Matrix (wordL M xfer roots conj keep positive d hpc []) (wordL M xfer roots conj keep positive d hpc []) ℂ) := by
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [closedOp, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem closedOp_comm {g : Matrix (LL k []) (LL k []) ℂ} {X : Matrix (Fin k) (Fin k) ℂ}
    (h : g * (X ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc [])
        (wordL M xfer roots conj keep positive d hpc []) ℂ)) =
      (X ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc [])
        (wordL M xfer roots conj keep positive d hpc []) ℂ)) * g) :
    closedOp M xfer roots conj keep positive d hpc g * X = X * closedOp M xfer roots conj keep positive d hpc g := by
  rw [eq_closedOp_kron M xfer roots conj keep positive d hpc g, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul] at h
  ext a b
  have := congrFun (congrFun h (a, ())) (b, ())
  simpa [Matrix.kroneckerMap_apply] using this

/-- **A map of the lifts of the empty word is natural for the passage of `𝒩` through every bundle.** -/
theorem closedLift_passNatural {g : Matrix (LL k []) (LL k []) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) (Z : LO) :
    MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z))
      (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z))
      (closedOp M xfer roots conj keep positive d hpc g) := by
  set P := R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z) with hP
  set T := closedOp M xfer roots conj keep positive d hpc g with hT
  have hcross := hg.2.2.2 Z
  rw [liftWordCross_nil_left, Matrix.mul_one, Matrix.one_mul] at hcross
  have key : ∀ a b (z' z : Z.L), T a b * (if z' = z then 1 else 0) =
      ∑ y : Z.L, ∑ b₁, ∑ b₂, star (P (y, b₁) (a, z')) * T b₁ b₂ * P (y, b₂) (b, z) := by
    intro a b z' z
    have h := congrFun (congrFun hcross (a, (z', ()))) (b, (z, ()))
    rw [liftWordProd_one_right_apply, liftWordProd_one_left_apply] at h
    simp only [wordAppend_nil_apply, wordAppend_single_apply, wordAppend_cons_apply, sum_wordL_cons, sum_wordL_nil,
      wordPass_cons, wordPass_nil, passComp, passNil, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, wordL_nil_append_eq, wordL_cons_mk_eq, wordL_single_append_mk_eq, wordL_nil_eq,
      and_true] at h
    refine Eq.trans ?_ (h.trans ?_)
    · by_cases hz : z' = z
      · subst hz
        simp [hT, closedOp]
      · have hz' : ¬ (@Eq (wordL M xfer roots conj keep positive d hpc [Z]) (z', ()) (z, ())) := fun h' =>
          hz (congrArg Prod.fst h')
        simp only [hz, hz', ↓reduceIte, mul_zero]
    · rfl
  have hK : T ⊗ₖ (1 : Matrix Z.L Z.L ℂ) = Pᴴ * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ T) * P := by
    ext ⟨a, z'⟩ ⟨b, z⟩
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, key]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  unfold MatrixPassNatural
  rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (R.carrierPass_unitary _).2, Matrix.one_mul]

/-- `L_e T = c L_e` for a map `T` commuting with the left multiplications, when `e t = c e` for `t = T 1`. -/
theorem leftMulR_mul_eq_smul {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e) (T : Matrix (Fin k) (Fin k) ℂ)
    (hTL : ∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T) {c : ℂ}
    (hc : regAlgProd (frobRegAlg R) e (T *ᵥ (frobRegAlg R).unit) = c • e) :
    leftMulR (frobRegAlg R) e * T = c • leftMulR (frobRegAlg R) e := by
  set A := frobRegAlg R
  have hmu := frobRegAlg_mul_unit R
  have hA := frobRegAlg_assoc R
  set t := T *ᵥ A.unit
  have hmv : ∀ X Y : Matrix (Fin k) (Fin k) ℂ, (∀ v, X *ᵥ v = Y *ᵥ v) → X = Y := fun X Y h =>
    Matrix.toLin'.injective (LinearMap.ext fun v => by simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, h])
  refine hmv _ _ fun v => ?_
  have hTv : T *ᵥ v = regAlgProd A v t := by
    conv_lhs => rw [← eq_leftMulR_mulVec_unit hmu v, Matrix.mulVec_mulVec, hTL v, ← Matrix.mulVec_mulVec]
    rw [← regAlgProd_eq_leftMulR]
  rw [← Matrix.mulVec_mulVec, hTv, ← regAlgProd_eq_leftMulR, ← regAlgProd_assoc' hA hmu,
    regAlgProd_comm_of_central he, regAlgProd_assoc' hA hmu, hc, Matrix.smul_mulVec, ← regAlgProd_eq_leftMulR,
    regAlgProd_eq_leftMulR A v, Matrix.mulVec_smul, ← regAlgProd_eq_leftMulR, regAlgProd_comm_of_central he]

/-- **The closed diagrams of the lifts are scalars on a cut** (the proof of Lemma 15.72; Lemmas 15.71 and 15.72(iii)):
at a cut `e` under a projection `k` of `𝒞`, every map of the calculus of the lifts at the cut from the empty word to
itself is a multiple of the identity `L_e ⊗ 1` of the empty word. -/
theorem cutLiftCalc_closedScalars (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk E.e) :
    ∀ h ∈ (CL E.e).maps [] [], ∃ c : ℂ, h = c • Lf [] E.e := by
  intro h hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    set T := closedOp M xfer roots conj keep positive d hpc g
    have hTL : ∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T := fun a =>
      closedOp_comm M xfer roots conj keep positive d hpc (hg.2.1 a)
    have hTR : ∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T := fun a => by
      have h2 := hg.2.2.1 a
      rw [wordRight_nil_eq] at h2
      exact closedOp_comm M xfer roots conj keep positive d hpc h2
    obtain ⟨c, hc⟩ := cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O he T hTL hTR
      fun B _ => closedLift_passNatural M xfer roots conj keep positive d lxfer hpc hper R hg B
    refine ⟨c, ?_⟩
    have hL := leftMulR_mul_eq_smul M xfer roots conj keep positive d lxfer hpc R E.central.1 T hTL hc
    unfold wordLeft
    rw [eq_closedOp_kron M xfer roots conj keep positive d hpc g, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hL,
      Matrix.smul_kronecker]
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by rw [add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a * c, by rw [smul_smul]⟩

/-- **The closed diagrams of the calculus of words over the lifts are scalars** at a cut under a projection of `𝒞`. -/
theorem wordLiftCalc_closedScalars_of_cut (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O kk E.e) {κ : Type} (gl : κ → LO) :
    ClosedScalars (wordLiftCalc M xfer roots conj keep positive d lxfer hpc hper R E gl) :=
  wordLiftCalc_closedScalars M xfer roots conj keep positive d lxfer hpc hper R E gl
    (cutLiftCalc_closedScalars M xfer roots conj keep positive d lxfer hpc hper R E O he)

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
