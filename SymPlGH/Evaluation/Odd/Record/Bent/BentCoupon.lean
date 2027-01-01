module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Evaluation.Odd.Record.WordBends
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The bent coupon and its column at the outer region

Section 14 (the slot tests are inserted at `f`, and the result is glued to its mirror, the input port
`E_(a,b) F(Y)` being closed by its right cup and adjoint; at a right block the result is a squared norm, positive
exactly when this column is nonzero. For faithfulness, if the map after insertion of the cup
vanishes there, the other bend is appended
and the column is recovered by the snake; for cups and caps by the inverse rule, such a map needs no nontrivial
list; the genuine cup inserts `1_b`), read in the labelled frame of Section 14.

A tree of coupons natural at every lift, untwisted and without readers, has the value `1 ⊗ value` at the labels with
the list `1` at every node and the value `0` at every other labelling: a natural coupon of trivial twist passes the
reference (the unit law of the passages of its words and its left linearity), and the composition and tensor rules
of the lifted calculus reduce to those of the values. Bending the input word of a coupon to the right of its output
by the nested genuine cups of `Bend.cupW` puts the input reference of the coupon on the outer region of the bent
state, with nothing between them:

* `tensorConjVal_one_kron`: the tensor rule with a right arm acting on its letters alone is the Kronecker product;
* `LiftedLetters.wordPassageAt_c_unit`, `LiftedLetters.conjugate_eq_one_kron`: the passage of a word carries
  `1 ⊗ e_y` to `e_y ⊗ 1`, so a completion commuting with left multiplication is the matrix beside the identity;
* `Expr.IsOnes`, `LiftedLetters.unitL_natural`: **the value of a natural tree** is `1 ⊗ value` at the labels `1` and
  zero at every other labelling;
* `Expr.bentE`, `Expr.bentLabels`: the bent coupon `cupW w ; (k ⊗ 1_w)`, `wᵛ` the input word of `k`, and its labels
  with the list `g` at the coupon;
* `LiftedLetters.twColumnNonzero_of_bentE`: **at every labelling**, a nonzero column of the bent coupon at a block of
  its reference is a nonzero column of the coupon at that block, at the lift `leftLift w ρ`;
* `LiftedLetters.bentE_col_iff`: at the bent labels, the column of the bent coupon at the first matrix unit of a block
  is nonzero exactly when that of the coupon is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## The tensor rule with a right arm on its letters alone -/

section TensorKron

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- **With a right arm acting on its letters alone and one passage, the tensor rule is the Kronecker product.** -/
theorem tensorConjVal_one_kron (Q : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) (x : Matrix V' Y' 𝕜) :
    tensorConjVal Q Q z ((1 : Matrix Λ Λ 𝕜) ⊗ₖ x) =
      Matrix.of fun p q => z (p.1, p.2.1) (q.1, q.2.1) * x p.2.2 q.2.2 := by
  ext p q
  simp only [tensorConjVal, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h : ∀ y₁ s, ∑ s₂, (z * Q.cinv) (p.1, p.2.1) (y₁, s₂) * ((if s₂ = s then (1 : 𝕜) else 0) * x p.2.2 q.2.2) *
      Q.c (y₁, s) (q.1, q.2.1) = (z * Q.cinv) (p.1, p.2.1) (y₁, s) * Q.c (y₁, s) (q.1, q.2.1) * x p.2.2 q.2.2 := by
    intro y₁ s
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ s) h)]
    simp only [ite_true, one_mul]
    ring
  simp only [h]
  have e : ∑ y₁, ∑ s, (z * Q.cinv) (p.1, p.2.1) (y₁, s) * Q.c (y₁, s) (q.1, q.2.1) * x p.2.2 q.2.2 =
      (z * Q.cinv * Q.c) (p.1, p.2.1) (q.1, q.2.1) * x p.2.2 q.2.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y₁ _ => by rw [Finset.sum_mul]
  rw [e, Matrix.mul_assoc, Q.cinv_c, Matrix.mul_one]

end TensorKron

/-! ## Natural coupons of trivial twist pass the reference -/

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- The vector `1 ⊗ e_y` of the reference beside the coordinates of a word. -/
def unitLeft (w : List (Fin n)) (y : WordIdx T.dim w) : R.Reg × WordIdx T.dim w → L.K :=
  fun p => if p.2 = y then R.unit p.1 else 0

/-- The vector `e_y ⊗ 1` of the coordinates of a word beside the reference. -/
def unitRight (w : List (Fin n)) (y : WordIdx T.dim w) : WordIdx T.dim w × R.Reg → L.K :=
  fun p => if p.1 = y then R.unit p.2 else 0

/-- **The passage of a word at a lift carries `1 ⊗ e_y` to `e_y ⊗ 1`** (the unit law of Lemma 13.19, letter by letter
through the typed word). -/
theorem wordPassageAt_c_unit (laws : R.Laws) (w : List (Fin n)) (l : H) (y : WordIdx T.dim w) :
    (wordPassageAt T.σ (T.passage laws) w l).c *ᵥ T.unitLeft w y = T.unitRight w y := by
  have hc : ∀ (p : WordIdx T.dim w × R.Reg) (q : R.Reg × WordIdx T.dim w),
      (wordPassageAt T.σ (T.passage laws) w l).c p q =
        wordC R.passage (T.word w l) ((T.wordEquiv w l).symm p.1, p.2) (q.1, (T.wordEquiv w l).symm q.2) := by
    intro p q
    rw [T.wordPassageAt_eq_reindex laws w l]
    show (wordPassage (R.refPassage laws) (T.word w l)).c _ _ = _
    rw [wordPassage_c]
    rfl
  funext ⟨y', v⟩
  simp only [Matrix.mulVec, dotProduct, hc, unitLeft, unitRight, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [show (if y' = y then R.unit v else 0) =
      (if (T.wordEquiv w l).symm y' = (T.wordEquiv w l).symm y then R.unit v else 0) by
    simp only [(T.wordEquiv w l).symm.injective.eq_iff],
    ← RecordDatum.wordC_unit laws (T.word w l) ((T.wordEquiv w l).symm y') ((T.wordEquiv w l).symm y) v]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- The inverse passage of a word at a lift carries `e_y ⊗ 1` back to `1 ⊗ e_y`. -/
theorem wordPassageAt_cinv_unit (laws : R.Laws) (w : List (Fin n)) (l : H) (y : WordIdx T.dim w) :
    (wordPassageAt T.σ (T.passage laws) w l).cinv *ᵥ T.unitRight w y = T.unitLeft w y := by
  rw [← T.wordPassageAt_c_unit laws w l y, Matrix.mulVec_mulVec, (wordPassageAt T.σ (T.passage laws) w l).cinv_c,
    Matrix.one_mulVec]

/-- **A completion commuting with left multiplication passes the reference** (Lemma 13.19 and
Section 14): the conjugate of
a matrix by the passages of two words at lifts, twisted by `1`, is the matrix beside the identity of the reference. -/
theorem conjugate_eq_one_kron (laws : R.Laws) {Y V : List (Fin n)} (lY lV : H)
    (f : Matrix (WordIdx T.dim V) (WordIdx T.dim Y) L.K)
    (h : R.TwistedBy laws 1 (conjugate (wordPassageAt T.σ (T.passage laws) Y lY)
      (wordPassageAt T.σ (T.passage laws) V lV) f)) :
    conjugate (wordPassageAt T.σ (T.passage laws) Y lY) (wordPassageAt T.σ (T.passage laws) V lV) f =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f := by
  set U := conjugate (wordPassageAt T.σ (T.passage laws) Y lY) (wordPassageAt T.σ (T.passage laws) V lV) f with hU
  -- the value on `1 ⊗ e_y`
  have hval : ∀ y, U *ᵥ T.unitLeft Y y = ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f) *ᵥ T.unitLeft Y y := by
    intro y
    have hk : (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *ᵥ T.unitRight Y y = ∑ v, f v y • T.unitRight V v := by
      funext ⟨v', r⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, unitRight,
        Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ y) h)]
      rw [Finset.sum_eq_single v' (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ v') h)]
      simp only [ite_true]
      rw [Finset.sum_eq_single r (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ r) h)]
      simp
    rw [hU, conjugate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, T.wordPassageAt_c_unit laws Y lY y, hk,
      Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, T.wordPassageAt_cinv_unit laws V lV]
    funext ⟨r, v⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitLeft, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul,
      one_mul]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ v) h)]
    simp only [ite_true]
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ r) h)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ y) h)]
    simp
  -- both sides commute with left multiplication
  have hU' : ∀ x, U * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim Y) (WordIdx T.dim Y) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim V) (WordIdx T.dim V) L.K)) * U := by
    intro x
    have := h x
    rwa [Matrix.one_mulVec] at this
  have hF : ∀ x, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f) *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim Y) (WordIdx T.dim Y) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim V) (WordIdx T.dim V) L.K)) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f) := by
    intro x
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  -- the basis vector at `(r, y)` is the left multiplication by `e_r` of `1 ⊗ e_y`
  have hbasis : ∀ (r : R.Reg) (y : WordIdx T.dim Y),
      (leftMulR (R.regAlgebra laws) (R.ev r) ⊗ₖ (1 : Matrix (WordIdx T.dim Y) (WordIdx T.dim Y) L.K)) *ᵥ
        T.unitLeft Y y = Pi.single (r, y) 1 := by
    intro r y
    have hu := RecordDatum.leftMul_mulVec_unit laws (R.ev r)
    funext ⟨r', y'⟩
    have hr : ∑ s, R.leftMul (R.ev r) r' s * R.unit s = if r' = r then 1 else 0 := by
      have := congrFun hu r'
      simpa only [Matrix.mulVec, dotProduct, RecordDatum.ev] using this
    have e : ∀ s z, (leftMulR (R.regAlgebra laws) (R.ev r) ⊗ₖ
        (1 : Matrix (WordIdx T.dim Y) (WordIdx T.dim Y) L.K)) (r', y') (s, z) * T.unitLeft Y y (s, z) =
          if z = y then (if y' = y then R.leftMul (R.ev r) r' s * R.unit s else 0) else 0 := by
      intro s z
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply, R.leftMulR_eq laws]
      unfold unitLeft
      by_cases hz : z = y
      · subst hz
        by_cases hy : y' = z
        · simp [hy]
        · simp [hy]
      · simp [hz]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, e]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hy : y' = y
    · subst hy
      simp only [ite_true]
      rw [hr]
      by_cases hrr : r' = r
      · subst hrr
        simp
      · simp [hrr, Prod.ext_iff]
    · simp [hy, Prod.ext_iff]
  ext ⟨r', v⟩ ⟨r, y⟩
  have e1 : U (r', v) (r, y) = (U *ᵥ Pi.single (r, y) 1) (r', v) := by
    rw [Matrix.mulVec_single_one]
    rfl
  have e2 : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f) (r', v) (r, y) =
      (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ f) *ᵥ Pi.single (r, y) 1) (r', v) := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [e1, e2, ← hbasis r y, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU', hF, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hval]

end LiftedLetters

/-! ## The value of a tree of natural coupons -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}

/-- **The labels with the list `1` at every node** (Section 14: a natural map needs no nontrivial list); there are
none at a reader. -/
def IsOnes : ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → Prop
  | _, _, .coupon _, g => g = 1
  | _, _, .id _, g => g = 1
  | _, _, .read _, _ => False
  | _, _, .comp f g, ℓ => ℓ.1 = 1 ∧ IsOnes f ℓ.2.1 ∧ IsOnes g ℓ.2.2
  | _, _, .tensor f g, ℓ => ℓ.1 = 1 ∧ IsOnes f ℓ.2.1 ∧ IsOnes g ℓ.2.2

/-- The labels with the list `1` at every node have the list `1` at the root. -/
theorem top_of_isOnes : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e), IsOnes e ℓ → top e ℓ = 1
  | _, _, .coupon _, _, h => h
  | _, _, .id _, _, h => h
  | _, _, .read _, _, h => h.elim
  | _, _, .comp _ _, _, h => h.1
  | _, _, .tensor _ _, _, h => h.1

/-- **An expression without readers has labels with the list `1` at every node.** -/
theorem exists_isOnes {good : Fin S.coupons → Prop} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), SymPlGH.Record.Direct.ForcedBy good e →
      ∃ ℓ : Labels G readers e, IsOnes e ℓ
  | _, _, .coupon _, _ => ⟨(1 : G), rfl⟩
  | _, _, .id _, _ => ⟨(1 : G), rfl⟩
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
      obtain ⟨ℓf, hf⟩ := exists_isOnes f h.1
      obtain ⟨ℓg, hg⟩ := exists_isOnes g h.2
      exact ⟨((1 : G), ℓf, ℓg), rfl, hf, hg⟩
  | _, _, .tensor f g, h => by
      obtain ⟨ℓf, hf⟩ := exists_isOnes f h.1
      obtain ⟨ℓg, hg⟩ := exists_isOnes g h.2
      exact ⟨((1 : G), ℓf, ℓg), rfl, hf, hg⟩

end Expr

section TensorZero

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V'] [Fintype Y']

omit [Fintype V'] [Fintype Y'] in
/-- The tensor conjugation value with a zero left argument is zero. -/
theorem tensorConjVal_zero_left (PF PB : RefPassage Λ Y 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    tensorConjVal PF PB (0 : Matrix (Λ × V) (Λ × Y) 𝕜) x = 0 := by
  ext p q
  simp [tensorConjVal]

omit [Fintype V'] [Fintype Y'] in
/-- The tensor conjugation value with a zero right argument is zero. -/
theorem tensorConjVal_zero_right (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) :
    tensorConjVal PF PB z (0 : Matrix (Λ × V') (Λ × Y') 𝕜) = 0 := by
  ext p q
  simp [tensorConjVal]

end TensorZero

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

open Classical in
/-- **The value of a tree of natural coupons** (Section 14): an untwisted expression without readers
whose coupons are natural at every right lift has, at every right lift, the value `1 ⊗ value` at the labels with the
list `1` at every node and the value `0` at every other labelling. -/
theorem unitL_natural (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e →
      Expr.Untwisted T.σ e → ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers e),
        T.unitL laws mat A readers hreaders ρ e ℓ =
          if Expr.IsOnes e ℓ then (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat e else 0
  | _, _, .coupon k, hF, hU, ρ, g => by
      have htw : nodeTwist T.σ (S.input k) (S.output k) ρ = 1 :=
        nodeTwist_eq_one_of_untwisted (e := Expr.coupon k) hU ρ
      have hN : R.TwistedBy laws 1 (conjugate (wordPassageAt T.σ (T.passage laws) (S.input k)
          (leftLift T.σ (S.input k) ρ)) (wordPassageAt T.σ (T.passage laws) (S.output k)
            (leftLift T.σ (S.output k) ρ)) (mat k)) := by
        have h := hF ρ
        unfold RecordDatum.LiftNatural at h
        rwa [htw, hA.one] at h
      have hN' : R.TwistedBy laws (R.slotAction 1 * 1) (conjugate (wordPassageAt T.σ (T.passage laws) (S.input k)
          (leftLift T.σ (S.input k) ρ)) (wordPassageAt T.σ (T.passage laws) (S.output k)
            (leftLift T.σ (S.output k) ρ)) (mat k)) := by
        rw [laws.slotAction_one, Matrix.one_mul]
        exact hN
      rw [T.unitL_coupon ρ k g, htw, hA.one,
        RecordDatum.twPart_of_twistedBy laws (by rw [R.adj_one_reg, Matrix.mul_one]) hN',
        T.conjugate_eq_one_kron laws _ _ (mat k) hN]
      by_cases hg : g = 1
      · subst hg
        simp [Expr.IsOnes, Expr.value]
      · have hg' : ¬ (1 : R.Perms) = g := fun h => hg h.symm
        simp [Expr.IsOnes, hg, hg']
  | _, _, .id w, _, _, ρ, g => by
      rw [T.unitL_id_ite hA ρ w g]
      by_cases hg : g = 1
      · subst hg
        simp [Expr.IsOnes, Expr.value]
      · have hg' : ¬ (1 : R.Perms) = g := fun h => hg h.symm
        simp [Expr.IsOnes, hg, hg']
  | _, _, .read _, hF, _, _, _ => hF.elim
  | _, _, .comp f g, hF, hU, ρ, ℓ => by
      obtain ⟨k₀, ℓf, ℓg⟩ := ℓ
      rw [T.unitL_comp_ite hA ρ f g k₀ ℓf ℓg, unitL_natural hA hT f hF.1 hU.1 ρ ℓf,
        unitL_natural hA hT g hF.2 hU.2 ρ ℓg]
      by_cases hf : Expr.IsOnes f ℓf
      · by_cases hg : Expr.IsOnes g ℓg
        · rw [Expr.top_of_isOnes f ℓf hf, Expr.top_of_isOnes g ℓg hg, RecordDatum.act_one_right laws hA, one_mul]
          simp only [hf, hg, ite_true]
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          by_cases hk : (1 : R.Perms) = k₀
          · subst hk
            simp [Expr.IsOnes, hf, hg, Expr.value]
          · have hk' : ¬ k₀ = 1 := fun h => hk h.symm
            simp [Expr.IsOnes, hk, hk']
        · simp [Expr.IsOnes, hg]
      · simp [Expr.IsOnes, hf]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, hF, hU, ρ, ℓ => by
      obtain ⟨k₀, ℓf, ℓg⟩ := ℓ
      rw [T.unitL_tensor_ite hA hT ρ f g k₀ ℓf ℓg, tensorConjAt_eq_val]
      have hfv : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
          (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓf) =
            T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓf := rfl
      have hgv : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
          (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ g ℓg) =
            T.unitL laws mat A readers hreaders ρ g ℓg := rfl
      have hPB : leftLift T.σ u (leftLift T.σ v' ρ) = leftLift T.σ (u ++ u') ρ := by
        rw [← leftLift_eq_of_untwisted hU.2 ρ, leftLift_append]
      rw [hfv, hgv, unitL_natural hA hT f hF.1 hU.1 _ ℓf, unitL_natural hA hT g hF.2 hU.2 ρ ℓg, hPB]
      by_cases hf : Expr.IsOnes f ℓf
      · by_cases hg : Expr.IsOnes g ℓg
        · rw [Expr.top_of_isOnes f ℓf hf, Expr.top_of_isOnes g ℓg hg, RecordDatum.act_one_right laws hA, one_mul]
          simp only [hf, hg, ite_true]
          rw [tensorConjVal_one_kron]
          by_cases hk : (1 : R.Perms) = k₀
          · subst hk
            simp only [Expr.IsOnes, hf, hg, and_self, ite_true, Expr.value]
            ext ⟨r', o⟩ ⟨r, i⟩
            simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply,
              Equiv.coe_refl, Prod.map_apply, id_eq, mul_assoc]
          · have hk' : ¬ k₀ = 1 := fun h => hk h.symm
            simp [Expr.IsOnes, hk, hk']
        · simp only [hg, ite_false, tensorConjVal_zero_right]
          simp [Expr.IsOnes, hg]
      · simp only [hf, ite_false, tensorConjVal_zero_left]
        simp [Expr.IsOnes, hf]

end LiftedLetters

/-! ## The bent coupon -/

section Bent

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
  {V Y W : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] [DecidableEq Λ] in
/-- The extension of a map by the identity of a word, multiplied on the right by a matrix of the reference. -/
theorem extend_mul_kron (z : Matrix (Λ × V) (Λ × Y) 𝕜) (N : Matrix Λ Λ 𝕜) :
    (Matrix.of fun (p : Λ × (V × W)) (q : Λ × (Y × W)) =>
        if p.2.2 = q.2.2 then z (p.1, p.2.1) (q.1, q.2.1) else 0) *
      (N ⊗ₖ (1 : Matrix (Y × W) (Y × W) 𝕜)) =
      Matrix.of fun (p : Λ × (V × W)) (q : Λ × (Y × W)) =>
        if p.2.2 = q.2.2 then (z * (N ⊗ₖ (1 : Matrix Y Y 𝕜))) (p.1, p.2.1) (q.1, q.2.1) else 0 := by
  ext ⟨r', v, x⟩ ⟨r, y, x'⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_mul, zero_mul, mul_ite, mul_one, mul_zero]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ x) h)]
    by_cases hy : y₁ = y <;> simp [hy]
  · simp only [hx, ite_false]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun x₁ _ => ?_
    by_cases h1 : x = x₁
    · subst h1
      simp [hx]
    · simp [h1]

omit [Fintype V] [DecidableEq V] [DecidableEq Λ] [Fintype Λ] [Fintype Y] [DecidableEq Y] [Fintype W] in
/-- The extension by the identity of a word of the zero map is zero. -/
theorem extend_zero :
    (Matrix.of fun (p : Λ × (V × W)) (q : Λ × (Y × W)) =>
        if p.2.2 = q.2.2 then (0 : Matrix (Λ × V) (Λ × Y) 𝕜) (p.1, p.2.1) (q.1, q.2.1) else 0) = 0 := by
  ext p q
  simp

omit [Fintype V] [DecidableEq V] in
/-- **The cups are faithful**: a nonzero map extended by the identity of a word stays nonzero after the genuine
pairing of that word with its reversed dual word is inserted. -/
theorem extend_cup_ne_zero {V' Y' : Type} [Fintype Y'] [DecidableEq Y'] (z : Matrix (Λ × V) (Λ × Y) 𝕜)
    (hz : z ≠ 0) (cv : Matrix Y' Unit 𝕜) (e₁ : V' ≃ V × W) (e₂ : Y' ≃ Y × W) (φ : W → Y)
    (hφ : Function.Surjective φ) (hcv : ∀ d x, cv (e₂.symm (d, x)) () = if d = φ x then 1 else 0) :
    (Matrix.of fun (p : Λ × (V × W)) (q : Λ × (Y × W)) =>
        if p.2.2 = q.2.2 then z (p.1, p.2.1) (q.1, q.2.1) else 0).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) e₁) (Equiv.prodCongr (Equiv.refl Λ) e₂) *
      ((1 : Matrix Λ Λ 𝕜) ⊗ₖ cv) ≠ 0 := by
  obtain ⟨⟨r', y⟩, ⟨r, d⟩, hne⟩ : ∃ p q, z p q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hz (Matrix.ext hcon)
  obtain ⟨x, hx⟩ := hφ d
  intro h0
  have h1 := congrFun (congrFun h0 (r', e₁.symm (y, x))) (r, ())
  rw [Matrix.mul_apply, Matrix.zero_apply] at h1
  rw [← (Equiv.prodCongr (Equiv.refl Λ) e₂.symm).sum_comp] at h1
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Matrix.submatrix_apply, Matrix.of_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    hcv, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, one_mul] at h1
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ r) h)] at h1
  rw [Finset.sum_eq_single (φ x) (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)] at h1
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ x) h)] at h1
  simp only [ite_true] at h1
  rw [hx] at h1
  exact hne h1

end Bent

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- **The bent coupon** (Section 14: the input port is closed by its right cup): the input word `wᵛ` of the coupon
`k` bent to the right of its output by the nested genuine cups of `w`, the input reference of the coupon on the outer
region: `cupW w ; (k ⊗ 1_w)`. -/
abbrev bentE (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a]) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev dual w = S.input k) : Expr S [] (S.output k ++ w) :=
  Expr.comp (Bend.cupW dual cupL w) (Expr.tensor (Expr.couponCast k hw.symm rfl) (Expr.id w))

/-- **The labels of the bent coupon** with the list `g` at the coupon, the labels `ν` at the cups and the list `1` at
the identity, the composite and the tensor product carrying `g`. -/
abbrev bentLabels {G : Type} [One G] {readers : Fin n → ℕ} (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a])
    (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev dual w = S.input k)
    (ν : Labels G readers (Bend.cupW dual cupL w)) (g : G) : Labels G readers (bentE dual cupL k w hw) :=
  (g, ν, (g, couponCastLabel k hw.symm rfl g, (1 : G)))

/-- The nested cups of a word of natural cups are a tree of natural coupons. -/
theorem forcedBy_castExpr {good : Fin S.coupons → Prop} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (e : Expr S u v) : SymPlGH.Record.Direct.ForcedBy good (Bend.castExpr hu hv e) ↔
      SymPlGH.Record.Direct.ForcedBy good e := by
  subst hu hv
  rfl

/-- Untwisted expressions are invariant under casting. -/
theorem untwisted_castExpr {H : Type} [Group H] (σ : Fin n → H) {u v u' v' : List (Fin n)} (hu : u = u')
    (hv : v = v') (e : Expr S u v) : Expr.Untwisted σ (Bend.castExpr hu hv e) ↔ Expr.Untwisted σ e := by
  subst hu hv
  rfl

/-- **The nested cups of natural cups are a tree of natural coupons.** -/
theorem forcedBy_cupW {good : Fin S.coupons → Prop} (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a])
    (hcup : ∀ a, SymPlGH.Record.Direct.ForcedBy good (cupL a)) :
    ∀ w : List (Fin n), SymPlGH.Record.Direct.ForcedBy good (Bend.cupW dual cupL w)
  | [] => trivial
  | a :: w => by
      unfold Bend.cupW
      rw [forcedBy_castExpr]
      exact ⟨(forcedBy_castExpr _ _ _).mpr (forcedBy_cupW dual cupL hcup w), ⟨trivial, hcup a⟩, trivial⟩

/-- **The nested cups of untwisted cups are untwisted.** -/
theorem untwisted_cupW {H : Type} [Group H] (σ : Fin n → H) (dual : Fin n → Fin n)
    (cupL : ∀ a, Expr S [] [dual a, a]) (hcup : ∀ a, Expr.Untwisted σ (cupL a)) :
    ∀ w : List (Fin n), Expr.Untwisted σ (Bend.cupW dual cupL w)
  | [] => trivial
  | a :: w => by
      unfold Bend.cupW
      rw [untwisted_castExpr]
      exact ⟨(untwisted_castExpr _ _ _ _).mpr (untwisted_cupW σ dual cupL hcup w), ⟨trivial, hcup a⟩, trivial⟩

end Expr

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- A coupon read along an equality of its input word has the columns of the coupon. -/
theorem unitL_couponCast_mul_eq_zero_iff (ρ : H) (k : Fin S.coupons) {u : List (Fin n)} (hu : S.input k = u)
    (g : Expr.Labels R.Perms readers (Expr.couponCast k hu rfl)) (N : Matrix R.Reg R.Reg L.K) :
    T.unitL laws mat A readers hreaders ρ (Expr.couponCast k hu rfl) g *
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) = 0 ↔
      T.unitL laws mat A readers hreaders ρ (Expr.coupon k) (Expr.top (Expr.couponCast k hu rfl) g) *
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) = 0 := by
  subst hu
  exact Iff.rfl

/-- **A nonzero column at a whole block gives a nonzero column at its first matrix unit**: the value at the unit is
twisted by a stored list, which moves the column between the matrix units of the block. -/
theorem unitL_corner_ne_zero (hA : TwistLaws R A act) (M : MoritaLines R laws) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ e ℓ * (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) ≠ 0) :
    T.unitL laws mat A readers hreaders ρ e ℓ * (R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) ≠ 0 := by
  set X := T.unitL laws mat A readers hreaders ρ e ℓ with hXdef
  have htw := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ e ℓ
  rw [← hXdef] at htw
  rw [← R.leftMulR_eq laws]
  intro h00
  apply h
  have hsize := M.size_pos c
  have hk : ∀ a b : Matrix R.Reg R.Reg L.K, (a * b) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) =
      (a ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
        (b ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
    intro a b
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hjj : ∀ j : Fin (M.size c), X * (leftMulR (R.regAlgebra laws) (M.unit c j j) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) = 0 := by
    intro j
    have e1 : M.unit c j j = R.prod (R.prod (M.unit c j ⟨0, hsize⟩) (M.unit c ⟨0, hsize⟩ ⟨0, hsize⟩))
        (M.unit c ⟨0, hsize⟩ j) := by
      rw [M.unit_mul, dite_eq_left rfl, ite_eq_left rfl, M.unit_mul, dite_eq_left rfl, ite_eq_left rfl]
    rw [e1, R.leftMulR_prod laws, R.leftMulR_prod laws, hk, hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, htw,
      Matrix.mul_assoc _ X, h00, Matrix.mul_zero, Matrix.zero_mul]
  unfold MoritaLines.blockUnit
  rw [R.leftMulR_finsum laws, sum_kronecker', Matrix.mul_sum]
  exact Finset.sum_eq_zero fun j _ => hjj j

variable (dual : Fin n → Fin n) (cupL : ∀ a, Expr S [] [dual a, a])

/-- **A nonzero column of the bent coupon is a nonzero column of the coupon**: at every labelling of the bent coupon at
the right lift `ρ` and every matrix `N` of the reference, if the bent coupon times `N` on the reference is nonzero,
so is the coupon at the lift `leftLift w ρ`, at its label, times `N` on the reference of its input word. -/
theorem bentE_mul_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev dual w = S.input k) (ρ : H) (μ : Expr.Labels R.Perms readers (Expr.bentE dual cupL k w hw))
    (N : Matrix R.Reg R.Reg L.K)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.bentE dual cupL k w hw) μ *
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) ≠ 0) :
    T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) (Expr.coupon k)
        (Expr.top (Expr.couponCast k hw.symm rfl) μ.2.2.2.1) *
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) ≠ 0 := by
  obtain ⟨k₀, ν, ℓt⟩ := μ
  obtain ⟨k₁, gc, gid⟩ := ℓt
  rw [ne_eq, ← T.unitL_couponCast_mul_eq_zero_iff (leftLift T.σ w ρ) k hw.symm gc N]
  intro h0
  apply h
  rw [T.unitL_comp_ite hA ρ (Bend.cupW dual cupL w) (Expr.tensor (Expr.couponCast k hw.symm rfl) (Expr.id w)) k₀ ν
    (k₁, gc, gid)]
  split_ifs with hc
  swap
  · exact Matrix.zero_mul _
  rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW dual cupL hcupF w) (Expr.untwisted_cupW T.σ dual cupL hcupU w)
    ρ ν]
  split_ifs with hν
  swap
  · rw [Matrix.mul_zero, Matrix.zero_mul]
  rw [T.unitL_tensor_ite hA hT ρ (Expr.couponCast k hw.symm rfl) (Expr.id w) k₁ gc gid]
  split_ifs with hc'
  swap
  · rw [Matrix.zero_mul, Matrix.zero_mul]
  rw [tensorConjAt_eq_val]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ (Expr.id (S := S) w) gid) =
        if 1 = gid then 1 else 0 := T.unitL_id_ite hA ρ w gid
  have hPB : leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ) = leftLift T.σ (dualRev dual w ++ w) ρ :=
    (leftLift_append T.σ (dualRev dual w) w ρ).symm
  rw [hid, hPB]
  split_ifs with hg1
  swap
  · rw [tensorConjVal_zero_right]
    simp
  rw [tensorConjVal_one_right]
  set Xc := atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
    (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ w ρ)
      (Expr.couponCast k hw.symm rfl) gc) with hXc
  have h0' : Xc * (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w)) (WordIdx T.dim (dualRev dual w)) L.K)) = 0 :=
    h0
  -- move `N` across the cups
  have hcomm : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) *
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) =
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) *
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hN : (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) =
      (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w)
        (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w) L.K)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w)) := by
    ext ⟨r', o⟩ ⟨r, i⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, Matrix.one_apply, (appendEquiv T.dim (dualRev dual w) w).injective.eq_iff]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hN, Matrix.submatrix_mul_equiv, extend_mul_kron, h0',
    extend_zero]
  simp

/-- The column of `e_(c,0,0)` on the reference of a closed word is the left multiplication beside the identity. -/
theorem twColMat_eq_kron (M : MoritaLines R laws) (c : Fin M.blocks) :
    twColMat (T := T) M c = R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) ⊗ₖ
      (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K) := by
  ext ⟨r', ⟨⟩⟩ ⟨r, ⟨⟩⟩
  simp [twColMat, Matrix.kroneckerMap_apply]

/-- **The column of the bent coupon at a block of its reference** (Section 14): at every labelling, a nonzero
column of the bent coupon at the right lift `ρ` and a block `c` of its reference is a nonzero column of the coupon at
the lift `leftLift w ρ`, at its label, at the first matrix unit of `c`. -/
theorem twColumnNonzero_of_bentE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (M : MoritaLines R laws)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev dual w = S.input k) (ρ : H)
    (μ : Expr.Labels R.Perms readers (Expr.bentE dual cupL k w hw)) (c : Fin M.blocks)
    (h : T.unitL laws mat A readers hreaders ρ (Expr.bentE dual cupL k w hw) μ *
      (leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) ≠ 0) :
    twColumnNonzero R laws T mat A readers Θ M k (leftLift T.σ w ρ)
      (Expr.top (Expr.couponCast k hw.symm rfl) μ.2.2.2.1) c :=
  T.unitL_corner_ne_zero hA M (leftLift T.σ w ρ) (Expr.coupon k) _ c
    (T.bentE_mul_ne_zero dual cupL hA hT hcupF hcupU k w hw ρ μ _ h)

/-- **The value of the bent coupon at its bent labels**: the coupon at the lift `leftLift w ρ` beside the identity of
`w`, after the genuine cups. -/
theorem unitL_bentLabels (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (k : Fin S.coupons) (w : List (Fin n))
    (hw : dualRev dual w = S.input k) (ρ : H) (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w))
    (hν : Expr.IsOnes _ ν) (g : R.Perms) :
    T.unitL laws mat A readers hreaders ρ (Expr.bentE dual cupL k w hw) (Expr.bentLabels dual cupL k w hw ν g) =
      (Matrix.of fun (p : R.Reg × (WordIdx T.dim (S.output k) × WordIdx T.dim w))
          (q : R.Reg × (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w)) =>
          if p.2.2 = q.2.2 then
            T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) (Expr.couponCast k hw.symm rfl)
              (Expr.couponCastLabel k hw.symm rfl g) (p.1, p.2.1) (q.1, q.2.1) else 0).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (S.output k) w))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w)) *
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) := by
  have h1 : ∀ t : H, act t (1 : R.Perms) = 1 := fun t => RecordDatum.act_one_right laws hA t
  rw [T.unitL_comp_ite hA ρ (Bend.cupW dual cupL w) (Expr.tensor (Expr.couponCast k hw.symm rfl) (Expr.id w)) g ν
    (g, Expr.couponCastLabel k hw.symm rfl g, (1 : R.Perms))]
  rw [Expr.top_of_isOnes _ ν hν, h1, mul_one]
  simp only [Expr.top, ite_true]
  rw [T.unitL_natural hA hT _ (Expr.forcedBy_cupW dual cupL hcupF w) (Expr.untwisted_cupW T.σ dual cupL hcupU w)
    ρ ν, ite_eq_left hν]
  rw [T.unitL_tensor_ite hA hT ρ (Expr.couponCast k hw.symm rfl) (Expr.id w) g (Expr.couponCastLabel k hw.symm rfl g)
    (1 : R.Perms)]
  rw [Expr.top_couponCastLabel, show Expr.top (Expr.id (S := S) w) (readers := readers) (1 : R.Perms) = 1 from rfl,
    h1, mul_one, ite_eq_left rfl, tensorConjAt_eq_val]
  have hid : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
      (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ (Expr.id (S := S) w)
        (1 : R.Perms)) = 1 := by
    have h := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ w
      (1 : R.Perms)
    rw [ite_eq_left rfl] at h
    exact h
  have hPB : leftLift T.σ (dualRev dual w) (leftLift T.σ w ρ) = leftLift T.σ (dualRev dual w ++ w) ρ :=
    (leftLift_append T.σ (dualRev dual w) w ρ).symm
  rw [hid, hPB, tensorConjVal_one_right]

/-- **The column of the bent coupon at its bent labels** (Section 14: the result is positive exactly when this column is
nonzero, and the column is recovered by the snake): the column of the bent coupon at the first
matrix unit of a block of its
reference is nonzero exactly when that of the coupon is, at the lift `leftLift w ρ`. -/
theorem bentE_col_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (hdim : ∀ a, T.dim (dual a) = T.dim a)
    (hcupV : ∀ a (y₁ : Fin (T.dim (dual a))) (y₂ : Fin (T.dim a)),
      Expr.value T.dim mat (cupL a) (y₁, y₂, ()) () = if y₁ = Fin.cast (hdim a).symm y₂ then 1 else 0)
    (M : MoritaLines R laws)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (k : Fin S.coupons) (w : List (Fin n)) (hw : dualRev dual w = S.input k) (ρ : H)
    (ν : Expr.Labels R.Perms readers (Bend.cupW dual cupL w)) (hν : Expr.IsOnes _ ν) (g : R.Perms)
    (c : Fin M.blocks) :
    T.unitL laws mat A readers hreaders ρ (Expr.bentE dual cupL k w hw) (Expr.bentLabels dual cupL k w hw ν g) *
        twColMat (T := T) M c ≠ 0 ↔
      twColumnNonzero R laws T mat A readers Θ M k (leftLift T.σ w ρ) g c := by
  rw [T.twColMat_eq_kron M c]
  constructor
  · intro h
    have h1 := T.bentE_mul_ne_zero dual cupL hA hT hcupF hcupU k w hw ρ _ _ h
    rwa [Expr.bentLabels, Expr.top_couponCastLabel] at h1
  · intro h
    have h' : T.unitL laws mat A readers hreaders (leftLift T.σ w ρ) (Expr.couponCast k hw.symm rfl)
        (Expr.couponCastLabel k hw.symm rfl g) * (R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) ⊗ₖ
          (1 : Matrix (WordIdx T.dim (dualRev dual w)) (WordIdx T.dim (dualRev dual w)) L.K)) ≠ 0 := by
      rw [ne_eq, T.unitL_couponCast_mul_eq_zero_iff, Expr.top_couponCastLabel]
      exact h
    rw [T.unitL_bentLabels dual cupL hA hT hcupF hcupU k w hw ρ ν hν g]
    set N := R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩)
    have hcomm : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) *
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) =
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) *
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    have hN : (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w ++ w)) (WordIdx T.dim (dualRev dual w ++ w)) L.K)) =
        (N ⊗ₖ (1 : Matrix (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w)
          (WordIdx T.dim (dualRev dual w) × WordIdx T.dim w) L.K)).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w))
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim (dualRev dual w) w)) := by
      ext ⟨r', o⟩ ⟨r, i⟩
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
        Prod.map_apply, id_eq, Matrix.one_apply, (appendEquiv T.dim (dualRev dual w) w).injective.eq_iff]
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hN, Matrix.submatrix_mul_equiv, extend_mul_kron]
    exact extend_cup_ne_zero _ h' _ _ _ (dualRevIdx T.dim dual hdim w) (revIdx_bijective T.dim dual hdim w).2
      (fun d x => Bend.value_cupW dual hdim mat cupL hcupV w d x)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
