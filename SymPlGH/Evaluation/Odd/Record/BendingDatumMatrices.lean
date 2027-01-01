module

public import SymPlGH.Evaluation.Odd.Record.BendingDatum
public import SymPlGH.Evaluation.Odd.Record.Snake

/-!
# The matrices of the datum with the rotations

Theorem 15.20 (the rotation of a coupon of the tree), Section 15 (the cups and caps of the letters
and their snake identities).

`bendMatrices`: the snake identities of the datum give `BendMatrices` for `bendDatum R hdual`:
the embedded coupons keep their matrices, a rotation is the cup followed by its coupon, and the
cup `[] → [a^v, a]` and cap `[a, a^v] → []` of the signature, the cup and cap of the letter `a^v`,
satisfy the snake identity in coordinates (`RecordDatum.Snake.snake_right` at `a^v`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend

/-- A cast along an equality of types is heterogeneously equal to the original. -/
theorem heq_mpr {α β : Sort _} (h : α = β) (b : β) : HEq (Eq.mpr h b) b := by
  subst h; rfl

/-- The value of an expression is invariant under casting it along equalities of words. -/
theorem castExpr_value_eq {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜]
    {dim : Fin n → ℕ} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (E : Expr S u v)
    (M : Matrix (WordIdx dim v') (WordIdx dim u') 𝕜) (h : HEq (Expr.value dim mat E) M) :
    Expr.value dim mat (castExpr hu hv E) = M := by
  subst hu hv; exact eq_of_heq h

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hdual : ∀ a, R.dual (R.dual a) = a)

/-- A cup matrix is heterogeneously equal to its reading along an equality of letters. -/
theorem heq_cup_cast {b a' a : Fin R.letters} (h : a' = a)
    (N : Matrix (WordIdx R.letterDim [b, a']) (WordIdx R.letterDim []) L.K) :
    HEq N (Matrix.of fun (dx : WordIdx R.letterDim [b, a]) (_ : WordIdx R.letterDim []) =>
      N (dx.1, (Fin.cast (congrArg R.letterDim h).symm dx.2.1, ())) ()) := by
  subst h
  apply heq_of_eq
  ext ⟨d, x, ⟨⟩⟩ ⟨⟩
  rfl

/-- A cap matrix is heterogeneously equal to its reading along an equality of letters. -/
theorem heq_cap_cast {b a' a : Fin R.letters} (h : a' = a)
    (N : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [a', b]) L.K) :
    HEq N (Matrix.of fun (_ : WordIdx R.letterDim []) (xd : WordIdx R.letterDim [a, b]) =>
      N () (Fin.cast (congrArg R.letterDim h).symm xd.1, (xd.2.1, ()))) := by
  subst h
  apply heq_of_eq
  ext ⟨⟩ ⟨x, d, ⟨⟩⟩
  rfl

/-- The cup `[] → [a^v, a]` of the signature with the rotations. -/
theorem value_cupE (a : Fin R.letters) :
    Expr.value R.letterDim (R.bendDatum hdual).signatureMat (cupE (R.bendSignature hdual) a) =
      Matrix.of fun (dx : WordIdx R.letterDim [R.dual a, a]) (_ : WordIdx R.letterDim []) =>
        R.cup (R.dual a) (dx.1, (Fin.cast (congrArg R.letterDim (hdual a)).symm dx.2.1, ())) () := by
  apply castExpr_value_eq
  have h1 : ¬ ((R.bendSignature hdual).cupOf a).val < (R.bendDatum hdual).coupons := by
    simp only [bendSignature, bendCup, bendDatum]; omega
  have h2 : ((R.bendSignature hdual).cupOf a).val <
      (R.bendDatum hdual).coupons + (R.bendDatum hdual).letters := by
    simp only [bendSignature, bendCup, bendDatum]; omega
  have e : ∀ p, (⟨((R.bendSignature hdual).cupOf a).val - (R.bendDatum hdual).coupons, p⟩ :
      Fin (R.bendDatum hdual).letters) = R.dual a := fun _ => Fin.ext (by
    simp only [bendSignature, bendCup, bendDatum]; omega)
  simp only [Expr.value, signatureMat, h1, h2, dite_false, dite_true]
  refine (heq_mpr _ _).trans ((heq_mpr _ _).trans ?_)
  rw [e]
  exact heq_cup_cast R (hdual a) _

/-- The cap `[a, a^v] → []` of the signature with the rotations. -/
theorem value_capE (a : Fin R.letters) :
    Expr.value R.letterDim (R.bendDatum hdual).signatureMat (capE (R.bendSignature hdual) a) =
      Matrix.of fun (_ : WordIdx R.letterDim []) (xd : WordIdx R.letterDim [a, R.dual a]) =>
        R.cap (R.dual a) () (Fin.cast (congrArg R.letterDim (hdual a)).symm xd.1, (xd.2.1, ())) := by
  apply castExpr_value_eq
  have h1 : ¬ ((R.bendSignature hdual).capOf a).val < (R.bendDatum hdual).coupons := by
    simp only [bendSignature, bendCap, bendDatum]; omega
  have h2 : ¬ ((R.bendSignature hdual).capOf a).val <
      (R.bendDatum hdual).coupons + (R.bendDatum hdual).letters := by
    simp only [bendSignature, bendCap, bendDatum]; omega
  have e : ∀ p, (⟨((R.bendSignature hdual).capOf a).val - (R.bendDatum hdual).coupons -
      (R.bendDatum hdual).letters, p⟩ : Fin (R.bendDatum hdual).letters) = R.dual a := fun _ =>
    Fin.ext (by simp only [bendSignature, bendCap, bendDatum]; omega)
  simp only [Expr.value, signatureMat, h1, h2, dite_false]
  refine (heq_mpr _ _).trans ((heq_mpr _ _).trans ?_)
  rw [e]
  exact heq_cap_cast R (hdual a) _

/-- The matrix of a datum coupon in the signature. -/
theorem signatureMat_heq_coupon (j : Fin R.signature.coupons) (hj : j.val < R.coupons) :
    HEq (R.signatureMat j) (R.coupon ⟨j.val, hj⟩) := by
  simp only [signatureMat, hj, dite_true]
  exact (heq_mpr _ _).trans (heq_mpr _ _)

/-- A signature matrix with number in the cup range is a cup. -/
theorem signatureMat_heq_cup (j : Fin R.signature.coupons) (h1 : ¬ j.val < R.coupons)
    (h2 : j.val < R.coupons + R.letters) :
    HEq (R.signatureMat j) (R.cup ⟨j.val - R.coupons, by omega⟩) := by
  simp only [signatureMat, h1, h2, dite_false, dite_true]
  exact (heq_mpr _ _).trans (heq_mpr _ _)

/-- A signature matrix with number in the cap range is a cap. -/
theorem signatureMat_heq_cap (j : Fin R.signature.coupons) (h1 : ¬ j.val < R.coupons)
    (h2 : ¬ j.val < R.coupons + R.letters) :
    HEq (R.signatureMat j) (R.cap ⟨j.val - R.coupons - R.letters, by
      have := j.2; simp only [signature] at this; omega⟩) := by
  simp only [signatureMat, h1, h2, dite_false]
  exact (heq_mpr _ _).trans (heq_mpr _ _)

/-- A coupon of the bent datum with number below the coupon count is the original coupon. -/
theorem bendDatum_coupon_heq_lt (j : Fin (R.bendDatum hdual).coupons) (hj : j.val < R.coupons) :
    HEq ((R.bendDatum hdual).coupon j) (R.coupon ⟨j.val, hj⟩) := by
  obtain ⟨jv, hjv⟩ := j
  dsimp only [bendDatum]
  simp only at hj
  simp only [hj, dite_true]
  exact heq_mpr _ _

/-- A coupon of the bent datum with number at least the coupon count is a bent matrix. -/
theorem bendDatum_coupon_heq_ge (j : Fin (R.bendDatum hdual).coupons) (hj : ¬ j.val < R.coupons) :
    HEq ((R.bendDatum hdual).coupon j) (R.bentMatrix hdual ⟨j.val - R.coupons, by
      have := j.2; simp only [bendDatum] at this; omega⟩) := by
  obtain ⟨jv, hjv⟩ := j
  dsimp only [bendDatum]
  simp only at hj
  simp only [hj, dite_false]
  exact heq_mpr _ _

/-- The matrix of a coupon read on given input and output words. -/
def couponCast (k : Fin R.coupons) {u v : List (Fin R.letters)} (hin : R.couponIn k = u)
    (hout : R.couponOut k = v) : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K :=
  hin ▸ hout ▸ R.coupon k

/-- A coupon cast along equalities of its words is the coupon. -/
theorem heq_couponCast (k : Fin R.coupons) {u v : List (Fin R.letters)} (hin : R.couponIn k = u)
    (hout : R.couponOut k = v) : HEq (R.couponCast k hin hout) (R.coupon k) := by
  subst hin hout; rfl

/-- The auxiliary bent matrix at cast words is the auxiliary bent matrix of the coupon. -/
theorem heq_bentMatrixAux (k : Fin R.coupons) {u v : List (Fin R.letters)} (hin : R.couponIn k = u)
    (hout : R.couponOut k = v) :
    HEq (R.bentMatrixAux hdual (R.couponIn k) (R.coupon k))
      (R.bentMatrixAux hdual u (R.couponCast k hin hout)) := by
  subst hin hout; rfl

/-- The number of the embedded coupon: unchanged for original coupons, shifted by the coupon count otherwise. -/
theorem emb_val (k : Fin R.signature.coupons) :
    ((R.bendSignature hdual).emb k).val = if k.val < R.coupons then k.val else k.val + R.coupons := by
  simp only [bendSignature, bendEmb]
  split_ifs <;> rfl

/-- **The embedded coupons keep their matrices.** -/
theorem bendMatrices_emb (k : Fin R.signature.coupons) :
    Expr.value R.letterDim (R.bendDatum hdual).signatureMat
        (embedExpr (R.bendSignature hdual) (Expr.coupon k)) =
      Expr.value R.letterDim R.signatureMat (Expr.coupon k) := by
  apply castExpr_value_eq
  have hv := R.emb_val hdual k
  have hk2 := k.2
  simp only [signature] at hk2
  change HEq ((R.bendDatum hdual).signatureMat ((R.bendSignature hdual).emb k)) (R.signatureMat k)
  by_cases hk : k.val < R.coupons
  · simp only [hk, ite_true] at hv
    have h1 : ((R.bendSignature hdual).emb k).val < (R.bendDatum hdual).coupons := by
      rw [hv]; simp only [bendDatum]; omega
    refine ((R.bendDatum hdual).signatureMat_heq_coupon _ h1).trans
      ((R.bendDatum_coupon_heq_lt hdual _ (by simp only [hv]; exact hk)).trans ?_)
    refine HEq.trans ?_ (R.signatureMat_heq_coupon k hk).symm
    exact congr_arg_heq R.coupon (Fin.ext hv)
  · simp only [hk, ite_false] at hv
    have h1 : ¬ ((R.bendSignature hdual).emb k).val < (R.bendDatum hdual).coupons := by
      rw [hv]; simp only [bendDatum]; omega
    by_cases hc : k.val < R.coupons + R.letters
    · have h2 : ((R.bendSignature hdual).emb k).val <
          (R.bendDatum hdual).coupons + (R.bendDatum hdual).letters := by
        rw [hv]; simp only [bendDatum]; omega
      refine ((R.bendDatum hdual).signatureMat_heq_cup _ h1 h2).trans ?_
      refine HEq.trans ?_ (R.signatureMat_heq_cup k hk hc).symm
      exact congr_arg_heq R.cup (Fin.ext (by simp only [hv, bendDatum]; omega))
    · have h2 : ¬ ((R.bendSignature hdual).emb k).val <
          (R.bendDatum hdual).coupons + (R.bendDatum hdual).letters := by
        rw [hv]; simp only [bendDatum]; omega
      refine ((R.bendDatum hdual).signatureMat_heq_cap _ h1 h2).trans ?_
      refine HEq.trans ?_ (R.signatureMat_heq_cap k hk hc).symm
      exact congr_arg_heq R.cap (Fin.ext (by simp only [hv, bendDatum]; omega))

/-- **The rotations are the cups followed by their coupons.** -/
theorem bendMatrices_bent (k : Fin R.signature.coupons) (a : Fin R.letters)
    (h : R.signature.input k = [a]) (d : Fin (R.letterDim (R.dual a)))
    (v : WordIdx R.letterDim (R.signature.output k)) :
    Expr.value R.letterDim (R.bendDatum hdual).signatureMat
        (castExpr ((R.bendSignature hdual).bent_input k a h) ((R.bendSignature hdual).bent_output k a h)
          (Expr.coupon ((R.bendSignature hdual).bent k a h)) :
            Expr (R.bendDatum hdual).signature [] ([R.dual a] ++ R.signature.output k)) (d, v) () =
      ∑ x : Fin (R.letterDim a),
        Expr.value R.letterDim (R.bendDatum hdual).signatureMat (cupE (R.bendSignature hdual) a)
            (d, x, ()) () *
          Expr.value R.letterDim (R.bendDatum hdual).signatureMat
            (embedExpr (R.bendSignature hdual)
              (h ▸ Expr.coupon k : Expr R.signature [a] (R.signature.output k))) v (x, ()) := by
  have hk := R.bendRot_lt h
  have hin : R.couponIn ⟨k.val, hk⟩ = [a] := by simpa [signature, hk] using h
  have hout : R.couponOut ⟨k.val, hk⟩ = R.signature.output k := by simp [signature, hk]
  have hval : ((R.bendSignature hdual).bent k a h).val = k.val + R.coupons := rfl
  have e1 : Expr.value R.letterDim (R.bendDatum hdual).signatureMat
      (castExpr ((R.bendSignature hdual).bent_input k a h) ((R.bendSignature hdual).bent_output k a h)
        (Expr.coupon ((R.bendSignature hdual).bent k a h)) :
          Expr (R.bendDatum hdual).signature [] ([R.dual a] ++ R.signature.output k)) =
      R.bentMatrixAux hdual [a] (R.couponCast ⟨k.val, hk⟩ hin hout) := by
    apply castExpr_value_eq
    have h1 : ((R.bendSignature hdual).bent k a h).val < (R.bendDatum hdual).coupons := by
      rw [hval]; simp only [bendDatum]; omega
    refine ((R.bendDatum hdual).signatureMat_heq_coupon _ h1).trans
      ((R.bendDatum_coupon_heq_ge hdual _ (by simp only [hval]; omega)).trans ?_)
    refine HEq.trans ?_ (R.heq_bentMatrixAux hdual ⟨k.val, hk⟩ hin hout)
    exact congr_arg_heq (R.bentMatrix hdual) (Fin.ext (by simp only [hval]; omega))
  have e2 : Expr.value R.letterDim (R.bendDatum hdual).signatureMat
      (embedExpr (R.bendSignature hdual)
        (h ▸ Expr.coupon k : Expr R.signature [a] (R.signature.output k))) =
      R.couponCast ⟨k.val, hk⟩ hin hout := by
    have key : ∀ (u : List (Fin R.letters)) (hu : R.signature.input k = u)
        (M : Matrix (WordIdx R.letterDim (R.signature.output k)) (WordIdx R.letterDim u) L.K),
        HEq (R.signatureMat k) M →
        Expr.value R.letterDim (R.bendDatum hdual).signatureMat
          (embedExpr (R.bendSignature hdual)
            (hu ▸ Expr.coupon k : Expr R.signature u (R.signature.output k))) = M := by
      intro u hu
      subst hu
      intro M hM
      exact (R.bendMatrices_emb hdual k).trans (eq_of_heq hM)
    exact key [a] h _ ((R.signatureMat_heq_coupon k hk).trans (R.heq_couponCast _ hin hout).symm)
  rw [e1, e2, value_cupE]
  rfl

/-- **The snake identity of the cup and cap of the signature with the rotations**, from the snake
identity of the cup and cap of the letter `a^v` (`RecordDatum.Snake.snake_right`). -/
theorem bendMatrices_snake (hS : R.Snake) (a : Fin R.letters) (α x : Fin (R.letterDim a)) :
    ∑ d : Fin (R.letterDim (R.dual a)),
        Expr.value R.letterDim (R.bendDatum hdual).signatureMat (capE (R.bendSignature hdual) a) ()
            (α, d, ()) *
          Expr.value R.letterDim (R.bendDatum hdual).signatureMat (cupE (R.bendSignature hdual) a)
            (d, x, ()) () =
      if x = α then 1 else 0 := by
  rw [value_capE, value_cupE]
  simp only [Matrix.of_apply]
  rw [hS.snake_right (R.dual a)]
  by_cases hx : x = α
  · subst hx; simp
  · have : ¬ Fin.cast (congrArg R.letterDim (hdual a)).symm α =
        Fin.cast (congrArg R.letterDim (hdual a)).symm x := fun e => hx (Fin.cast_injective _ e).symm
    simp [hx, this]

/-- **The matrices of the bending for the record datum** (Section 15): the snake identities of
the datum give `BendMatrices` for the datum with the rotations. -/
theorem bendMatricesStatement : R.BendMatricesStatement hdual := fun hS =>
  { emb := R.bendMatrices_emb hdual
    bent := R.bendMatrices_bent hdual
    snake := R.bendMatrices_snake hdual hS }

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
