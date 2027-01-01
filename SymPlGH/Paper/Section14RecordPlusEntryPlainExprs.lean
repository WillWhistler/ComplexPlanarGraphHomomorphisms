module

public import SymPlGH.Paper.Section14RecordPlusEntryUnitCalculus

/-!
# Plain expressions (Lemma 14.37, Section 14.10)

Plain maps tensor along cabled passages (`Plain.cable`). An expression all of whose coupons are plain at every right
lift, with input and output words of the same permutation, is plain at every right lift and keeps the permutation of
its words (`plainAt_of_coupons`): an identity and a reader are plain, a composite of plain maps is plain, and so is a
tensor product of plain maps whose words keep their permutations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

section Cable

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

theorem Plain.apply {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜} {d : Matrix V Y 𝕜} (h : Plain PY PV d)
    (v : V) (t u : Λ) (y : Y) :
    ∑ a, d v a * PY.c (a, t) (u, y) = ∑ b, PV.c (v, t) (u, b) * d b y := by
  have e := congrFun (congrFun h (v, t)) (u, y)
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  rw [Finset.sum_comm] at e
  simpa only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true] using e

/-- **Plain maps tensor along cabled passages.** -/
theorem Plain.cable {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜} {PY' : RefPassage Λ Y' 𝕜}
    {PV' : RefPassage Λ V' 𝕜} {d : Matrix V Y 𝕜} {d' : Matrix V' Y' 𝕜} (h : Plain PY PV d) (h' : Plain PY' PV' d') :
    Plain (PY.cable PY') (PV.cable PV') (d ⊗ₖ d') := by
  unfold Plain
  ext ⟨⟨v, v'⟩, s⟩ ⟨u, ⟨y, y'⟩⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, RefPassage.cable_c_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have lhs : ∀ (a : Y) (a' : Y'), d v a * d' v' a' * ∑ t, PY.c (a, t) (u, y) * PY'.c (a', s) (t, y') =
      ∑ t, (d v a * PY.c (a, t) (u, y)) * (d' v' a' * PY'.c (a', s) (t, y')) := by
    intro a a'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [lhs]
  have L1 : ∑ a', ∑ a, ∑ t, d v a * PY.c (a, t) (u, y) * (d' v' a' * PY'.c (a', s) (t, y')) =
      ∑ t, (∑ b, PV.c (v, t) (u, b) * d b y) * (∑ b', PV'.c (v', s) (t, b') * d' b' y') := by
    simp only [← h.apply, ← h'.apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, a']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, L1]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, b']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {Y₀ V₀ : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype V₀] [DecidableEq V₀]

/-- **Plain maps reindex** along passages read on equivalent coordinates. -/
theorem Plain.reindex {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜} {d : Matrix V Y 𝕜} (h : Plain PY PV d)
    (e : Y₀ ≃ Y) (e' : V₀ ≃ V) {PY₀ : RefPassage Λ Y₀ 𝕜} {PV₀ : RefPassage Λ V₀ 𝕜}
    (hY : PY₀.c = PY.c.submatrix (Equiv.prodCongr e (Equiv.refl Λ)) (Equiv.prodCongr (Equiv.refl Λ) e))
    (hV : PV₀.c = PV.c.submatrix (Equiv.prodCongr e' (Equiv.refl Λ)) (Equiv.prodCongr (Equiv.refl Λ) e')) :
    Plain PY₀ PV₀ (d.submatrix e' e) := by
  unfold Plain at *
  have k1 : (d.submatrix e' e ⊗ₖ (1 : Matrix Λ Λ 𝕜)) =
      (d ⊗ₖ (1 : Matrix Λ Λ 𝕜)).submatrix (Equiv.prodCongr e' (Equiv.refl Λ)) (Equiv.prodCongr e (Equiv.refl Λ)) := by
    ext ⟨a, b⟩ ⟨c, f⟩
    simp [kroneckerMap_apply]
  have k2 : ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d.submatrix e' e) =
      ((1 : Matrix Λ Λ 𝕜) ⊗ₖ d).submatrix (Equiv.prodCongr (Equiv.refl Λ) e') (Equiv.prodCongr (Equiv.refl Λ) e) := by
    ext ⟨a, b⟩ ⟨c, f⟩
    simp [kroneckerMap_apply]
  rw [k1, k2, hY, hV, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end Cable

section Exprs

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H]
variable (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- **Every coupon of an expression has a property.** -/
def Expr.AllCoupons (p : Fin S.coupons → Prop) : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => p k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => Expr.AllCoupons p f ∧ Expr.AllCoupons p g
  | _, _, .tensor f g => Expr.AllCoupons p f ∧ Expr.AllCoupons p g

/-- A coupon is **plain with its permutation**: its two words have the same permutation and it is plain at every right
lift. -/
def PlainCoupon (k : Fin S.coupons) : Prop :=
  wordPerm σ (S.input k) = wordPerm σ (S.output k) ∧ PlainAt dim σ P mat (Expr.coupon (S := S) k)

/-- **An expression of plain coupons is plain** and keeps the permutation of its words. -/
theorem plainAt_of_coupons : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Expr.AllCoupons (PlainCoupon dim σ P mat) e → wordPerm σ u = wordPerm σ v ∧ PlainAt dim σ P mat e
  | _, _, .coupon _, h => h
  | _, _, .id w, _ => ⟨rfl, fun ρ => by simpa [Expr.value] using plain_one (wordPassageAt σ P w (leftLift σ w ρ))⟩
  | _, _, .read a, _ => ⟨rfl, fun ρ => by simpa [Expr.value] using plain_one (wordPassageAt σ P [a] (leftLift σ [a] ρ))⟩
  | _, _, .comp f g, h => by
      obtain ⟨pf, hf⟩ := plainAt_of_coupons f h.1
      obtain ⟨pg, hg⟩ := plainAt_of_coupons g h.2
      exact ⟨pf.trans pg, fun ρ => (hg ρ).mul (hf ρ)⟩
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h => by
      obtain ⟨pf, hf⟩ := plainAt_of_coupons f h.1
      obtain ⟨pg, hg⟩ := plainAt_of_coupons g h.2
      refine ⟨by rw [wordPerm_append, wordPerm_append, pf, pg], fun ρ => ?_⟩
      have hl : leftLift σ u' ρ = leftLift σ v' ρ := by simp [leftLift, pg]
      have hc := Plain.cable (hf (leftLift σ u' ρ)) (hg ρ)
      rw [← leftLift_append, hl, ← leftLift_append] at hc
      refine hc.reindex (appendEquiv dim u u') (appendEquiv dim v v') ?_ ?_
      · rw [wordPassageAt_append_c σ P u u' (leftLift σ (u ++ u') ρ) (leftLift σ u' ρ)
          (wordPerm_mul_leftLift_append σ u u' ρ).symm]
        rw [hl]
      · rw [wordPassageAt_append_c σ P v v' (leftLift σ (v ++ v') ρ) (leftLift σ v' ρ)
          (wordPerm_mul_leftLift_append σ v v' ρ).symm]

end Exprs

end SymPlGH.Paper.Section14Record
