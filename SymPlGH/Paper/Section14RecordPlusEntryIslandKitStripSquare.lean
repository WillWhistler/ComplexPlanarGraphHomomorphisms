module

public import SymPlGH.Paper.Section14RecordPlusEntryPlainMaps
public import SymPlGH.Paper.Section14RecordPlusEntryUnitCalculus

/-!
# The squares of a plain crossing (Lemma 14.37, Section 14.10)

A map between two concatenated words that is plain between the passages of its words at one lift carries the inverse
passage of its output, read letter block by letter block, to the inverse passage of its input
(`plain_square`). For a crossing of a letter of permutation one with a word, from either side, this is the square of
the strip step (`plainAt_squareL`, `plainAt_squareR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

variable {n : ℕ} {dim : Fin n → ℕ} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {σ : Fin n → H} {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}

/-- **The square of a plain map between concatenated words**, block by block. -/
theorem plain_square {u₁ u₂ v₁ v₂ : List (Fin n)} (L : H)
    (d : Matrix (WordIdx dim (v₁ ++ v₂)) (WordIdx dim (u₁ ++ u₂)) 𝕜)
    (h : Plain (wordPassageAt σ P (u₁ ++ u₂) L) (wordPassageAt σ P (v₁ ++ v₂) L) d)
    (i : Λ) (o₁ : WordIdx dim v₁) (o₂ : WordIdx dim v₂) (q₁ : WordIdx dim u₁) (q₂ : WordIdx dim u₂) (s' : Λ) :
    ∑ m₁, ∑ m₂, (∑ s, (wordPassageAt σ P v₁ L).cinv (i, o₁) (m₁, s) *
        (wordPassageAt σ P v₂ (wordPerm σ v₁ * L)).cinv (s, o₂) (m₂, s')) *
        d ((appendEquiv dim v₁ v₂).symm (m₁, m₂)) ((appendEquiv dim u₁ u₂).symm (q₁, q₂)) =
      ∑ a', ∑ b', d ((appendEquiv dim v₁ v₂).symm (o₁, o₂)) ((appendEquiv dim u₁ u₂).symm (a', b')) *
        ∑ s, (wordPassageAt σ P u₁ L).cinv (i, a') (q₁, s) *
          (wordPassageAt σ P u₂ (wordPerm σ u₁ * L)).cinv (s, b') (q₂, s') := by
  have hP := congrFun (congrFun h.cinv (i, (appendEquiv dim v₁ v₂).symm (o₁, o₂)))
    ((appendEquiv dim u₁ u₂).symm (q₁, q₂), s')
  rw [wordPassageAt_append_cinv σ P v₁ v₂ L _ rfl, wordPassageAt_append_cinv σ P u₁ u₂ L _ rfl] at hP
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, Equiv.apply_symm_apply,
    RefPassage.cable_cinv_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hP
  rw [← Fintype.sum_equiv (appendEquiv dim v₁ v₂).symm _ _ (fun _ => rfl)] at hP
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hP
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.apply_symm_apply,
    RefPassage.cable_cinv_apply, Fintype.sum_prod_type] at hP
  rw [← Fintype.sum_equiv (appendEquiv dim u₁ u₂).symm _ _ (fun _ => rfl)] at hP
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply, RefPassage.cable_cinv_apply] at hP
  refine hP.trans ?_
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

variable {aV : Fin n}

/-- **The square of a crossing from the left by a letter of permutation one** (the square `hDl` of the strip step). -/
theorem plainAt_squareL {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} (hσv : σ aV = 1) {Y : List (Fin n)}
    (E : Expr S ([aV] ++ Y) (Y ++ [aV])) (hE : PlainAt dim σ P mat E)
    (D : WordIdx dim Y → WordIdx dim [aV] → WordIdx dim [aV] → WordIdx dim Y → 𝕜)
    (hD : ∀ m₁ m₂ q₁ q₂, Expr.value dim mat E ((appendEquiv dim Y [aV]).symm (m₁, m₂))
      ((appendEquiv dim [aV] Y).symm (q₁, q₂)) = D m₁ m₂ q₁ q₂) :
    ∀ (l : H) (i : Λ) o₁ o₂ q₁ q₂ (s' : Λ), ∑ m₁, ∑ m₂,
      (∑ s, (wordPassageAt σ P Y (leftLift σ Y l)).cinv (i, o₁) (m₁, s) * (wordPassageAt σ P [aV] l).cinv (s, o₂) (m₂, s')) *
        D m₁ m₂ q₁ q₂ =
      ∑ a', ∑ b', D o₁ o₂ a' b' * ∑ s, (wordPassageAt σ P [aV] (leftLift σ Y l)).cinv (i, a') (q₁, s) *
        (wordPassageAt σ P Y (leftLift σ Y l)).cinv (s, b') (q₂, s') := by
  intro l i o₁ o₂ q₁ q₂ s'
  have h1 : leftLift σ ([aV] ++ Y) l = leftLift σ Y l := by
    rw [leftLift_append]; simp [leftLift, hσv]
  have h2 : leftLift σ (Y ++ [aV]) l = leftLift σ Y l := by
    rw [leftLift_append]; simp [leftLift, hσv]
  have hp := hE l
  rw [h1, h2] at hp
  have key := plain_square (σ := σ) (P := P) (leftLift σ Y l) _ hp i o₁ o₂ q₁ q₂ s'
  have e1 : wordPerm σ Y * leftLift σ Y l = l := wordPerm_mul_leftLift σ Y l
  have e2 : wordPerm σ [aV] * leftLift σ Y l = leftLift σ Y l := by simp [hσv]
  rw [e1, e2] at key
  simp only [hD] at key
  exact key

/-- **The square of a crossing from the right by a letter of permutation one** (the square `hDr` of the strip
step). -/
theorem plainAt_squareR {S : CouponSignature n}
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜} {a : Fin n} (hσa : σ a = 1)
    {Yv : List (Fin n)} (E : Expr S (Yv ++ [a]) ([a] ++ Yv)) (hE : PlainAt dim σ P mat E)
    (D' : WordIdx dim [a] → WordIdx dim Yv → WordIdx dim Yv → WordIdx dim [a] → 𝕜)
    (hD : ∀ m₁ m₂ q₁ q₂, Expr.value dim mat E ((appendEquiv dim [a] Yv).symm (m₁, m₂))
      ((appendEquiv dim Yv [a]).symm (q₁, q₂)) = D' m₁ m₂ q₁ q₂) :
    ∀ (l : H) (t' : Λ) o₁ o₂ q₁ q₂ (j : Λ), ∑ m₁, ∑ m₂,
      (∑ t, (wordPassageAt σ P [a] (leftLift σ Yv l)).cinv (t', o₁) (m₁, t) *
        (wordPassageAt σ P Yv (leftLift σ Yv l)).cinv (t, o₂) (m₂, j)) * D' m₁ m₂ q₁ q₂ =
      ∑ a', ∑ b', D' o₁ o₂ a' b' * ∑ t, (wordPassageAt σ P Yv (leftLift σ Yv l)).cinv (t', a') (q₁, t) *
        (wordPassageAt σ P [a] l).cinv (t, b') (q₂, j) := by
  intro l t' o₁ o₂ q₁ q₂ j
  have h1 : leftLift σ (Yv ++ [a]) l = leftLift σ Yv l := by
    rw [leftLift_append]; simp [leftLift, hσa]
  have h2 : leftLift σ ([a] ++ Yv) l = leftLift σ Yv l := by
    rw [leftLift_append]; simp [leftLift, hσa]
  have hp := hE l
  rw [h1, h2] at hp
  have key := plain_square (σ := σ) (P := P) (leftLift σ Yv l) _ hp t' o₁ o₂ q₁ q₂ j
  have e1 : wordPerm σ Yv * leftLift σ Yv l = l := wordPerm_mul_leftLift σ Yv l
  have e2 : wordPerm σ [a] * leftLift σ Yv l = leftLift σ Yv l := by simp [hσa]
  rw [e1, e2] at key
  simp only [hD] at key
  exact key

end SymPlGH.Paper.Section14Record
