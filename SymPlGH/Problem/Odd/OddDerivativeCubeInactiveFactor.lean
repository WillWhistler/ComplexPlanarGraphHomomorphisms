module

public import SymPlGH.Problem.Odd.OddDerivativeCubeRead
public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedFactor

/-!
# Inactive colours in the powered derivative cube

The complementary-power bundle imposes face equations only on the
selected character coordinate. The two inactive terminal colours
are pinned and the six private ones sum independently.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Corner evenCorner)
open scoped Classical BigOperators ComplexConjugate

/-- The six free inactive colours contribute three copies of the
sum of the datum and three copies of its conjugate. -/
theorem sum_pinned_inactive_corners {B : Type*} [Fintype B] [DecidableEq B]
    (h : B → ℂ) (x y : B) :
    (∑ v : Corner → B, if v 0 = x ∧ v 4 = y then signedCornerField h v else 0) =
      (∑ z, h z) ^ 3 * conj (∑ z, h z) ^ 3 := by
  let weight (i : Corner) (z : B) : ℂ :=
    if i = 0 then (if z = x then 1 else 0)
    else if i = 4 then (if z = y then 1 else 0)
    else if evenCorner i then h z else conj (h z)
  have odd1 : evenCorner 1 = false := by decide
  have odd2 : evenCorner 2 = false := by decide
  have odd7 : evenCorner 7 = false := by decide
  have even3 : evenCorner 3 = true := by decide
  have even5 : evenCorner 5 = true := by decide
  have even6 : evenCorner 6 = true := by decide
  have term (v : Corner → B) :
      (if v 0 = x ∧ v 4 = y then signedCornerField h v else 0) = ∏ i, weight i (v i) := by
    rw [prod_corner_terms]
    by_cases hx : v 0 = x <;> by_cases hy : v 4 = y <;>
      simp [weight, odd1, odd2, odd7, even3, even5, even6, signedCornerField, hx, hy, mul_assoc]
  simp only [term]
  rw [← Fintype.prod_sum weight, prod_corner_terms]
  simp [weight, odd1, odd2, odd7, even3, even5, even6, map_sum]
  ring

/-- The inactive coefficient has an exact sixth-power modulus. -/
theorem inactive_factor_eq_norm_pow {B : Type*} [Fintype B] (h : B → ℂ) :
    (∑ z, h z) ^ 3 * conj (∑ z, h z) ^ 3 = (‖∑ z, h z‖ : ℂ) ^ 6 := by
  rw [← mul_pow, Complex.mul_conj']
  ring

/-- Exact product separation when only the selected coordinate
participates in the face equations. The inactive pins may differ. -/
theorem sum_split_inactive_corners {A B : Type*} [AddCommGroup A] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (f : A → ℂ) (h : B → ℂ) (x y : A × B) :
    (∑ v : Corner → A × B, if v 0 = x ∧ v 4 = y ∧ FaceLaw (Prod.fst ∘ v) then
      signedCornerField (fun z => f z.1 * h z.2) v else 0) =
      ((∑ z, h z) ^ 3 * conj (∑ z, h z) ^ 3) *
        ∑ a : Corner → A, if a 0 = x.1 ∧ a 4 = y.1 ∧ FaceLaw a then signedCornerField f a else 0 := by
  let aTerm (a : Corner → A) :=
    if a 0 = x.1 ∧ a 4 = y.1 ∧ FaceLaw a then signedCornerField f a else 0
  let bTerm (b : Corner → B) := if b 0 = x.2 ∧ b 4 = y.2 then signedCornerField h b else 0
  let e := Equiv.arrowProdEquivProdArrow Corner (fun _ => A) (fun _ => B)
  have term (v : Corner → A × B) :
      (if v 0 = x ∧ v 4 = y ∧ FaceLaw (Prod.fst ∘ v) then
        signedCornerField (fun z => f z.1 * h z.2) v else 0) = aTerm (e v).1 * bTerm (e v).2 := by
    rw [Tied.signedCornerField_prod]
    change _ = aTerm (Prod.fst ∘ v) * bTerm (Prod.snd ∘ v)
    have both : (v 0 = x ∧ v 4 = y ∧ FaceLaw (Prod.fst ∘ v)) ↔
        ((v 0).1 = x.1 ∧ (v 4).1 = y.1 ∧ FaceLaw (Prod.fst ∘ v)) ∧
          ((v 0).2 = x.2 ∧ (v 4).2 = y.2) := by
      simp only [Prod.ext_iff]
      tauto
    rw [ite_congr (propext both) (fun _ => rfl) (fun _ => rfl)]
    simp only [aTerm, bTerm, Function.comp_apply]
    split <;> split <;> simp_all
  simp only [term]
  rw [e.sum_comp (fun p => aTerm p.1 * bTerm p.2), Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ b, bTerm b) = (∑ z, h z) ^ 3 * conj (∑ z, h z) ^ 3 from
    sum_pinned_inactive_corners h _ _, mul_comm]

/-- Reindex the discarded colour to the selected character and
inactive coordinates without changing either physical terminal pin. -/
theorem sum_split_inactive_chart {A B X : Type*} [AddCommGroup A] [Fintype A] [Fintype B]
    [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X] (chart : X ≃ A × B)
    (f : A → ℂ) (h : B → ℂ) (x y : X) :
    (∑ v : Corner → X, if v 0 = x ∧ v 4 = y ∧ FaceLaw (Prod.fst ∘ chart ∘ v) then
      signedCornerField (fun z => f (chart z).1 * h (chart z).2) v else 0) =
      ((∑ z, h z) ^ 3 * conj (∑ z, h z) ^ 3) *
        ∑ a : Corner → A,
          if a 0 = (chart x).1 ∧ a 4 = (chart y).1 ∧ FaceLaw a then signedCornerField f a else 0 := by
  refine (Fintype.sum_equiv ((Equiv.refl Corner).arrowCongr chart) _ _ ?_).trans
    (sum_split_inactive_corners f h (chart x) (chart y))
  intro v
  change _ = if chart (v 0) = chart x ∧ chart (v 4) = chart y ∧ FaceLaw (Prod.fst ∘ chart ∘ v) then
    signedCornerField (fun z => f z.1 * h z.2) (chart ∘ v) else 0
  simp only [Equiv.apply_eq_iff_eq]
  rfl

end SymPlGH.TwoSorted.DerivativeCube
