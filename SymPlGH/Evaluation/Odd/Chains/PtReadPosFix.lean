module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegUnitR
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Evaluation.Odd.Chains.PtReadLoopClosure

/-!
# A map commuting with the position at the two ends of a word is fixed by the cut of the pin (Lemma 15.17)

See Lemma 15.17.

Let `pL`, `pR` be the position acting at the left and at the right end of a word `X`, read at the point `t₀` as the
identity and as the cut `Q = passCut X t₀ t₀` of the points of `t₀` returning past `X`. A map `f` of `X` which
commutes with the position, `pL f = f pR`, is read at `t₀` inside the range of the cut: `Q f_(t₀) = f_(t₀)`
(`rd_fix_of_pos_comm`). This is the literal passage of the copied point on the range of `f` (the premise `hQi`).
The commutation holds for every map through an object on which the left and the right actions of the position agree
(`unitLeft_comp_eq_comp_unitRight`): both actions of an endomorphism of the unit are natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

set_option linter.unusedSimpArgs false in
/-- **A map conjugate by the left unitor to a closed point indicator reads as the indicator beside the identity**: if
`λ ≫ e = (p ▷ X) ≫ λ` and `p` reads as the indicator of `t₀`, then `e_(t t')(y | y') = δ_(t t₀) δ_(t' t₀) δ_(y y')`. -/
theorem rd_eq_ind_of_leftUnitor {X : C} (hX : K.wire X) {e : X ⟶ X} {p : 𝟙_ C ⟶ 𝟙_ C} (he : K.act e)
    (hp : K.act p) (hlu : K.act (λ_ X).hom) (hconj : (λ_ X).hom ≫ e = (p ▷ X) ≫ (λ_ X).hom)
    (hlur : ∀ u w, K.rd (λ_ X).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens (𝟙_ C) X w.2).2 then 1 else 0)
    (t₀ : K.Pt) (hpr : ∀ s s' o o', K.rd p (s, o) (s', o') = if s = t₀ ∧ s' = t₀ then 1 else 0)
    (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀) (t t' : K.Pt) (y y' : K.ι X) :
    K.rd e (t, y) (t', y') = if t = t₀ ∧ t' = t₀ ∧ y = y' then 1 else 0 := by
  have h1 : ∀ f : K.ι (𝟙_ C) → ℂ, ∑ o, f o = f o₀ := fun f =>
    Finset.sum_eq_single o₀ (fun b _ hb => absurd (ho b) hb) (by simp)
  have h := congrFun (congrFun (congrArg K.rd hconj) (t, y)) (t', K.pt (𝟙_ C) X o₀ y')
  rw [K.rd_comp hlu he, K.rd_comp (K.act_whiskerRight hX hp) hlu, Matrix.mul_apply, Matrix.mul_apply,
    K.sum_pair, K.sum_pair] at h
  simp only [hlur, K.tens_pt, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and, ptSum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, K.sum_tens (𝟙_ C) X, h1] at h
  rw [h, K.rd_whiskerRight hX hp]
  simp only [K.tens_pt, hpr, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and]
  by_cases hy : y = y' <;> by_cases ht : t = t₀ <;> by_cases ht' : t' = t₀ <;> simp [hy, ht, ht']

/-- **A map commuting with the position at the two ends of a word is fixed by the cut of the pin**: if `pL f = f pR`,
`pL` reads at `t₀` as the identity and `pR` as the cut `Q` of the points of `t₀` returning past `X`, then
`Σ_c Q(a, c) f_(t₀)(c, b) = f_(t₀)(a, b)`. -/
theorem rd_fix_of_pos_comm {X : C} {f pL pR : X ⟶ X} (hf : K.act f) (hL : K.act pL) (hR : K.act pR)
    (hcomm : pL ≫ f = f ≫ pR) (t₀ : K.Pt) (hLr : ∀ y y', K.rd pL (t₀, y) (t₀, y') = if y = y' then 1 else 0)
    (hRr : ∀ y y', K.rd pR (t₀, y) (t₀, y') = K.passCut X t₀ t₀ y y') (a b : K.ι X) :
    ∑ c, K.passCut X t₀ t₀ a c * K.rd f (t₀, c) (t₀, b) = K.rd f (t₀, a) (t₀, b) := by
  have e : K.rd (pL ≫ f) (t₀, a) (t₀, b) = K.rd (f ≫ pR) (t₀, a) (t₀, b) := by rw [hcomm]
  rw [K.rd_comp_pt hL hf, K.rd_comp_pt hf hR] at e
  simp only [hLr, hRr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e.symm

end PtRead

section Unit

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C']

/-- **A map through an object on which the position acts the same on both sides commutes with the position from the
left end to the right end**: if `f = g i` with `i` out of `R`, and `z` acts on `R` the same on the left and on the
right, then `z_L f = f z_R`. -/
theorem unitLeft_comp_eq_comp_unitRight (z : 𝟙_ C' ⟶ 𝟙_ C') {X R : C'} {f : X ⟶ X} {g : X ⟶ R} {i : R ⟶ X}
    (hf : f = g ≫ i) (hR : UnitCommutes z R) : unitLeft z X ≫ f = f ≫ unitRight z X := by
  have hR' : unitLeft z R = unitRight z R := hR
  rw [unitLeft_natural, hf, Category.assoc, ← unitLeft_natural, hR', unitRight_natural, Category.assoc]

end Unit

end SymPlGH.Evaluation.Odd.Chains
