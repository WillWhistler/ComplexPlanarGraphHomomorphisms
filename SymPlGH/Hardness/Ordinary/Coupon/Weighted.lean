module

public import SymPlGH.Hardness.Ordinary.CompilerAssemble

/-!
# The class value split at fixed outer labels

Lemma 38.3 (the coupon realizes the compiler sum one tag at a time).
The split of the class value into residual, active and hidden factors
(`classValue_split`, `reading_eq`) holds term by term in the outer labels `ω` of the vertices:
weighting each class colouring by a function `f` of its outer labels weights the term of `ω`
by `f ω` (`weighted_split`). The weighted value `weightedValue` is the class sum of the moments
at the inner vertices and the cores on the edges, with the marks fixed and the weight `f` of the
outer labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (lam : ℕ → ℝ) (ρn : ℕ → Fin C.h → Fin C.s → Fin C.h → ℂ) (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ)

/-- The class value with the marks `a` and the weight `f` of the outer labels. -/
def weightedValue (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (a : Fin 2 → Fin L.order) : ℂ :=
  ∑ κ : V → Fin L.order, (∏ v, classMoment L (G.degree (.inr v)) (κ v)) *
    (∏ e, L.core (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e))) *
      f (fun w => (C.label (Sum.elim a κ w)).1)

/-- With terminal degree the period, the weighted value is the gauged sum over inner labellings. -/
theorem weightedValue_eq_gauged (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (a : Fin 2 → Fin L.order) :
    weightedValue C G f a =
      ∑ κ : V → Fin L.order, (∏ v, C.gauge (κ v) ^ G.degree (.inr v) *
        classMoment L (G.degree (.inr v)) (κ v)) *
        (∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e))) *
          f (fun w => (C.label (Sum.elim a κ w)).1) := by
  unfold weightedValue
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hg : ∏ e, L.core (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) =
      (∏ w, C.gauge (Sum.elim a κ w) ^ G.degree w) *
        ∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) := by
    rw [MultiGraph.prod_pow_degree G (fun w => C.gauge (Sum.elim a κ w)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [core_eq_gauge_sep C]
  rw [hg, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hdeg, gauge_pow_period C, Finset.prod_const_one, one_mul,
    Finset.prod_mul_distrib]
  ring

/-- With terminal degree the period and moments in supported form, the weighted value is the sum of
    vertex weights. -/
theorem weightedValue_eq_sum_wt (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (a : Fin 2 → Fin L.order) :
    weightedValue C G f a =
      ∑ ℓ : V → Lab C, (∑ k : Fin 2 ⊕ V → Fin C.h,
          ∏ w, wt C G lam ρn qn w (Sum.elim (fun j => C.label (a j)) ℓ w) (k w)) *
        (∏ e, sepLab C (Sum.elim (fun j => C.label (a j)) ℓ (G.src e))
          (Sum.elim (fun j => C.label (a j)) ℓ (G.dst e))) *
        f (fun w => (Sum.elim (fun j => C.label (a j)) ℓ w).1) := by
  rw [weightedValue_eq_gauged C G hdeg f a]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => C.label) _ _ fun κ => ?_
  set Λ := Sum.elim (fun j => C.label (a j)) (Equiv.piCongrRight (fun _ => C.label) κ) with hΛ
  have hl : ∀ w, C.label (Sum.elim a κ w) = Λ w := fun w => by cases w <;> rfl
  have hw : (∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) =
      ∏ v, C.gauge (κ v) ^ G.degree (.inr v) * classMoment L (G.degree (.inr v)) (κ v) := by
    rw [← Fintype.prod_sum (fun w k => wt C G lam ρn qn w (Λ w) k), Fintype.prod_sum_type]
    simp only [sum_wt_inl, Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [sum_wt_inr, hmom]
    rfl
  rw [hw]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [sepValue_eq, hl, hl]
  · refine congrArg f ?_
    funext w
    rw [hl]

/-- **The split at fixed outer labels.** -/
theorem weighted_split (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (hmom : ∀ n u, C.gauge u ^ n * classMoment L n u = (Real.sqrt (lam n) : ℂ) *
      ∑ k, ρn n (C.label u).1 (C.label u).2.1 k * C.α (C.label u).1 k (C.label u).2.2.1 *
        qn n (C.label u).1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k)
    (f : (Fin 2 ⊕ V → Fin C.h) → ℂ) (m : Fin 2 → Fin C.h × Fin C.s × Cube C.e) :
    ∑ a0, ∑ a1, weightedValue C G f
        ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0), C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] =
      ∑ ω, f ω * ∑ k, if (m 0).1 = ω (.inl 0) ∧ (m 1).1 = ω (.inl 1) then
        resTag C G lam ρn qn (ω, k) (m 0).2.1 (m 1).2.1 * actTag C G qn (ω, k) (m 0).2.2 (m 1).2.2
        else 0 := by
  -- the weighted sum over labellings, with the mark indicators
  have hstep : ∀ a0 a1, weightedValue C G f
      ![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0), C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] =
      ∑ ℓ : V → Lab C, (fun Λ : Fin 2 ⊕ V → Lab C =>
        ((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
          ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) * f (fun w => (Λ w).1))
        (Sum.elim ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] ℓ) := by
    intro a0 a1
    rw [weightedValue_eq_sum_wt C G lam ρn qn hdeg hmom]
    have : (fun j => C.label (![C.label.symm ((m 0).1, (m 0).2.1, (m 0).2.2, a0),
        C.label.symm ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] j)) =
        ![((m 0).1, (m 0).2.1, (m 0).2.2, a0), ((m 1).1, (m 1).2.1, (m 1).2.2, a1)] := by
      funext j; fin_cases j <;> simp
    rw [this]
  simp only [hstep]
  have key := sum_markInd C m (fun Λ : Fin 2 ⊕ V → Lab C =>
    ((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
      ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) * f (fun w => (Λ w).1))
  rw [← key]
  have h2 : ∀ Λ : Fin 2 ⊕ V → Lab C, markInd C m Λ *
      (((∑ k : Fin 2 ⊕ V → Fin C.h, ∏ w, wt C G lam ρn qn w (Λ w) (k w)) *
          ∏ e, sepLab C (Λ (G.src e)) (Λ (G.dst e))) * f (fun w => (Λ w).1)) =
      ∑ k : Fin 2 ⊕ V → Fin C.h,
      (f (fun w => (Λ w).1) * markO C m (fun w => (Λ w).1) * markP C m (fun w => (Λ w).2.1) *
          resProd C G lam ρn (fun w => (Λ w).1) k (fun w => (Λ w).2.1)) *
        (markX C m (fun w => (Λ w).2.2.1) * actProd C G qn (fun w => (Λ w).1) k (fun w => (Λ w).2.2.1)) *
        hidProd C G (fun w => (Λ w).1) k (fun w => (Λ w).2.2.2) := fun Λ => by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weight_split, markInd_eq]
    ring
  rw [Finset.sum_congr rfl fun Λ _ => h2 Λ, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => sum_split4
    (fun ω p => f ω * markO C m ω * markP C m p * resProd C G lam ρn ω k p)
    (fun ω x => markX C m x * actProd C G qn ω k x) (fun ω a => hidProd C G ω k a)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := split_term C G lam ρn qn m ω k
  have e1 : ∑ p, f ω * markO C m ω * markP C m p * resProd C G lam ρn ω k p =
      f ω * markO C m ω * ∑ p, markP C m p * resProd C G lam ρn ω k p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e1]
  have e2 : f ω * markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
      (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a =
      f ω * (markO C m ω * (∑ p, markP C m p * resProd C G lam ρn ω k p) *
      (∑ x, markX C m x * actProd C G qn ω k x) * ∑ a, hidProd C G ω k a) := by ring
  rw [e2, hs]
  congr 1
  split_ifs
  · rw [resTag_mul]
  · rfl
