module

public import SymPlGH.Hardness.Ordinary.CompilerGauss
public import SymPlGH.Hardness.Ordinary.MomentModulusApprox

/-!
# Expanding the class value in the separated chart (Lemma 38.1)

Lemmas 38.1 and 38.3 (every inner vertex
contributes `h Ŵ_{n_v}(b_v; k_v)`).

`classValue_eq_gauged`: the class value of a graph whose marks have
degree exactly the period is the sum over class colourings of the inner
vertices of the gauged moments `γ^{deg} W(deg)` at the inner vertices times
the separated form of the gauged core on every edge (Theorem 35.1: the gauge
`γ` is a sign function, so `S = γγ S_γ`; at a mark of degree `h`,
`γ^h = 1`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The separated form of the gauged core (Theorem 35.1). -/
def sepValue (u v : Fin L.order) : ℂ :=
  C.A (C.label u).1 (C.label v).1 (C.label u).2.1 (C.label v).2.1 *
    C.α (C.label u).1 (C.label v).1 (C.label u).2.2.1 * C.α (C.label v).1 (C.label u).1 (C.label v).2.2.1 *
    (-1) ^ (permPairing (C.perm (C.label u).1 (C.label v).1) (C.label u).2.2.1 (C.label v).2.2.1).val *
    C.U (C.label u).1 (C.label u).2.2.2 (C.label v).1 * C.U (C.label v).1 (C.label v).2.2.2 (C.label u).1

/-- Every gauge sign squares to one. -/
alias gauge_sq := SymPlGH.Hardness.Ordinary.Moments.gauge_mul_self

/-- The core of the lift is the separated value conjugated by the gauge signs. -/
theorem core_eq_gauge_sep (u v : Fin L.order) :
    L.core u v = C.gauge u * C.gauge v * sepValue C u v := by
  rw [sepValue, ← C.separated u v]
  calc L.core u v = (C.gauge u * C.gauge u) * (C.gauge v * C.gauge v) * L.core u v := by
        rw [gauge_sq, gauge_sq, one_mul, one_mul]
    _ = _ := by ring

/-- Every gauge sign raised to the period is one. -/
theorem gauge_pow_period (u : Fin L.order) : C.gauge u ^ L.period = 1 := by
  obtain ⟨m, hm⟩ : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd
  rw [hm, pow_mul, sq, gauge_sq, one_pow]

/-- **The gauged class value** (Theorem 35.1 and Lemma 38.1). -/
theorem classValue_eq_gauged {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (hdeg : ∀ i, G.degree (.inl i) = L.period)
    (a : Fin 2 → Fin L.order) :
    ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a =
      ∑ κ : V → Fin L.order, (∏ v, C.gauge (κ v) ^ G.degree (.inr v) *
        classMoment L (G.degree (.inr v)) (κ v)) *
        ∏ e, sepValue C (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)) := by
  have h1 := sum_colour_eq_sum_class (L := L) (fun v => G.degree (.inr v))
    (fun κ => ∏ e, L.core (Sum.elim a κ (G.src e)) (Sum.elim a κ (G.dst e)))
  have e0 : ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a =
      ∑ col : V → Fin q, (∏ v, L.rowPhase (col v) ^ G.degree (.inr v)) *
        ∏ e, L.core (Sum.elim a (L.rowClass ∘ col) (G.src e))
          (Sum.elim a (L.rowClass ∘ col) (G.dst e)) := rfl
  rw [e0, h1]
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

end SymPlGH.Hardness.Ordinary
