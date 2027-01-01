module

public import SymPlGH.Hardness.Sorted.ThreadGadgetValue

/-!
# (Section 28): the physical value of a drawn atom

See Section 28. A drawn signature
(`SignatureDrawing`) is a graph over class tables with the phase moments
of the charges at its private vertices. Its physical version carries on
every edge of kind `j` the charged native table
`(a x / a y) ^ (charge j) · tables j (class x) (class y)` and restricts every
private vertex to its shore. With the constant unary `w (1 - side v)` at
every private vertex, the physical value with the ports at physical
colours `z` is the class-level weighted value (`typedWeightedValue`) with
the normalized phase moments `phaseMoment D w` at the classes of `z`,
provided the ports are balanced modulo the period
(`physical_eq_typedWeightedValue`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open Finset PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement SymPlGH.Hardness.Sorted.Thread
open scoped BigOperators Classical

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- With one sort for every colour and every vertex, the typed weighted
value is the sum over the colourings of the private vertices. -/
theorem typedWeightedValue_single {I V E C S : Type} [Fintype I] [Fintype V] [Fintype E]
    [Fintype C] (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C ℂ) (tag : C → S)
    (sort : I ⊕ V → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (hsort : ∀ v, sort v = s₀)
    (weight : V → C → ℂ) (x : I → C) :
    typedWeightedValue G W tag sort weight x =
      ∑ τ : V → C, (∏ v, weight v (τ v)) *
        ∏ ε, W ε (Sum.elim x τ (G.src ε)) (Sum.elim x τ (G.dst ε)) := by
  unfold typedWeightedValue
  have hind : ∀ f : I ⊕ V → C, (∀ v, tag (f v) = sort v) := fun f v => by rw [htag, hsort]
  rw [sum_sumArrow']
  have step : ∀ (a : I → C) (τ : V → C),
      (if ∀ v, tag (Sum.elim a τ v) = sort v then (1 : ℂ) else 0) *
          (∏ i, if Sum.elim a τ (.inl i) = x i then (1 : ℂ) else 0) *
          (∏ v, weight v (Sum.elim a τ (.inr v))) *
          ∏ ε, W ε (Sum.elim a τ (G.src ε)) (Sum.elim a τ (G.dst ε)) =
        (∏ i, if a i = x i then (1 : ℂ) else 0) *
          ((∏ v, weight v (τ v)) * ∏ ε, W ε (Sum.elim a τ (G.src ε)) (Sum.elim a τ (G.dst ε))) := by
    intro a τ
    have h1 := hind (Sum.elim a τ)
    simp only [h1, implies_true, ↓reduceIte, one_mul, Sum.elim_inl, Sum.elim_inr]
    have key : ∀ A B E : ℂ, A * B * E = A * (B * E) := fun A B E => by ring
    exact key _ _ _
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ => step a τ).trans ?_
  simp only [← Finset.mul_sum]
  exact sum_indicator_pin x (fun a => ∑ τ : V → C, (∏ v, weight v (τ v)) *
    ∏ ε, W ε (Sum.elim a τ (G.src ε)) (Sum.elim a τ (G.dst ε)))

/-- **The physical value of a drawn graph** (Theorem 28.6): over
the charged native tables, with every private vertex on its shore and the
unary `w (1 - side v)`, it is the class-level weighted value with the
normalized phase moments of the charges, at the classes of the ports. -/
theorem physical_eq_typedWeightedValue (w : Fin 2 → ℕ) {I V E : Type} [Fintype I] [Fintype V]
    [Fintype E] (G : PlanarHom.MultiGraph (I ⊕ V) E) {b : ℕ} (kind : E → Fin b)
    (tables : Fin b → Matrix (Fin q) (Fin q) ℂ) (charge : Fin b → ℤ) (side : V → Fin 2)
    (z : I → Fin (l + r))
    (hz : ∀ i, (D.period : ℤ) ∣ MultiGraph.chargeDivergence G (fun ε => charge (kind ε)) (.inl i))
    {S : Type} (tag : Fin q → S) (sort : I ⊕ V → S) (s₀ : S) (htag : ∀ c, tag c = s₀)
    (hsort : ∀ v, sort v = s₀) :
    (∏ v, (w (1 - side v) : ℂ)) *
        (∑ f : V → Fin (l + r), (∏ v, if nativeColourTag (f v) = side v then (1 : ℂ) else 0) *
          ∏ ε, ((nativeAmplitude D (Sum.elim z f (G.src ε)) /
              nativeAmplitude D (Sum.elim z f (G.dst ε))) ^ charge (kind ε) : ℂˣ).val *
            tables (kind ε) (D.quotientClass (Sum.elim z f (G.src ε)))
              (D.quotientClass (Sum.elim z f (G.dst ε)))) =
      typedWeightedValue G (fun ε => tables (kind ε)) tag sort
        (fun v => phaseMoment D w (side v)
          (MultiGraph.chargeDivergence G (fun ε => charge (kind ε)) (.inr v)))
        (D.quotientClass ∘ z) := by
  have hz' : ∀ i, (D.period : ℤ) ∣ netCharge G.src G.dst (fun ε => charge (kind ε)) (.inl i) := by
    intro i
    rw [netCharge_eq_chargeDivergence]
    exact hz i
  rw [sum_pinned_eq_moments D G (fun ε => charge (kind ε)) side (fun ε => tables (kind ε)) z hz',
    typedWeightedValue_single G _ tag sort s₀ htag hsort, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [phaseMoment, netCharge_eq_chargeDivergence, Finset.prod_mul_distrib]
  ring

end SymPlGH.Hardness.Sorted.Pump
