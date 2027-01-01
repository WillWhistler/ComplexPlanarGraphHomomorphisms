module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.Degree.DegreeWeighted
public import PlanarHom.FisherIncidenceOrdering
public import PlanarHom.Gadgets

/-!
# Pinned class moments on a phased multigraph

Edge endpoint phases are grouped by their actual incidences.
Internal fibres are summed independently, while pinned colours
contribute only the phase powers at the exposed vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators

variable {n : ℕ} {U E C Q K : Type} [Fintype U] [Fintype E]
    [Fintype C] [Fintype Q] [CommSemiring K]

omit [Fintype E] [Fintype Q] in
/-- Summing over colourings that agree with the pins on the boundary equals summing over colourings
    of the private vertices only. -/
theorem sum_pinnedBoundary {pins : Fin n → C} (weight : ((Fin n ⊕ U) → C) → K) :
    (∑ f : (Fin n ⊕ U) → C, if ∀ i, f (.inl i) = pins i then weight f else 0) =
      ∑ f : U → C, weight (Sum.elim pins f) := by
  let split := Equiv.sumArrowEquivProdArrow (Fin n) U C
  have sumEq : (∑ f : (Fin n ⊕ U) → C, if ∀ i, f (.inl i) = pins i then weight f else 0) =
      ∑ p : (Fin n → C) × (U → C), if p.1 = pins then weight (Sum.elim p.1 p.2) else 0 := by
    apply Fintype.sum_equiv split
    intro f
    have roundTrip : Sum.elim (split f).1 (split f).2 = f := by
      funext v
      cases v <;> rfl
    have correct : (split f).1 = pins ↔ ∀ i, f (.inl i) = pins i := funext_iff
    rw [roundTrip]
    by_cases fit : ∀ i, f (.inl i) = pins i
    · rw [ite_eq_left fit,ite_eq_left (correct.mpr fit)]
    · rw [ite_eq_right fit,ite_eq_right (mt correct.mp fit)]
  rw [sumEq,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ,ite_true]

/-- Selecting all edges gives the degree. -/
theorem selectedDegree_eq_degree {V : Type} (G : MultiGraph V E) (v : V) :
    G.selectedDegree Finset.univ v =
      (⟨G.src,G.dst⟩ : PlanarCounting.Statement.MultiGraph V E).degree v := by
  simp only [MultiGraph.selectedDegree,PlanarCounting.Statement.MultiGraph.degree,
    Finset.sum_add_distrib,Finset.card_filter]

omit [Fintype C] [Fintype Q] in
/-- The product of vertex weights raised to degrees is the product over edges of the endpoint
    weights. -/
theorem prod_pow_selectedDegree (G : MultiGraph (Fin n ⊕ U) E) (weight : (Fin n ⊕ U) → K) :
    (∏ v, weight v ^ G.selectedDegree Finset.univ v) =
      ∏ e, weight (G.src e) * weight (G.dst e) := by
  simp only [selectedDegree_eq_degree]
  exact PlanarCounting.Statement.MultiGraph.prod_pow_degree ⟨G.src,G.dst⟩ weight

/-- Class-dependent factors can be left outside the independent
physical fibre sums. The boundary multiplier uses the literal degree
at each original terminal. -/
theorem sum_phased_boundary_classMoments (G : MultiGraph (Fin n ⊕ U) E)
    (classOf : C → Q) (phase : C → K) (core : E → Q → Q → K)
    (classFactor : ((Fin n ⊕ U) → Q) → K) (pins : Fin n → C) :
    (∑ a : (Fin n ⊕ U) → C, if ∀ i, a (.inl i) = pins i then
      ((∏ e, phase (a (G.src e)) *
        core e (classOf (a (G.src e))) (classOf (a (G.dst e))) * phase (a (G.dst e))) *
        classFactor (classOf ∘ a)) else 0) =
      (∏ i : Fin n, phase (pins i) ^ G.selectedDegree Finset.univ (.inl i)) *
        ∑ b : U → Q,
          let assign := Sum.elim (classOf ∘ pins) b
          ((∏ e, core e (assign (G.src e)) (assign (G.dst e))) * classFactor assign) *
            ∏ u : U, ∑ c : C,
              if classOf c = b u then phase c ^ G.selectedDegree Finset.univ (.inr u) else 0 := by
  let term (assign : (Fin n ⊕ U) → Q) :=
    (∏ e, core e (assign (G.src e)) (assign (G.dst e))) * classFactor assign
  let outer (b : U → Q) := term (Sum.elim (classOf ∘ pins) b)
  let power (u : U) (c : C) := phase c ^ G.selectedDegree Finset.univ (.inr u)
  let boundaryWeight := ∏ i : Fin n, phase (pins i) ^ G.selectedDegree Finset.univ (.inl i)
  rw [sum_pinnedBoundary]
  calc
    _ = boundaryWeight * ∑ f : U → C, outer (fun u => classOf (f u)) * ∏ u, power u (f u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      let a := Sum.elim pins f
      have aClass : classOf ∘ a = Sum.elim (classOf ∘ pins) (fun u => classOf (f u)) := by
        funext v
        cases v <;> rfl
      have endpointPhases :
          (∏ e, phase (a (G.src e)) * core e (classOf (a (G.src e))) (classOf (a (G.dst e))) *
            phase (a (G.dst e))) =
            (∏ e, core e (classOf (a (G.src e))) (classOf (a (G.dst e)))) *
              ∏ v, phase (a v) ^ G.selectedDegree Finset.univ v := by
        rw [prod_pow_selectedDegree]
        simp only [Finset.prod_mul_distrib]
        ac_rfl
      change (∏ e, phase (a (G.src e)) *
        core e (classOf (a (G.src e))) (classOf (a (G.dst e))) * phase (a (G.dst e))) *
          classFactor (classOf ∘ a) = _
      rw [endpointPhases,Fintype.prod_sum_type]
      unfold outer
      rw [← aClass]
      unfold term power boundaryWeight
      simp only [a,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
      ac_rfl
    _ = _ := congrArg (boundaryWeight * ·) (TwoSorted.sum_class_fibres classOf power outer)

end SymPlGH
