module

public import SymPlGH.Decision.Negative.CandValue
public import SymPlGH.Problem.Degree.DegreeWeighted
public import SymPlGH.Problem.BoundaryGraphValue

/-!
# Boundary values of a factored edge on the classes

Lemma 6.1 (at distinct marked vertices the physical tensor is the class tensor pulled
back to the physical colours, multiplied by `∏_v ξ_{x_v}^{deg v}`) and Section 43
(every two-mark class table at degrees divisible by `l` occurs), in the form used by the
ordinary palette: if the edge factors as `M x y = s a_x a_y K(π x, π y)` through a class map `π`, the
boundary value of a graph is `s^{|E|}` times the phases of the marks to their degrees times the class
graph value with edge `K` and, at an inner vertex `v`, the class weight `Σ_{π z = C} a_z^{deg v}`
(`boundaryValue_factor`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open PlanarHom SymPlGH
open scoped BigOperators Classical

/-- Summing a function of the classes against weights on the colours, over all colourings. -/
theorem sum_colourings_fiber {V X C : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype C] [DecidableEq C]
    (π : X → C) (F : (V → C) → ℂ) (w : V → X → ℂ) :
    (∑ col : V → X, F (π ∘ col) * ∏ v, w v (col v)) =
      ∑ g : V → C, F g * ∏ v, ∑ z, if π z = g v then w v z else 0 := by
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [Finset.sum_eq_single (π ∘ col)]
  · congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    simp
  · intro g _ hg
    have : ∃ v, π (col v) ≠ g v := by
      by_contra h
      push Not at h
      exact hg (funext fun v => (h v).symm)
    obtain ⟨v, hv⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
  · simp

/-- **The boundary value of a factored edge** is the class graph value with the class weights of the
inner vertices, times `s^{|E|}` and the phases of the marks to their degrees. -/
theorem boundaryValue_factor {K : Type} [Field K] (ι : K →+* ℂ) {q k n : ℕ}
    (M : Matrix (Fin q) (Fin q) K) (s : ℂ) (a : Fin q → ℂ) (π : Fin q → Fin k) (Hc : Fin k → Fin k → ℂ)
    (hM : ∀ x y, ι (M x y) = s * a x * a y * Hc (π x) (π y)) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → Fin q) :
    ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) x) =
      s ^ Fintype.card E * (∏ i, a (x i) ^ G.degree (.inl i)) *
        ∑ g : V → Fin k, (∏ v, ∑ z, if π z = g v then a z ^ G.degree (.inr v) else 0) *
          ∏ e, Hc (Sum.elim (π ∘ x) g (G.src e)) (Sum.elim (π ∘ x) g (G.dst e)) := by
  unfold boundaryGraphValue
  rw [map_sum]
  have step : ∀ col : V → Fin q, ι ((∏ _v : V, (1 : K)) * ∏ e, M (Sum.elim x col (G.src e)) (Sum.elim x col (G.dst e))) =
      s ^ Fintype.card E * (∏ i, a (x i) ^ G.degree (.inl i)) *
        ((∏ e, Hc (Sum.elim (π ∘ x) (π ∘ col) (G.src e)) (Sum.elim (π ∘ x) (π ∘ col) (G.dst e))) *
          ∏ v, a (col v) ^ G.degree (.inr v)) := by
    intro col
    simp only [Finset.prod_const_one, one_mul, map_prod, hM]
    have hdeg := PlanarHom.MultiGraph.prod_pow_degree G (fun u => a (Sum.elim x col u))
    rw [Fintype.prod_sum_type] at hdeg
    simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
    have hcl : ∀ u, π (Sum.elim x col u) = Sum.elim (π ∘ x) (π ∘ col) u := by
      rintro (i | v) <;> rfl
    simp only [hcl]
    have split : ∀ e, s * a (Sum.elim x col (G.src e)) * a (Sum.elim x col (G.dst e)) *
        Hc (Sum.elim (π ∘ x) (π ∘ col) (G.src e)) (Sum.elim (π ∘ x) (π ∘ col) (G.dst e)) =
        s * (a (Sum.elim x col (G.src e)) * a (Sum.elim x col (G.dst e))) *
        Hc (Sum.elim (π ∘ x) (π ∘ col) (G.src e)) (Sum.elim (π ∘ x) (π ∘ col) (G.dst e)) := fun e => by ring
    simp only [split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hdeg]
    ring
  simp only [step, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  exact (sum_colourings_fiber π (fun g => ∏ e, Hc (Sum.elim (π ∘ x) g (G.src e)) (Sum.elim (π ∘ x) g (G.dst e)))
    (fun v z => a z ^ G.degree (.inr v))).trans (Finset.sum_congr rfl fun g _ => by rw [mul_comm])

/-- **Two marks**: the boundary value is `gval` of the class graph at the classes of the marks. -/
theorem twoMark_factor {K : Type} [Field K] (ι : K →+* ℂ) {q k : ℕ}
    (M : Matrix (Fin q) (Fin q) K) (s : ℂ) (a : Fin q → ℂ) (π : Fin q → Fin k) (Hc : Fin k → Fin k → ℂ)
    (hM : ∀ x y, ι (M x y) = s * a x * a y * Hc (π x) (π y)) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (x y : Fin q) :
    ι (boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y]) =
      s ^ Fintype.card E * (a x ^ G.degree (.inl 0) * a y ^ G.degree (.inl 1)) *
        SymPlGH.Decision.Negative.gval G (Matrix.of Hc)
          (fun v C => ∑ z, if π z = C then a z ^ G.degree (.inr v) else 0) ![π x, π y] := by
  rw [boundaryValue_factor ι M s a π Hc hM G ![x, y], Fin.prod_univ_two]
  congr 1
  unfold SymPlGH.Decision.Negative.gval
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : (π ∘ ![x, y]) = ![π x, π y] := by
    funext i; fin_cases i <;> rfl
  simp only [h, Matrix.of_apply]

end SymPlGH.Decision.Compile.Bal.OrdPal
