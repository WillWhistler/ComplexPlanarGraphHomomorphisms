module

public import SymPlGH.Even.Direct.RecordPlanarClosure
public import PlanarHom.Basic

/-!
# Edge sums and port states of a network on a graph

See Section 43. A graph `H` is read as a network: every edge `ε`
carries a variable in `C × C`, its colours at the source end (`true`) and at the target end
(`false`), summed with the edge weight `ω ε`; every vertex carries a state that reads the colours at
the ends of the edges at it.

* `weightedSum`: the summation of one edge variable with its weight, as a linear map.
* `edgeSum_weightedSum`: the iterated sum over all edges is one sum over all assignments of the
  edge variables, weighted by the product of the edge weights.
* `portState`: a vertex state of the form `Σ_t κ t ∏_p [colour at p = col t p]` on a list of ports.
* `sum_prod_portState`: summing the product of such states over all edge variables gives the
  sum over a choice `τ v` at every vertex of the product of `κ v (τ v)` and the edge weights at
  the colours `col` chosen at both ends of every edge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Diagram

open PlanarHom SymPlGH.Record.Direct
open scoped BigOperators

section EdgeSum

variable {E I R : Type} [Fintype I] [CommRing R] (ω : E → I → R)

/-- The summation of one variable with weights `ω e`, as a linear map. -/
def weightedSum (e : E) : (I → R) →ₗ[R] R where
  toFun g := ∑ i, ω e i * g i
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The weighted sum at `e` is `∑ᵢ ω e i · g i`. -/
theorem weightedSum_apply (e : E) (g : I → R) : weightedSum ω e g = ∑ i, ω e i * g i := rfl

/-- Two weighted sums commute. -/
theorem weightedSum_comm (e e' : E) (g : I → I → R) :
    weightedSum ω e (fun a => weightedSum ω e' (fun b => g a b)) =
      weightedSum ω e' (fun b => weightedSum ω e (fun a => g a b)) := by
  simp only [weightedSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype E] [DecidableEq E] [DecidableEq I]

/-- The assignments agreeing with `c` off the listed variables. -/
def agreeOff (es : List E) (c : E → I) : Finset (E → I) :=
  Finset.univ.filter fun a => ∀ e, e ∉ es → a e = c e

/-- The iterated edge sum over distinct edges is the sum over the assignments agreeing off them of
    the weighted values. -/
theorem edgeSum_eq_sum_agreeOff (F : (E → I) → R) :
    ∀ (es : List E), es.Nodup → ∀ c : E → I,
      edgeSum (weightedSum ω) es F c =
        ∑ a ∈ agreeOff es c, (es.map fun e => ω e (a e)).prod * F a
  | [], _, c => by
      have : agreeOff [] c = {c} := by
        ext a
        simp only [agreeOff, List.not_mem_nil, not_false_eq_true, forall_const, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext h, fun h => by simp [h]⟩
      simp [edgeSum, this]
  | e :: es, hnd, c => by
      have he : e ∉ es := (List.nodup_cons.mp hnd).1
      have ih := edgeSum_eq_sum_agreeOff F es (List.nodup_cons.mp hnd).2
      simp only [edgeSum, weightedSum_apply, ih, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (agreeOff (e :: es) c) (fun a => a e)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hset : (agreeOff (e :: es) c).filter (fun a => a e = x) = agreeOff es (Function.update c e x) := by
        ext a
        simp only [agreeOff, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, not_or]
        constructor
        · rintro ⟨h, rfl⟩ e' he'
          by_cases h' : e' = e
          · subst h'; simp
          · rw [Function.update_of_ne h']; exact h e' ⟨h', he'⟩
        · intro h
          have hx : a e = x := by simpa using h e he
          refine ⟨fun e' he' => ?_, hx⟩
          rw [h e' he'.2, Function.update_of_ne he'.1]
      rw [hset]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hx : a e = x := by
        simp only [agreeOff, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simpa using ha e he
      simp only [List.map_cons, List.prod_cons, hx]
      ring

/-- **The iterated edge sum over all variables** is one sum over all assignments. -/
theorem edgeSum_weightedSum (es : List E) (hnd : es.Nodup) (hall : ∀ e, e ∈ es)
    (F : (E → I) → R) (c : E → I) :
    edgeSum (weightedSum ω) es F c = ∑ a : E → I, (∏ e, ω e (a e)) * F a := by
  rw [edgeSum_eq_sum_agreeOff ω F es hnd c]
  have hu : agreeOff es c = Finset.univ := by
    ext a; simp [agreeOff, hall]
  rw [hu]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← List.prod_toFinset _ hnd]
  congr 2
  ext e; simp [hall]

end EdgeSum

section PortStates

variable {VV EE C T R : Type} [Fintype VV] [DecidableEq VV] [Fintype EE] [DecidableEq EE]
  [Fintype C] [DecidableEq C] [Fintype T]
  [CommRing R]

/-- The colour read by a port in the variable of its edge: the first coordinate at the source end
(`true`), the second at the target end. -/
def readEnd (b : Bool) (v : C × C) : C := if b then v.1 else v.2

/-- The vertex of a port of a graph. -/
def portHost (H : MultiGraph VV EE) (p : EE × Bool) : VV := if p.2 then H.src p.1 else H.dst p.1

/-- A vertex state on a list of ports: `Σ_t κ t ∏_p [colour at p = col t p]`. -/
def portState (κ : T → R) (col : T → EE × Bool → C) (w : List (EE × Bool)) (a : EE → C × C) : R :=
  ∑ t, κ t * (w.map fun p => if readEnd p.2 (a p.1) = col t p then (1 : R) else 0).prod

/-- **Sum over all edge variables of a product of port states.** -/
theorem sum_prod_portState (H : MultiGraph VV EE) (ω : EE → C × C → R) (κ : VV → T → R)
    (col : T → EE × Bool → C) (rows : VV → List (EE × Bool)) (nodup : ∀ v, (rows v).Nodup)
    (mem : ∀ v p, p ∈ rows v ↔ portHost H p = v) :
    ∑ a : EE → C × C, (∏ e, ω e (a e)) * ∏ v, portState (κ v) col (rows v) a =
      ∑ τ : VV → T, (∏ v, κ v (τ v)) *
        ∏ e, ω e (col (τ (H.src e)) (e, true), col (τ (H.dst e)) (e, false)) := by
  -- a product of rows is a product over ports
  have rowsProd : ∀ (g : VV → EE × Bool → R),
      ∏ v, ((rows v).map (g v)).prod = ∏ p : EE × Bool, g (portHost H p) p := by
    intro g
    have h1 : ∀ v, ((rows v).map (g v)).prod =
        ∏ p ∈ Finset.univ.filter (fun p => portHost H p = v), g (portHost H p) p := by
      intro v
      rw [← List.prod_toFinset _ (nodup v)]
      have hs : (rows v).toFinset = Finset.univ.filter (fun p => portHost H p = v) := by
        ext p; simp [mem]
      rw [hs]
      exact Finset.prod_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2]
    simp only [h1]
    exact Finset.prod_fiberwise Finset.univ (portHost H) (fun p => g (portHost H p) p)
  have expand : ∀ a : EE → C × C, ∏ v, portState (κ v) col (rows v) a =
      ∑ τ : VV → T, (∏ v, κ v (τ v)) *
        ∏ p : EE × Bool, (if readEnd p.2 (a p.1) = col (τ (portHost H p)) p then (1 : R) else 0) := by
    intro a
    simp only [portState]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact rowsProd (fun v p => if readEnd p.2 (a p.1) = col (τ v) p then (1 : R) else 0)
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have edges : ∀ a : EE → C × C,
      (∏ e, ω e (a e)) * ((∏ v, κ v (τ v)) *
        ∏ p : EE × Bool, (if readEnd p.2 (a p.1) = col (τ (portHost H p)) p then (1 : R) else 0)) =
      (∏ v, κ v (τ v)) * ∏ e, (ω e (a e) *
        ((if (a e).1 = col (τ (H.src e)) (e, true) then (1 : R) else 0) *
          (if (a e).2 = col (τ (H.dst e)) (e, false) then (1 : R) else 0))) := by
    intro a
    rw [Fintype.prod_prod_type, Finset.prod_mul_distrib]
    simp only [Fintype.prod_bool, readEnd, portHost, ite_true, Bool.false_eq_true, ite_false]
    ring
  simp only [edges, ← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Fintype.prod_sum (fun e (v : C × C) => ω e v *
    ((if v.1 = col (τ (H.src e)) (e, true) then (1 : R) else 0) *
      (if v.2 = col (τ (H.dst e)) (e, false) then (1 : R) else 0)))]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (col (τ (H.src e)) (e, true))]
  · rw [Finset.sum_eq_single (col (τ (H.dst e)) (e, false))]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

end PortStates

end SymPlGH.Decision.Diagram
