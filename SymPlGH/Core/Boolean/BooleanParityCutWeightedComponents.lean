module

public import SymPlGH.Core.Boolean.BooleanParityCutComponentChoices
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Boolean cut fibres by endpoint component

With a known parity solution, arbitrary vertex weights factor into a
product of two exact choices per endpoint component. The formula
allows zero weights and works for loops, duplicate edges, isolates,
and an empty graph.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators
open SymPlGH.Algorithm.Pfaffian

variable {V E K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [CommSemiring K] (source target : E → V)

noncomputable instance endpointComponentFintype :
    Fintype (EndpointComponent source target) := by
  letI : Finite (EndpointComponent source target) :=
    Finite.of_surjective (endpointComponent source target)
      Quotient.mk_surjective
  exact Fintype.ofFinite _

/-- Vertex-weight product from one selected component shift. All
other components contribute the multiplicative identity. -/
noncomputable def endpointComponentWeight
    (weight : V → ZMod 2 → K) (base : V → ZMod 2)
    (component : EndpointComponent source target)
    (shift : ZMod 2) : K :=
  ∏ vertex : V,
    if endpointComponent source target vertex = component then
      weight vertex (base vertex + shift)
    else 1

omit [Fintype E] [DecidableEq V] in
private theorem choiceWeight_eq
    (weight : V → ZMod 2 → K) (base : V → ZMod 2)
    (choice : EndpointComponent source target → ZMod 2) :
    (∏ vertex : V,
      weight vertex
        (base vertex +
          choice (endpointComponent source target vertex))) =
      ∏ component : EndpointComponent source target,
        endpointComponentWeight source target weight base component
          (choice component) := by
  classical
  unfold endpointComponentWeight
  conv_rhs => rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro vertex _
  simp

/-- The weighted fibre is an exact product of two component choices.
The base may be any solution; the value is independent of that
choice. -/
theorem weightedEndpointCutFibre_eq_componentProduct
    (weight : V → ZMod 2 → K)
    (rhs : E → ZMod 2) (base : V → ZMod 2)
    (hbase : endpointCutMap source target base = rhs) :
    (∑ colour ∈ Finset.univ.filter
      (fun colour : V → ZMod 2 =>
        endpointCutMap source target colour = rhs),
      ∏ vertex : V, weight vertex (colour vertex)) =
      ∏ component : EndpointComponent source target,
        (endpointComponentWeight source target weight base component 0 +
          endpointComponentWeight source target weight base component 1) := by
  classical
  let equiv := endpointComponentChoicesEquivCutFiber
    source target rhs base hbase
  calc
    (∑ colour ∈ Finset.univ.filter
      (fun colour : V → ZMod 2 =>
        endpointCutMap source target colour = rhs),
      ∏ vertex : V, weight vertex (colour vertex)) =
        ∑ colour : {colour : V → ZMod 2 //
            endpointCutMap source target colour = rhs},
          ∏ vertex : V, weight vertex (colour.val vertex) := by
          rw [← Finset.sum_subtype_eq_sum_filter]
          simp
    _ = ∑ choice : EndpointComponent source target → ZMod 2,
          ∏ component : EndpointComponent source target,
            endpointComponentWeight source target weight base
              component (choice component) := by
          apply Fintype.sum_equiv equiv.symm
          intro colour
          have hpoint (vertex : V) : colour.val vertex =
              base vertex +
                (equiv.symm colour)
                  (endpointComponent source target vertex) := by
            have h := endpointComponentChoicesEquivCutFiber_apply
              source target rhs base hbase (equiv.symm colour) vertex
            change ((equiv (equiv.symm colour)).val vertex) = _ at h
            simpa only [Equiv.apply_symm_apply] using h
          calc
            (∏ vertex : V, weight vertex (colour.val vertex)) =
                ∏ vertex : V,
                  weight vertex
                    (base vertex +
                      (equiv.symm colour)
                        (endpointComponent source target vertex)) := by
              apply Finset.prod_congr rfl
              intro vertex _
              rw [hpoint vertex]
            _ = _ := choiceWeight_eq source target weight base
              (equiv.symm colour)
    _ = ∏ component : EndpointComponent source target,
          (endpointComponentWeight source target weight base component 0 +
            endpointComponentWeight source target weight base component 1) := by
          calc
            (∑ choice : EndpointComponent source target → ZMod 2,
              ∏ component : EndpointComponent source target,
                endpointComponentWeight source target weight base
                  component (choice component)) =
                ∏ component : EndpointComponent source target,
                  ∑ shift : ZMod 2,
                    endpointComponentWeight source target weight base
                      component shift := by rw [Fintype.prod_sum]
            _ = _ := by
              have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
                decide
              simp [huniv]

end SymPlGH.Core
