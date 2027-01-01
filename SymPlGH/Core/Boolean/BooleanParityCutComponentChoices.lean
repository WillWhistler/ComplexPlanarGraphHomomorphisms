module

public import SymPlGH.Core.Boolean.BooleanParityCutFiberCardinality

/-!
# Component choices for a Boolean cut system

A homogeneous cut assignment is one `ZMod 2` bit per endpoint
component. Translation by a known solution then identifies every
solution of an arbitrary edge-parity system with those component
choices. The equivalence includes loops, repeated edges, isolates,
and the empty graph; it does not depend on numeric root selection.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical
open SymPlGH.Algorithm.Pfaffian

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (source target : E → V)

private theorem zmodTwo_eq_of_add_eq_zero
    (first second : ZMod 2) (h : first + second = 0) :
    first = second := by
  have hself : second + second = 0 := CharTwo.add_self_eq_zero second
  calc
    first = first + (second + second) := by rw [hself, add_zero]
    _ = (first + second) + second := by ac_rfl
    _ = second := by rw [h, zero_add]

omit [Fintype E] in
private theorem cutKernel_eq_of_endpointPath
    (g : LinearMap.ker (endpointCutMap source target))
    {first second : V}
    (hpath : Relation.EqvGen
      (EndpointStep source target) first second) :
    g.1 first = g.1 second := by
  have hedge (edge : E) :
      g.1 (source edge) = g.1 (target edge) := by
    have h := congrFun g.2 edge
    rw [endpointCutMap_apply] at h
    exact zmodTwo_eq_of_add_eq_zero _ _ h
  induction hpath with
  | rel first second h =>
      obtain ⟨edge, hfirst, hsecond⟩ := h
      rw [← hfirst, ← hsecond]
      exact hedge edge
  | refl => rfl
  | symm first second h ih => exact ih.symm
  | trans first middle second h₁ h₂ ih₁ ih₂ =>
      exact ih₁.trans ih₂

/-- Pull one component bit back to every vertex of that component. -/
noncomputable def endpointComponentCutKernelPullback :
    (EndpointComponent source target → ZMod 2) →ₗ[ZMod 2]
      LinearMap.ker (endpointCutMap source target) where
  toFun choice := ⟨fun vertex =>
      choice (endpointComponent source target vertex), by
    funext edge
    rw [endpointCutMap_apply]
    have h := endpointComponent_source_eq_target source target edge
    rw [h]
    exact CharTwo.add_self_eq_zero _⟩
  map_add' := by
    intro first second
    apply Subtype.ext
    funext vertex
    rfl
  map_smul' := by
    intro scalar choice
    apply Subtype.ext
    funext vertex
    rfl

omit [Fintype E] in
/-- The pullback to the cut kernel is injective. -/
theorem endpointComponentCutKernelPullback_injective :
    Function.Injective
      (endpointComponentCutKernelPullback source target) := by
  intro first second heq
  funext component
  induction component using Quotient.inductionOn with
  | _ vertex =>
      exact congrArg
        (fun value : LinearMap.ker (endpointCutMap source target) =>
          value.1 vertex) heq

omit [Fintype E] in
/-- The pullback to the cut kernel is surjective. -/
theorem endpointComponentCutKernelPullback_surjective :
    Function.Surjective
      (endpointComponentCutKernelPullback source target) := by
  intro g
  let choice : EndpointComponent source target → ZMod 2 :=
    Quotient.lift (fun vertex : V => g.1 vertex)
      (fun first second h =>
        cutKernel_eq_of_endpointPath source target g h)
  refine ⟨choice, ?_⟩
  apply Subtype.ext
  funext vertex
  rfl

/-- The cut kernel is canonically a space of component bits. -/
noncomputable def endpointComponentCutKernelEquiv :
    (EndpointComponent source target → ZMod 2) ≃ₗ[ZMod 2]
      LinearMap.ker (endpointCutMap source target) :=
  LinearEquiv.ofBijective
    (endpointComponentCutKernelPullback source target)
    ⟨endpointComponentCutKernelPullback_injective source target,
      endpointComponentCutKernelPullback_surjective source target⟩

/-- Once one solution is fixed, every other solution is obtained by
flipping one bit independently on each endpoint component. -/
noncomputable def endpointComponentChoicesEquivCutFiber
    (rhs : E → ZMod 2) (base : V → ZMod 2)
    (hbase : endpointCutMap source target base = rhs) :
    (EndpointComponent source target → ZMod 2) ≃
      {colour : V → ZMod 2 //
        endpointCutMap source target colour = rhs} :=
  (endpointComponentCutKernelEquiv source target).toEquiv.trans
    (endpointCutFiberEquivKernel source target rhs base hbase).symm

omit [Fintype E] in
/-- The equivalence between component choices and the cut fibre adds to the base value at each
    vertex the choice at its endpoint component. -/
@[simp] theorem endpointComponentChoicesEquivCutFiber_apply
    (rhs : E → ZMod 2) (base : V → ZMod 2)
    (hbase : endpointCutMap source target base = rhs)
    (choice : EndpointComponent source target → ZMod 2)
    (vertex : V) :
    ((endpointComponentChoicesEquivCutFiber
      source target rhs base hbase choice).val vertex) =
        base vertex + choice (endpointComponent source target vertex) := by
  rfl

end SymPlGH.Core
