module

public import SymPlGH.Problem.DynamicTwoPortAttachment
public import PlanarHom.EdgeSubstitutionCode
public import Mathlib.Data.List.GetD

/-!
# Occurrence offsets for one materialized two-port template

The last label of a fixed family carries a body supplied at
runtime. The offset for each occurrence is the host vertex
count plus the private widths of all earlier occurrences.
-/

@[expose] public section

namespace PlanarHom.FixedGadgetNetwork

open Complexity

/-- Read one literal occurrence at its allocated offset. -/
def materializedFragment (companions : List Template) (body : MixedCode) (offset : ℕ)
    (e : ℕ × ℕ × ℕ) : MixedCode :=
  compileStep (companions ++ [twoPortTemplate body]) ⟨offset,[],[]⟩ (EdgeSubstitution.gate e)

/-- A materialized fragment for an edge is the attached two-port body when the edge carries the
    body label, and otherwise the compiled gate step of that edge. -/
theorem materializedFragment_choice (companions : List Template) (body : MixedCode) (offset : ℕ)
    (e : ℕ × ℕ × ℕ) :
    materializedFragment companions body offset e =
      if e.2.2 = companions.length then attachTwoPortBody (body,⟨offset,[],[]⟩,e.1,e.2.1)
      else compileStep companions ⟨offset,[],[]⟩ (EdgeSubstitution.gate e) := by
  by_cases selected : e.2.2 = companions.length
  · rw [ite_eq_left selected]
    unfold materializedFragment compileStep attachTwoPortBody gateTemplate
    change attachTemplate ((companions ++ [twoPortTemplate body]).getD e.2.2 emptyTemplate)
      _ [e.1,e.2.1] = _
    rw [selected,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  · rw [ite_eq_right selected]
    unfold materializedFragment compileStep gateTemplate
    change attachTemplate ((companions ++ [twoPortTemplate body]).getD e.2.2 emptyTemplate) _ _ =
      attachTemplate (companions.getD e.2.2 emptyTemplate) _ _
    by_cases earlier : e.2.2 < companions.length
    · rw [List.getD_append _ _ _ _ earlier]
    · have later : companions.length < e.2.2 := by omega
      rw [List.getD_append_right _ _ _ _ later.le, List.getD_eq_default _ _ (by simp only [List.length_singleton]; omega),
        List.getD_eq_default _ _ later.le]

/-- Count every private position of an occurrence, including
isolated private vertices. -/
def materializedWidth (companions : List Template) (body : MixedCode)
    (e : ℕ × ℕ × ℕ) : ℕ :=
  (materializedFragment companions body 0 e).vertices

private theorem materializedFragment_at (companions : List Template) (body : MixedCode) (offset : ℕ)
    (e : ℕ × ℕ × ℕ) :
    (materializedFragment companions body offset e).vertices = offset+materializedWidth companions body e := by
  simp [materializedFragment,materializedWidth,compileStep,attachTemplate]

/-- The original source order determines every allocated interval. -/
def materializedFragments (companions : List Template) (body : MixedCode) (offset : ℕ)
    (edges : List (ℕ × ℕ × ℕ)) : List MixedCode :=
  edges.zipIdx.map fun (e,i) =>
    materializedFragment companions body
      (offset+((edges.take i).map (materializedWidth companions body)).sum) e

private theorem materializedFragments_cons (companions : List Template) (body : MixedCode) (offset : ℕ)
    (e : ℕ × ℕ × ℕ) (edges : List (ℕ × ℕ × ℕ)) :
    materializedFragments companions body offset (e::edges) =
      materializedFragment companions body offset e ::
        materializedFragments companions body (offset+materializedWidth companions body e) edges := by
  simp [materializedFragments,List.zipIdx_cons,List.zipIdx_succ,List.map_map,Function.comp_def,Nat.add_assoc]

private theorem compile_eq_materializedFragments (companions : List Template) (body : MixedCode)
    (g : MixedCode) (edges : List (ℕ × ℕ × ℕ)) :
    let out := materializedFragments companions body g.vertices edges
    compile (companions ++ [twoPortTemplate body]) ⟨g,edges.map EdgeSubstitution.gate⟩ =
      ⟨g.vertices+(edges.map (materializedWidth companions body)).sum,
       g.edges ++ out.flatMap MixedCode.edges,g.unaries ++ out.flatMap MixedCode.unaries⟩ := by
  induction edges generalizing g with
  | nil => simp [compile,materializedFragments]
  | cons e edges ih =>
    let fragment := materializedFragment companions body g.vertices e
    have step : compileStep (companions ++ [twoPortTemplate body]) g (EdgeSubstitution.gate e) =
        ⟨fragment.vertices,g.edges++fragment.edges,g.unaries++fragment.unaries⟩ := rfl
    dsimp only
    change compile (companions ++ [twoPortTemplate body])
      ⟨compileStep (companions ++ [twoPortTemplate body]) g (EdgeSubstitution.gate e),
        edges.map EdgeSubstitution.gate⟩ = _
    first | rw [step,ih,materializedFragments_cons] | (rw [step]; dsimp only; rw [ih, materializedFragments_cons])
    change MixedCode.mk (fragment.vertices+_) (g.edges++fragment.edges++_) (g.unaries++fragment.unaries++_) = _
    have count : fragment.vertices = g.vertices+materializedWidth companions body e :=
      materializedFragment_at companions body g.vertices e
    simp only [count,List.map_cons,List.sum_cons,List.flatMap_cons,List.append_assoc,Nat.add_assoc]
    rfl

/-- A body generated at runtime occupies the same sites as a
fixed-bank substitution instantiated at that body. -/
theorem substitute_eq_materializedFragments (companions : List Template) (body g : MixedCode) :
    let out := materializedFragments companions body g.vertices g.edges
    EdgeSubstitution.substitute (companions ++ [twoPortTemplate body]) g =
      ⟨g.vertices+(g.edges.map (materializedWidth companions body)).sum,
       out.flatMap MixedCode.edges,g.unaries ++ out.flatMap MixedCode.unaries⟩ := by
  have exactCode := compile_eq_materializedFragments companions body ⟨g.vertices,[],g.unaries⟩ g.edges
  simpa only [EdgeSubstitution.substitute,EdgeSubstitution.network,List.nil_append] using exactCode

end PlanarHom.FixedGadgetNetwork
