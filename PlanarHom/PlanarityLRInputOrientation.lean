module

public import PlanarHom.PlanarityLRPaddedComponentQuotient
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Input incidence and DFS edge orientation

The computed DFS traversal may orient an edge occurrence opposite to the
input code. The two endpoint pairs nevertheless agree up to reversal, so
selectively reversing the DFS curves restores the input incidence.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PlanarityLRRealization

open Complexity MultiGraph MultiGraph.Kasteleyn
open PlanarityLRDirect PlanarityLRRawConstraints PlanarityLRConstraints
open PlanarityRotationCode

variable (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)

theorem input_endpoints_of_raw_edge (e : Fin g.edges.length) :
    (edge g e.val).1 = ((g.toMultiGraph hg).src e).val ∧
      (edge g e.val).2.1 = ((g.toMultiGraph hg).dst e).val := by
  simp [edge, MixedCode.toMultiGraph, List.getD_eq_getElem?_getD]

theorem dfs_endpoints_input_or_reverse (e : Fin g.edges.length) :
    (source g e.val, target g e.val) =
        (((g.toMultiGraph hg).src e).val,
          ((g.toMultiGraph hg).dst e).val) ∨
      (source g e.val, target g e.val) =
        (((g.toMultiGraph hg).dst e).val,
          ((g.toMultiGraph hg).src e).val) := by
  rcases source_target_endpoints g e.val with h | h
  · left
    simpa only [(input_endpoints_of_raw_edge g hg e).1,
      (input_endpoints_of_raw_edge g hg e).2] using h
  · right
    simpa only [(input_endpoints_of_raw_edge g hg e).1,
      (input_endpoints_of_raw_edge g hg e).2] using h

/-- Test whether the DFS orientation differs from the literal input
orientation on this occurrence. Loops test false. -/
def dfsInputFlip (e : Fin g.edges.length) : Bool :=
  decide (source g e.val ≠ ((g.toMultiGraph hg).src e).val)

theorem dfsGraph_reverseWhere_src (e : Fin g.edges.length) :
    ((dfsGraph g hg).reverseWhere (dfsInputFlip g hg)).src e =
      (g.toMultiGraph hg).src e := by
  apply Fin.ext
  dsimp only [MultiGraph.reverseWhere, dfsGraph]
  simp only [apply_ite]
  rcases dfs_endpoints_input_or_reverse g hg e with h | h
  · obtain ⟨hs, _⟩ := Prod.mk.inj h
    have hf : dfsInputFlip g hg e = false := by simp [dfsInputFlip, hs]
    simp [hf, hs]
  · obtain ⟨hs, ht⟩ := Prod.mk.inj h
    by_cases heq : source g e.val = ((g.toMultiGraph hg).src e).val
    · have hf : dfsInputFlip g hg e = false := by simp [dfsInputFlip, heq]
      simp [hf, heq]
    · have hf : dfsInputFlip g hg e = true := by simp [dfsInputFlip, heq]
      simpa [hf] using ht

theorem dfsGraph_reverseWhere_dst (e : Fin g.edges.length) :
    ((dfsGraph g hg).reverseWhere (dfsInputFlip g hg)).dst e =
      (g.toMultiGraph hg).dst e := by
  apply Fin.ext
  dsimp only [MultiGraph.reverseWhere, dfsGraph]
  simp only [apply_ite]
  rcases dfs_endpoints_input_or_reverse g hg e with h | h
  · obtain ⟨hs, ht⟩ := Prod.mk.inj h
    have hf : dfsInputFlip g hg e = false := by simp [dfsInputFlip, hs]
    simpa [hf] using ht
  · obtain ⟨hs, ht⟩ := Prod.mk.inj h
    by_cases heq : source g e.val = ((g.toMultiGraph hg).src e).val
    · have hr : ((g.toMultiGraph hg).src e).val =
          ((g.toMultiGraph hg).dst e).val := heq.symm.trans hs
      have hf : dfsInputFlip g hg e = false := by simp [dfsInputFlip, heq]
      simpa [hf, hr] using ht
    · have hf : dfsInputFlip g hg e = true := by simp [dfsInputFlip, heq]
      simpa [hf] using hs

/-- The DFS and input graphs differ only in independently reversed edge
curves. Every original occurrence label is retained. -/
theorem dfsGraph_reverseWhere_eq_input :
    (dfsGraph g hg).reverseWhere (dfsInputFlip g hg) =
      g.toMultiGraph hg := by
  apply congrArg₂ MultiGraph.mk
  · funext e
    exact dfsGraph_reverseWhere_src g hg e
  · funext e
    exact dfsGraph_reverseWhere_dst g hg e

variable (base : Dart (Fin g.edges.length))

/-- The component restriction uses the same per-occurrence orientation test.
The vertex labels and occurrence labels already agree exactly. -/
def componentInputFlip (e : ComponentEdge g
    (componentRoot g (dartHost g base))) : Bool :=
  dfsInputFlip g hg e.val

theorem componentDirectedGraph_reverseWhere_eq_componentGraph :
    (componentDirectedGraph g hg base).reverseWhere
        (componentInputFlip g hg base) =
      componentGraph g hg (componentRoot g (dartHost g base)) := by
  apply congrArg₂ MultiGraph.mk
  · funext e
    apply Subtype.ext
    dsimp only [MultiGraph.reverseWhere]
    simp only [apply_ite]
    exact dfsGraph_reverseWhere_src g hg e.val
  · funext e
    apply Subtype.ext
    dsimp only [MultiGraph.reverseWhere]
    simp only [apply_ite]
    exact dfsGraph_reverseWhere_dst g hg e.val

/-- A drawing of the DFS-oriented component supplies a drawing of the
original input component with its literal edge directions. -/
theorem componentGraph_planar_of_directed
    (h : (componentDirectedGraph g hg base).Planar) :
    (componentGraph g hg (componentRoot g (dartHost g base))).Planar := by
  rw [← componentDirectedGraph_reverseWhere_eq_componentGraph g hg base]
  exact h.reverseWhere (componentInputFlip g hg base)

end PlanarHom.PlanarityLRRealization
