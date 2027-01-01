module

public import SymPlGH.Problem.Bipartite.BipartiteSideTable
public import PlanarHom.ListContextFilterMachines

/-!
# Costed sorted shore lists for planar GH inputs

The parity assignment is evaluated on the full declared vertex range.
Filtering that range gives sorted numeric vertex lists for each shore.
The lists include isolated vertices and can feed exact index search.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.PlanarityParitySolver
open PlanarHom.BipartiteRankTwoTractability

noncomputable section

/-- The vertices on a shore, in order. -/
def bipartiteVertexNumbers
    (input : PlaneGraphInput) (shore : Bool) : List ℕ :=
  (List.range input.val.vertices).filter fun vertex =>
    lookup (bipartiteColoring input).2 vertex == shore

/-- Filtering the public numeric vertex range agrees with Mathlib's
increasing shore enumeration. -/
theorem range_filter_eq_finset_sort_map (count : ℕ)
    (predicate : ℕ → Bool) :
    (List.range count).filter predicate =
      ((Finset.univ.filter
        (fun vertex : Fin count => predicate vertex.val = true)).sort
          (· ≤ ·)).map Fin.val := by
  let shore : Finset (Fin count) :=
    Finset.univ.filter
      (fun vertex : Fin count => predicate vertex.val = true)
  have hleft : ((List.range count).filter predicate).SortedLT :=
    (List.sortedLT_range count).pairwise.filter predicate |>.sortedLT
  have hright : (shore.sort (· ≤ ·)).map Fin.val |>.SortedLT :=
    ((shore.sortedLT_sort).pairwise.map Fin.val
      (fun _ _ h => h)).sortedLT
  apply hleft.eq_of_mem_iff hright
  intro vertex
  simp only [List.mem_filter, List.mem_range, List.mem_map,
    Finset.mem_sort]
  constructor
  · rintro ⟨hbound, hp⟩
    exact ⟨⟨vertex, hbound⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · rintro ⟨indexed, hp, heq⟩
    subst vertex
    exact ⟨indexed.isLt, (Finset.mem_filter.mp hp).2⟩

/-- The left vertex numbers are the vertices of the left shore in increasing order. -/
theorem bipartiteVertexNumbers_false_eq_sorted
    (input : PlaneGraphInput) :
    bipartiteVertexNumbers input false =
      ((SymPlGH.TwoSorted.leftVertexSet input
        (bipartiteSide input)).sort (· ≤ ·)).map Fin.val := by
  have h := range_filter_eq_finset_sort_map input.val.vertices
    (fun vertex =>
      lookup (bipartiteColoring input).2 vertex == false)
  convert h using 1 <;>
    simp [bipartiteVertexNumbers, SymPlGH.TwoSorted.leftVertexSet,
      bipartiteSide, Bool.beq_eq_decide_eq]; rfl

/-- The right vertex numbers are the vertices outside the left vertex set, in increasing order. -/
theorem bipartiteVertexNumbers_true_eq_sorted
    (input : PlaneGraphInput) :
    bipartiteVertexNumbers input true =
      (((SymPlGH.TwoSorted.leftVertexSet input
        (bipartiteSide input))ᶜ).sort (· ≤ ·)).map Fin.val := by
  have h := range_filter_eq_finset_sort_map input.val.vertices
    (fun vertex =>
      lookup (bipartiteColoring input).2 vertex == true)
  have hsets :
      (SymPlGH.TwoSorted.leftVertexSet input
        (bipartiteSide input))ᶜ =
      Finset.univ.filter
        (fun vertex : Fin input.val.vertices =>
          (lookup (bipartiteColoring input).2 vertex.val == true) = true) := by
    ext vertex
    simp only [SymPlGH.TwoSorted.leftVertexSet, Finset.mem_compl]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change
      (lookup (bipartiteColoring input).2 vertex.val ≠ false) ↔
        (lookup (bipartiteColoring input).2 vertex.val == true) = true
    cases h : lookup (bipartiteColoring input).2 vertex.val <;>
      simp
  rw [hsets]
  exact h

/-- The vertex numbers of a shore are computable in polynomial time. -/
theorem bipartiteVertexNumbers_fp (shore : Bool) :
    FP publicInputBits BitEncoding.nat.list
      (fun input : PlaneGraphInput =>
        bipartiteVertexNumbers input shore) := by
  let contextCode := assignmentCode
  let indexCode := BitEncoding.nat
  let inputCode := contextCode.prod indexCode
  have hlookup : FP inputCode BitEncoding.bool
      (fun input : PlanarHom.PlanarityParitySolver.Assignment × ℕ => lookup input.1 input.2) := by
    let index : FP inputCode indexCode Prod.snd :=
      fp_snd contextCode indexCode
    let assignment : FP inputCode contextCode Prod.fst :=
      fp_fst contextCode indexCode
    exact (index.pair assignment).comp fp_lookup
  have htest : FP inputCode BitEncoding.bool
      (fun input : PlanarHom.PlanarityParitySolver.Assignment × ℕ =>
        lookup input.1 input.2 == shore) := by
    exact hlookup.comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary
        BitEncoding.bool (fun bit => bit == shore))
  have hassignment : FP MixedCode.encoding contextCode
      (fun graph : MixedCode => (coloring graph).2) :=
    fp_coloring.comp
      (fp_snd BitEncoding.bool assignmentCode)
  have hrange : FP MixedCode.encoding indexCode.list
      (fun graph : MixedCode => List.range graph.vertices) :=
    MixedCode.fp_vertices.comp
      PlanarHom.UnaryArithmeticMachines.fp_range
  have hmixed : FP MixedCode.encoding indexCode.list
      (fun graph : MixedCode =>
        (List.range graph.vertices).filter
          (fun vertex => lookup (coloring graph).2 vertex == shore)) :=
    (hassignment.pair hrange).comp
      (PlanarHom.ListContextFilterMachines.fp_filterWithContext
        contextCode indexCode
        (fun input : PlanarHom.PlanarityParitySolver.Assignment × ℕ =>
          lookup input.1 input.2 == shore) htest)
  have h := publicMixedCode_fp.comp hmixed
  change FP publicInputBits indexCode.list
    (fun input : PlaneGraphInput =>
      bipartiteVertexNumbers input shore) at h
  exact h

end
end SymPlGH.GHStatement
