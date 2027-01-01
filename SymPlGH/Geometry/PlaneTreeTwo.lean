module

public import SymPlGH.Geometry.PlaneTreeRename
public import SymPlGH.Geometry.PlaneTreeOneProgram
public import SymPlGH.Evaluation.Odd.Skeleton
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# The plane tree program of connected two-sorted inputs

Lemmas 15.7 and 17.22 and Section 13.

A two-sorted graph is read through its one-sorted code (`toOrdinaryCode`: left vertex `i` is
`i`, right vertex `j` is `L + j`); the one-sorted plane tree code is renamed to the two-sorted
vertex codes (`twoName L`: `i < L` is `(false, i)`, otherwise `(true, i − L)`), which carries the
far ends, the vertices and the legs (`planeTreeCorrect_of_ordinary`).

* `nonempty_planeTreeProgram_residue`: the plane tree program of connected edgeful legal
  inputs of a residue palette.
* `nonempty_planeTreeProgram_odd`: the plane tree program of the odd context (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Medial

/-- The two-sorted name of the one-sorted vertex `i` of `toOrdinaryCode`. -/
def twoName (L : ℕ) (v : VertexCode) : VertexCode :=
  if v.2 < L then (false, v.2) else (true, v.2 - L)

/-- **The two-sorted plane tree code from the one-sorted code of `toOrdinaryCode`.** -/
theorem planeTreeCorrect_of_ordinary (g : GraphCode) (hg : g.Valid) (code : PlaneTreeCode)
    (hroot : code.1.1 = false)
    (hc : PlaneTreeCorrectOn (farOne g.toOrdinaryCode.edges)
      ((List.range g.toOrdinaryCode.vertices).map fun i => (false, i))
      g.toOrdinaryCode.edges.length (legsOne g.toOrdinaryCode.edges) code) :
    PlaneTreeCorrect g (twoName g.leftVertices code.1, code.2) := by
  rw [planeTreeCorrect_iff]
  have hlen : g.toOrdinaryCode.edges.length = g.edges.length := by
    simp [GraphCode.toOrdinaryCode]
  rw [hlen] at hc
  have hget : ∀ e : ℕ, g.toOrdinaryCode.edges[e]? =
      (g.edges[e]?).map fun (ab : ℕ × ℕ) => (ab.1, g.leftVertices + ab.2) := by
    intro e; simp [GraphCode.toOrdinaryCode]
  refine planeTreeCorrectOn_rename (twoName g.leftVertices) (fun v => v.1 = false)
    (farOne g.toOrdinaryCode.edges) (farEnd g) ?_ ?_ _ _ ?_ _ _ _ ?_ code hroot hc
  · rintro e ⟨b, n⟩ hb
    simp only at hb
    subst hb
    simp only [farOne, farEnd, hget]
    cases he : g.edges[e]? with
    | none => simp
    | some ab =>
      obtain ⟨a, b⟩ := ab
      have hlt : e < g.edges.length := by
        by_contra hn; rw [List.getElem?_eq_none (by omega)] at he; simp at he
      have ha : a < g.leftVertices := by
        have := (hg ⟨e, hlt⟩).1
        have he' := he
        rw [List.getElem?_eq_getElem hlt] at he'
        simp only [Option.some.injEq] at he'
        simpa [List.get_eq_getElem, he'] using this
      simp only [Option.map_some, twoName]
      by_cases hna : n = a
      · subst hna; simp [ha, twoName]
      · by_cases hnb : n = g.leftVertices + b
        · subst hnb; simp [hna, twoName, ha]
        · by_cases hnl : n < g.leftVertices
          · simp [hna, hnb, hnl]
          · simp [hna, hnb, hnl]; omega
  · rintro e v w hv hw
    simp only [farOne] at hw
    split at hw
    · split_ifs at hw
      · rw [← Option.some.inj hw]
      · rw [← Option.some.inj hw]
    · simp at hw
  · apply List.Perm.of_eq
    simp only [vertexCodes, GraphCode.toOrdinaryCode, List.range_add, List.map_append,
      List.map_map, Function.comp_def, twoName]
    congr 1
    · apply List.map_congr_left
      intro i hi
      simp [List.mem_range.mp hi]
    · apply List.map_congr_left
      intro j _
      simp
  · intro e _
    apply List.Perm.of_eq
    simp only [edgeLegs, legsOne, hget]
    cases he : g.edges[e]? with
    | none => simp
    | some ab =>
      obtain ⟨a, b⟩ := ab
      have hlt : e < g.edges.length := by
        by_contra hn; rw [List.getElem?_eq_none (by omega)] at he; simp at he
      have ha : a < g.leftVertices := by
        have := (hg ⟨e, hlt⟩).1
        rw [List.getElem?_eq_getElem hlt] at he
        simp only [Option.some.injEq] at he
        simpa [List.get_eq_getElem, he] using this
      simp [twoName, ha]

end SymPlGH.Geometry
