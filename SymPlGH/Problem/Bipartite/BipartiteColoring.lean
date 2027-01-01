module

public import SymPlGH.Problem.Components
public import PlanarHom.BipartiteRankTwoColoring

/-!
# A costed bipartition test for public planar GH inputs

The copied PlanarHom parity solver computes a Boolean colour for every
vertex appearing in an edge constraint. Its correctness is independent
of planarity and includes loops and parallel edges. The public GH input
writer feeds it the exact one-label mixed occurrence code.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.BipartiteRankTwoTractability
open PlanarHom.PlanarityParitySolver
open SymPlGH.Complexity.Structured

noncomputable section

/-- The colourer's success bit and sparse vertex assignment. -/
def bipartiteColoring (input : PlaneGraphInput) :
    Bool × PlanarHom.PlanarityParitySolver.Assignment :=
  coloring input.val.toPlanarHomMixedCode

/-- The computed assignment, with false as the value at isolated
vertices absent from the constraint list. -/
def bipartiteSide (input : PlaneGraphInput) :
    Fin input.val.vertices → Bool :=
  fun vertex => lookup (bipartiteColoring input).2 vertex.val

/-- The public GH graph word can be written as the one-label mixed
occurrence code consumed by the parity solver. -/
theorem publicMixedCode_fp :
    FP publicInputBits MixedCode.encoding
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomMixedCode) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hgraph : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput MixedCode.encoding.encode
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomMixedCode)) := by
    obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
    refine ⟨{ machine with outputsFun := ?_ }⟩
    intro input
    simpa only [encodePlaneGraphInput, id_eq] using
      machine.outputsFun input.val
  have hsource := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit hgraph
  change FP publicInputBits MixedCode.encoding
    ((fun input : PlaneGraphInput =>
      input.val.toPlanarHomMixedCode) ∘ id) at hsource
  simpa only [Function.comp_id] using hsource

/-- The public colouring test is a standard polynomial-time program,
including the exact printed success flag and assignment list. -/
def bipartiteColoringProgram :
    Program PlaneGraphInput (Bool × PlanarHom.PlanarityParitySolver.Assignment)
      publicInputBits.toFinEncoding
      ((BitEncoding.bool.prod assignmentCode).toFinEncoding) := by
  have hcolor : FP publicInputBits
      (BitEncoding.bool.prod assignmentCode)
      bipartiteColoring := by
    have h := publicMixedCode_fp.comp fp_coloring
    change FP publicInputBits
      (BitEncoding.bool.prod assignmentCode)
      (fun input : PlaneGraphInput =>
        coloring input.val.toPlanarHomMixedCode) at h
    exact h
  exact Program.ofPolytime _ _ bipartiteColoring
    (by simpa only [SymPlGH.Complexity.PolytimeComputable,
        FP, BitEncoding.toFinEncoding] using hcolor)

/-- Running `bipartiteColoringProgram` on `input` returns `bipartiteColoring input`. -/
@[simp] theorem bipartiteColoringProgram_run
    (input : PlaneGraphInput) :
    bipartiteColoringProgram.run input = bipartiteColoring input := rfl

/-- Restrict an unrestricted numeric colouring to the public vertex set. -/
private def restrictedSide (input : PlaneGraphInput)
    (color : ℕ → Bool) : Fin input.val.vertices → Bool :=
  fun vertex => color vertex.val

/-- Extend a public shore assignment outside the declared vertices.
The extension is immaterial to every valid edge occurrence. -/
private def extendedSide (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool) : ℕ → Bool :=
  fun vertex => if h : vertex < input.val.vertices then
    side ⟨vertex, h⟩ else false

private theorem proper_of_mixedProper (input : PlaneGraphInput)
    (color : ℕ → Bool)
    (hproper : Proper input.val.toPlanarHomMixedCode color) :
    SymPlGH.TwoSorted.IsProperSide input
      (restrictedSide input color) := by
  intro edge
  have hmem :
      ((input.val.edges.get edge).1,
        ((input.val.edges.get edge).2, 0)) ∈
          input.val.toPlanarHomMixedCode.edges := by
    exact List.mem_map.mpr
      ⟨input.val.edges.get edge, List.get_mem _ _, rfl⟩
  have h := hproper _ hmem
  change color (((input.val.toGraph
    (Classical.choose input.property)).src edge).val) ≠
    color (((input.val.toGraph
      (Classical.choose input.property)).dst edge).val)
  simpa [GraphCode.toPlanarHomMixedCode,
    GraphCode.toGraph] using h

private theorem mixedProper_of_proper (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : SymPlGH.TwoSorted.IsProperSide input side) :
    Proper input.val.toPlanarHomMixedCode
      (extendedSide input side) := by
  intro e he
  obtain ⟨ends, hends, rfl⟩ := List.mem_map.mp he
  obtain ⟨edge, hedge⟩ := List.mem_iff_get.mp hends
  subst ends
  have hvalid := (Classical.choose input.property) edge
  have h := hproper edge
  change side ((input.val.toGraph
    (Classical.choose input.property)).src edge) ≠
    side ((input.val.toGraph
      (Classical.choose input.property)).dst edge) at h
  dsimp [Proper, extendedSide]
  split_ifs with hleft hright
  · simpa [GraphCode.toGraph] using h
  · exact False.elim (hright (by simpa using hvalid.2))
  · exact False.elim (hleft (by simpa using hvalid.1))
  · exact False.elim (hleft (by simpa using hvalid.1))

/-- A successful public colouring produces a proper shore assignment. -/
theorem bipartiteColoring_sound (input : PlaneGraphInput)
    (h : (bipartiteColoring input).1 = true) :
    SymPlGH.TwoSorted.IsProperSide input
      (bipartiteSide input) := by
  exact proper_of_mixedProper input _
    (coloring_sound input.val.toPlanarHomMixedCode h)

/-- The costed success bit decides whether the public multigraph has
any bipartition, including on empty and disconnected graphs. -/
theorem bipartiteColoring_complete (input : PlaneGraphInput) :
    (bipartiteColoring input).1 = true ↔
      ∃ side : Fin input.val.vertices → Bool,
        SymPlGH.TwoSorted.IsProperSide input side := by
  constructor
  · intro h
    exact ⟨bipartiteSide input, bipartiteColoring_sound input h⟩
  · rintro ⟨side, hside⟩
    exact (coloring_complete input.val.toPlanarHomMixedCode).mpr
      ⟨extendedSide input side,
        mixedProper_of_proper input side hside⟩

/-- A failed bipartition test makes every symmetric-block GH summand
zero, even in the presence of loops or multiple components. -/
theorem symmetricBlock_value_zero_of_rejectedColoring
    {leftColours rightColours : ℕ}
    (P : SymPlGH.TwoSorted.Presentation leftColours rightColours)
    (input : PlaneGraphInput)
    (h : (bipartiteColoring input).1 ≠ true) :
    value P.symmetricBlockPresentation input = 0 := by
  exact SymPlGH.TwoSorted.symmetricBlock_value_zero_of_no_properSide
    P input (by
      intro hex
      exact h ((bipartiteColoring_complete input).mpr hex))

end
end SymPlGH.GHStatement
