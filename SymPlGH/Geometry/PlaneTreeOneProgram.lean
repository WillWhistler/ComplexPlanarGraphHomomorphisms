module

public import SymPlGH.Geometry.PlaneTreeOne
public import SymPlGH.Geometry.PlaneTreePrograms
public import SymPlGH.Problem.NonemptyComponentPrograms

/-!
# The plane tree program of connected one-sorted plane graphs

Lemmas 15.7 and 17.22 and Section 13.

From a contour program of planar maps (`MapContourProgram`), a program of the embedded language
prints, for every public plane graph, the plane tree code of `treeCodeOf` read from its computed
map (`publicPlaneTreeProgram`); on nonempty connected inputs the code is correct for the
one-sorted far ends and legs (`nonempty_planeTreeProgramOn_public`).

* `PlaneTreeProgramOn`: a program printing plane tree codes, correct for given far ends,
  vertices, edge counts and legs of every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Complexity.Structured SymPlGH.Source
open PlanarHom.Complexity (MixedCode)
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Medial

/-- **A plane tree program** on inputs `X`: a program printing a plane tree code that is correct
for the far ends, vertices, number of edges and legs of every input. -/
structure PlaneTreeProgramOn {X : Type} (enc : BitEncoding X)
    (far : X → ℕ → VertexCode → Option VertexCode) (verts : X → List VertexCode)
    (edgeCount : X → ℕ) (legsOf : X → ℕ → List (ℕ × VertexCode)) where
  program : Program X PlaneTreeCode enc planeTreeCodeBits
  correct : ∀ x, PlaneTreeCorrectOn (far x) (verts x) (edgeCount x) (legsOf x) (program.run x)

/-- The mixed code of a plane graph input is planar valid. -/
alias publicPlanarValid := PlanarCounting.Statement.PlaneGraphInput.to_planar_hom_mixed_planar_valid

/-- **The plane tree program of public plane graphs**, from a contour program. -/
def publicPlaneTreeProgram (C : MapContourProgram) :
    Program PlaneGraphInput PlaneTreeCode publicInputBits.toFinEncoding planeTreeCodeBits := by
  let mixed := publicMixedCodeProgram
  let plane := mixed.certifyOutput (predicate := fun g => g.PlanarValid 1 0)
    (fun x => publicPlanarValid x)
  let cc := (contourProgramOfMapContourProgram 1 0 C).program.comp plane
  let rot := (projectFirst (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)).comp
    (arithmeticTablesProgram.comp mixed)
  let srcs := mixedSourcesProgram.comp mixed
  let dsts := mixedTargetsProgram.comp mixed
  exact treeCodeProgram.comp ((srcs.fanout dsts).fanout (rot.fanout cc))

/-- The plane tree program computes the spanning tree of a plane graph input. -/
theorem publicPlaneTreeProgram_run (C : MapContourProgram) (input : PlaneGraphInput) :
    (publicPlaneTreeProgram C).run input =
      treeCodeOf (input.val.edges.map Prod.fst) (input.val.edges.map Prod.snd)
        (SymPlGH.Problem.Potts.rawPottsTables
          (input.val.computedMap (Classical.choose input.property))).1
        ((contourProgramOfMapContourProgram 1 0 C).program.run
          ⟨input.val.toPlanarHomMixedCode, publicPlanarValid input⟩) := by
  have hs : input.val.toPlanarHomMixedCode.edges.map Prod.fst = input.val.edges.map Prod.fst := by
    simp [GraphCode.toPlanarHomMixedCode]
  have hd : (input.val.toPlanarHomMixedCode.edges.map fun e => e.2.1) =
      input.val.edges.map Prod.snd := by
    simp [GraphCode.toPlanarHomMixedCode]
  have hr := arithmeticTablesProgram_run_map input.val.toPlanarHomMixedCode
    (input.val.toPlanarHomMixedCode_valid (Classical.choose input.property))
  simp only [publicPlaneTreeProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    publicMixedCodeProgram_run, mixedSourcesProgram_run, mixedTargetsProgram_run, hs, hd, hr,
    treeCodeProgram_run]
  congr 2

/-- **The plane tree program of nonempty connected public graphs** (one-sorted, loops allowed;
the vertex `i` is `(false, i)`). -/
theorem nonempty_planeTreeProgramOn_public (C : MapContourProgram) :
    Nonempty (PlaneTreeProgramOn nonemptyConnectedPublicGraphBits
      (fun G => farOne G.val.val.val.edges)
      (fun G => (List.range G.val.val.val.vertices).map fun i => (false, i))
      (fun G => G.val.val.val.edges.length) (fun G => legsOne G.val.val.val.edges)) := by
  refine ⟨⟨(publicPlaneTreeProgram C).restrictInput.restrictInput, fun G => ?_⟩⟩
  simp only [Program.restrictInput_run]
  rw [publicPlaneTreeProgram_run]
  have hc := (contourProgramOfMapContourProgram 1 0 C).correct
    ⟨G.val.val.val.toPlanarHomMixedCode, publicPlanarValid G.val.val⟩
  exact planeTreeCorrectOn_treeCodeOf G.val.val.val (Classical.choose G.val.val.property)
    (Classical.choose_spec G.val.val.property) G.val.property G.property _ hc

end SymPlGH.Geometry
