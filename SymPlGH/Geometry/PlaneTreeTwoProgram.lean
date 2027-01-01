module

public import SymPlGH.Geometry.PlaneTreeTwo

/-!
# The plane tree programs of connected two-sorted inputs

Lemmas 15.7 and 17.22 and Sections 13 and 15.

A fielded two-sorted input is read through its plane graph, the one-sorted code of
`toOrdinaryCode` gets its plane tree code (`publicPlaneTreeProgram`), and the root is renamed
to the two-sorted vertex code (`rootNameProgram`).

* `nonempty_planeTreeProgram_residue`: the plane tree program of connected edgeful legal
  inputs of a residue palette.
* `nonempty_planeTreeProgram_odd`: the plane tree program of the odd context.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Medial

abbrev N_planeTreeTwoProgram := natBitEncoding
abbrev B_planeTreeTwoProgram := boolBitEncoding
abbrev RestBits := prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  natBitEncoding)) (listBitEncoding natBitEncoding)

/-- Rename the root of a one-sorted plane tree code to the two-sorted vertex code. -/
def rootNameProgram : Program (ℕ × PlaneTreeCode) PlaneTreeCode
    (prodBitEncoding N_planeTreeTwoProgram planeTreeCodeBits) planeTreeCodeBits := by
  let I := prodBitEncoding N_planeTreeTwoProgram planeTreeCodeBits
  let L := projectFirst N_planeTreeTwoProgram planeTreeCodeBits
  let code := projectSecond N_planeTreeTwoProgram planeTreeCodeBits
  let root := (projectFirst (prodBitEncoding B_planeTreeTwoProgram N_planeTreeTwoProgram) RestBits).comp code
  let n := (projectSecond B_planeTreeTwoProgram N_planeTreeTwoProgram).comp root
  let lt := lessThan.comp (n.fanout L)
  let bit := (selectByBool B_planeTreeTwoProgram).comp (lt.fanout ((constant I B_planeTreeTwoProgram false).fanout (constant I B_planeTreeTwoProgram true)))
  let idx := (selectByBool N_planeTreeTwoProgram).comp (lt.fanout (n.fanout (subtract.comp (n.fanout L))))
  let rest := (projectSecond (prodBitEncoding B_planeTreeTwoProgram N_planeTreeTwoProgram) RestBits).comp code
  exact (bit.fanout idx).fanout rest

/-- The root name program renames the first component of the code by `twoName L` and keeps the
    second. -/
@[simp] theorem rootNameProgram_run (L : ℕ) (code : PlaneTreeCode) :
    rootNameProgram.run (L, code) = (twoName L code.1, code.2) := by
  simp only [rootNameProgram, planeTreeCodeBits, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, lessThan_run, selectByBool_run,
    subtract_run, twoName]
  by_cases h : code.1.2 < L <;> simp [h]

/-- The plane tree program of fielded two-sorted inputs. -/
def fieldedPlaneTreeProgram {l r : ℕ} (P : Presentation l r) (C : MapContourProgram) :
    Program (FieldedInput P) PlaneTreeCode (fieldedInputBits P) planeTreeCodeBits := by
  let graph := fieldedGraphProgram P
  let ord := (Program.ofPolytime publicInputBits SymPlGH.GHStatement.publicInputBits.toFinEncoding
    PlaneInput.toOrdinaryInput PlaneInput.toOrdinaryBitized_polytime).comp graph
  let left := unaryToBinary.comp (GraphCode.leftCountProgram.comp
    (PlaneInput.publicToNumericProgram.comp graph))
  exact rootNameProgram.comp (left.fanout ((publicPlaneTreeProgram C).comp ord))

/-- The fielded plane tree program runs the public plane tree program on the ordinary input and
    renames its first output by `twoName` with the number of left vertices. -/
theorem fieldedPlaneTreeProgram_run {l r : ℕ} (P : Presentation l r) (C : MapContourProgram)
    (x : FieldedInput P) :
    (fieldedPlaneTreeProgram P C).run x =
      (twoName x.graph.val.leftVertices ((publicPlaneTreeProgram C).run x.graph.toOrdinaryInput).1,
        ((publicPlaneTreeProgram C).run x.graph.toOrdinaryInput).2) := by
  simp only [fieldedPlaneTreeProgram, Program.comp_run, Program.fanout_run, rootNameProgram_run,
    unaryToBinary_run, GraphCode.leftCountProgram_run]
  rfl

/-- The root of the plane tree code of a public graph is a one-sorted vertex code. -/
theorem publicPlaneTreeProgram_root (C : MapContourProgram) (input : PlanarCounting.Statement.PlaneGraphInput) :
    ((publicPlaneTreeProgram C).run input).1.1 = false := by
  rw [publicPlaneTreeProgram_run]
  rfl

variable {l r : ℕ} {P : Presentation l r}

/-- The vertices of a connected residue input host darts of its computed map. -/
theorem residue_incident (R : ResiduePalette P) (x : SymPlGH.Evaluation.Odd.ResidueConnectedInput R) :
    let g := x.val.val.val.graph.toOrdinaryInput.val
    ∀ v < g.toPlanarHomMixedCode.vertices,
      ∃ d < 2 * g.toPlanarHomMixedCode.edges.length, hostN g.toPlanarHomMixedCode.edges d = v := by
  intro g v hv
  have hv' : v < x.val.val.val.graph.val.leftVertices + x.val.val.val.graph.val.rightVertices := by
    simpa [g, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode, PlaneInput.toOrdinaryInput,
      GraphCode.toOrdinaryCode] using hv
  obtain ⟨d, hd⟩ := x.property.2 (finSumFinEquiv.symm ⟨v, hv'⟩)
  have hd' : publicBoundaryDiscHost x.val.val.val.graph.toOrdinaryInput d = ⟨v, hv'⟩ := by
    exact finSumFinEquiv.symm.injective hd
  refine ⟨d.val, ?_, ?_⟩
  · have := d.isLt
    simpa [publicBlockFaceMap, publicBoundaryDiscMap,
      PlanarCounting.Statement.GraphCode.computedMap] using this
  · have h1 := computed_host_val g.toPlanarHomMixedCode
      (g.toPlanarHomMixedCode_valid (Classical.choose x.val.val.val.graph.toOrdinaryInput.property)) d
    rw [← h1]
    exact congrArg Fin.val hd'

/-- **The plane tree program of connected edgeful legal inputs of a residue palette.** -/
theorem nonempty_planeTreeProgram_residue (R : ResiduePalette P) (C : MapContourProgram) :
    Nonempty (PlaneTreeProgram (SymPlGH.Evaluation.Odd.residueConnectedInputBits R)
      (fun x => x.val.val.val.graph.val)) := by
  refine ⟨⟨(fieldedPlaneTreeProgram P C).restrictInput.restrictInput.restrictInput, fun x => ?_⟩⟩
  simp only [Program.restrictInput_run]
  rw [fieldedPlaneTreeProgram_run]
  set input := x.val.val.val.graph
  set g := input.toOrdinaryInput.val
  have h := Classical.choose input.toOrdinaryInput.property
  have hE : 0 < g.edges.length := by
    have := x.val.property
    simpa [g, PlaneInput.toOrdinaryInput, GraphCode.toOrdinaryCode] using this
  have hconn : (g.computedMap (Classical.choose input.toOrdinaryInput.property)).Connected :=
    x.property.1.2.2.1
  have hc := (contourProgramOfMapContourProgram 1 0 C).correct
    ⟨g.toPlanarHomMixedCode, publicPlanarValid input.toOrdinaryInput⟩
  have h1 := planeTreeCorrectOn_treeCodeOf_of_connected g
    (Classical.choose input.toOrdinaryInput.property) hE hconn (residue_incident R x) _ hc
  rw [← publicPlaneTreeProgram_run] at h1
  exact planeTreeCorrect_of_ordinary input.val (Classical.choose input.property) _
    (publicPlaneTreeProgram_root C _) h1

/-- **The plane tree program of the odd context** (for Lemma 15.23). -/
theorem nonempty_planeTreeProgram_odd {q : ℕ} {Pq : Presentation q q} {R : ResiduePalette Pq}
    {D : FramedProductData Pq R} {period : ℕ} {L : PlanarCounting.Statement.ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) (C : MapContourProgram) :
    Nonempty (PlaneTreeProgram (SymPlGH.Evaluation.Odd.oddContextBits D period ι)
      (fun x => x.val.val.val.val.graph.val)) := by
  obtain ⟨T⟩ := nonempty_planeTreeProgram_residue (SymPlGH.Evaluation.Odd.recordPalette D period ι) C
  exact ⟨⟨T.program.restrictInput, fun x => by
    simpa only [Program.restrictInput_run] using T.correct x.val⟩⟩

end SymPlGH.Geometry
