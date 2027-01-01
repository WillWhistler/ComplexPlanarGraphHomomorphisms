module

public import SymPlGH.Paper.OddWeightEveryInstanceTable
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale
public import SymPlGH.Problem.BlackFace.BlackFaceEdgelessRouting
public import SymPlGH.Problem.Fielded.FieldedZeroState
public import SymPlGH.Problem.Fielded.FieldedComponentParts

/-!
# The scale of every instance, and the test of admission (Section 15, Lemma 15.25)

* `scaleProgram`, `scaleProgram_run` (**Lemma 15.25, for every instance**): the factor
  `√n^{|E|}` of an instance is computed in polynomial time;
* `admittedTest`, `admittedTest_run`: whether an instance is admitted (connected, with an edge,
  and with no vertex at which the product of the weights vanishes) is decided in polynomial time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

/-- The bits of an instance: those of the legal input. -/
abbrev instanceBits : BitEncoding (Instance E) := residueInputBits (recordPalette D period E.ι)

/-- The input of an instance, with the certificate of legality erased. -/
def viewProgram : Program (Instance E) (FieldedInput (recordPresentation D E.ι)) (instanceBits E)
    (fieldedInputBits (recordPresentation D E.ι)) :=
  Program.eraseSubtype _ _

@[simp] theorem viewProgram_run (x : Instance E) : (viewProgram E).run x = x.val := rfl

/-- The numeric graph code of an instance. -/
def graphCodeProgram : Program (Instance E) GraphCode (instanceBits E) graphNumericEncoding :=
  PlaneInput.publicToNumericProgram.comp ((fieldedGraphProgram _).comp (viewProgram E))

@[simp] theorem graphCodeProgram_run (x : Instance E) :
    (graphCodeProgram E).run x = x.val.graph.val := by
  show PlaneInput.publicToNumericProgram.run ((fieldedGraphProgram _).run x.val) = _
  rw [fieldedGraphProgram_run]
  rfl

/-- The program of the factor `√n^{|E|}`: one factor of the fixed root for each edge. -/
def scaleProgram : Program (Instance E) E.L.K (instanceBits E) (fieldBits E.L) :=
  let C := E.L.toValueCodecPresentation
  let base := constant (instanceBits E) C.bitEncoding E.root
  let markers := unaryMarkers.comp (GraphCode.edgeLengthProgram.comp (graphCodeProgram E))
  C.fieldPowerMarkersProgram.comp (base.fanout markers)

/-- **Lemma 15.25 (Scale), for every instance**: the program returns `√n^{|E|}`. -/
theorem scaleProgram_run (x : Instance E) :
    (scaleProgram E).run x = E.root ^ instanceEdges E x := by
  change E.L.toValueCodecPresentation.fieldPowerMarkersProgram.run
    (E.root, List.replicate (GraphCode.edgeLengthProgram.run ((graphCodeProgram E).run x)) ()) = _
  refine (SymPlGH.Statement.Presentation.fieldPowerMarkersProgram_run
    (P := E.L.toValueCodecPresentation) E.root _).trans ?_
  rw [List.length_replicate, GraphCode.edgeLengthProgram_run, graphCodeProgram_run]
  rfl

/-- **Lemma 15.25 (Scale), for every instance**: the factor `√n^{|E|}` is computable in polynomial
time. -/
theorem scale_polytime_core :
    PolytimeComputable (instanceBits E) (fieldBits E.L) (fun x => E.root ^ instanceEdges E x) := by
  have h := (scaleProgram E).polytime
  have e : (scaleProgram E).run = fun x => E.root ^ instanceEdges E x := funext (scaleProgram_run E)
  rwa [e] at h

/-! ## The test of admission -/

/-- Whether an instance has exactly one component. -/
def onePartProgram : Program (Instance E) Bool (instanceBits E) boolBitEncoding :=
  let parts := (lengthFramedList _).comp
    (PlaneInput.completionComponentPartsProgram.comp ((fieldedGraphProgram _).comp (viewProgram E)))
  equal.comp (parts.fanout (constant (instanceBits E) natBitEncoding 1))

theorem onePartProgram_run (x : Instance E) :
    (onePartProgram E).run x = true ↔ x.val.graph.completionComponentParts.length = 1 := by
  show equal.run ((lengthFramedList (listBitEncoding natBitEncoding)).run (PlaneInput.completionComponentPartsProgram.run
    ((fieldedGraphProgram _).run x.val)), 1) = true ↔ _
  rw [equal_run, lengthFramedList_run, PlaneInput.completionComponentPartsProgram_run,
    fieldedGraphProgram_run, decide_eq_true_iff]

/-- Whether an instance has no edge. -/
def edgelessProgram : Program (Instance E) Bool (instanceBits E) boolBitEncoding :=
  (fieldedCheckerboardEdgelessTest _).comp (viewProgram E)

theorem edgelessProgram_run (x : Instance E) :
    (edgelessProgram E).run x = true ↔ instanceEdges E x = 0 :=
  (fieldedCheckerboardEdgelessTest_run _ x.val).trans List.length_eq_zero_iff.symm

/-- Whether some vertex of an instance has the zero function as the product of its weights. -/
def zeroStateProgram : Program (Instance E) Bool (instanceBits E) boolBitEncoding :=
  (fieldedZeroStateProgram _).comp (viewProgram E)

theorem zeroStateProgram_run (x : Instance E) :
    (zeroStateProgram E).run x = true ↔ x.val.HasZeroMarkState :=
  fieldedZeroStateProgram_exact x.val

/-- The program deciding whether an instance is admitted. -/
def admittedTest : Program (Instance E) Bool (instanceBits E) boolBitEncoding :=
  let combine := ofFiniteDomain (prodBitEncoding boolBitEncoding
    (prodBitEncoding boolBitEncoding boolBitEncoding)) boolBitEncoding
    (fun s : Bool × Bool × Bool => !s.1 && s.2.1 && !s.2.2)
  combine.comp ((edgelessProgram E).fanout ((onePartProgram E).fanout (zeroStateProgram E)))

/-- **Admission is decided in polynomial time.** -/
theorem admittedTest_run (x : Instance E) : (admittedTest E).run x = true ↔ IsAdmitted E x := by
  have hedge := edgelessProgram_run E x
  have hzero := zeroStateProgram_run E x
  have hpart := onePartProgram_run E x
  show (!((edgelessProgram E).run x) && (onePartProgram E).run x && !((zeroStateProgram E).run x))
    = true ↔ _
  unfold IsAdmitted
  cases ha : (edgelessProgram E).run x <;> cases hb : (onePartProgram E).run x <;>
    cases hc : (zeroStateProgram E).run x <;>
    simp only [ha, hb, hc, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, true_iff, false_iff] at hedge hzero hpart ⊢
  all_goals first
    | (intro ⟨h1, h2, h3⟩; first
        | omega
        | exact hpart ((connected_iff_one_component E x h1).mp h2)
        | exact h3 hzero)
    | (have hpos : 0 < instanceEdges E x := Nat.pos_of_ne_zero hedge
       exact ⟨hpos, (connected_iff_one_component E x hpos).mpr hpart, hzero⟩)

end SymPlGH.Paper.OddWeightEveryInstance
