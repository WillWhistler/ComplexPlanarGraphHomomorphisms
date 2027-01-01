module

public import SymPlGH.Paper.Section15LegsClosedRecords
public import SymPlGH.Problem.Cyclic.CyclicTaggedEncoding
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleResidueEdgeScale
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# An instance is evaluated by one closed diagram

The second clause of Lemma 15.6(a), from the instances to the closed diagrams. The record of the
diagram of an instance is written from the record of the instance in polynomial time, and the
diagram has the value of the instance.

* `closedDiagramRecordProgram`: the record of the diagram of an instance, from the record of the
  instance;
* `CyclicTaggedInput.closedDiagramProgram`, `CyclicTaggedInput.closedDiagramProgramBinary`: the
  diagram of an instance, for the encoding of diagrams by the list of their tensors and for the
  encoding by their numbers;
* `CyclicTaggedInput.toClosedDiagramQuery`, `CyclicTaggedInput.toClosedDiagramQueryBinary`: the
  value of an instance is the value of one closed diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarCounting.Statement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped BigOperators

theorem closedMap_mapIdx_pair {α β : Type*} (l : List α) (g : ℕ × α → β) :
    (l.mapIdx fun i e => (i, e)).map g = l.mapIdx fun i e => g (i, e) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- The encoding of a number in binary. -/
abbrev closedNatBits : BitEncoding ℕ := natBitEncoding

/-- The encoding of an edge by the numbers of its ends. -/
abbrev closedEdgeBits : BitEncoding (ℕ × ℕ) := prodBitEncoding natBitEncoding natBitEncoding

variable {T : ℕ}

/-- The wire from the left end of the edge `k` to its edge tensor. -/
def leftEdgeWireProgram (tag : Fin T) :
    Program (ℕ × (ℕ × ℕ)) (LegWireRecord T) (prodBitEncoding closedNatBits closedEdgeBits) (legWireRecordBits T) :=
  let I := prodBitEncoding closedNatBits closedEdgeBits
  let k := projectFirst closedNatBits closedEdgeBits
  let u := (projectFirst closedNatBits closedNatBits).comp (projectSecond closedNatBits closedEdgeBits)
  (constant I (finBitEncoding T) tag).fanout
    (((constant I (finBitEncoding 3) 0).fanout u).fanout ((constant I (finBitEncoding 3) 1).fanout k))

@[simp] theorem leftEdgeWireProgram_run (tag : Fin T) (k u v : ℕ) :
    (leftEdgeWireProgram tag).run (k, (u, v)) = (tag, ((0, u), (1, k))) := by
  simp [leftEdgeWireProgram]

/-- The wire from the edge tensor of the edge `k` to its right end. -/
def rightEdgeWireProgram (tag : Fin T) :
    Program (ℕ × (ℕ × ℕ)) (LegWireRecord T) (prodBitEncoding closedNatBits closedEdgeBits) (legWireRecordBits T) :=
  let I := prodBitEncoding closedNatBits closedEdgeBits
  let k := projectFirst closedNatBits closedEdgeBits
  let v := (projectSecond closedNatBits closedNatBits).comp (projectSecond closedNatBits closedEdgeBits)
  (constant I (finBitEncoding T) tag).fanout
    (((constant I (finBitEncoding 3) 1).fanout k).fanout ((constant I (finBitEncoding 3) 0).fanout v))

@[simp] theorem rightEdgeWireProgram_run (tag : Fin T) (k u v : ℕ) :
    (rightEdgeWireProgram tag).run (k, (u, v)) = (tag, ((1, k), (0, v))) := by
  simp [rightEdgeWireProgram]

/-- The wires of the left ends of the edges. -/
def leftEdgeWiresProgram (tag : Fin T) :
    Program (List (ℕ × ℕ)) (List (LegWireRecord T)) (listBitEncoding closedEdgeBits)
      (listBitEncoding (legWireRecordBits T)) :=
  (mapFramedList (leftEdgeWireProgram tag)).comp (enumerateFramedList closedEdgeBits)

@[simp] theorem leftEdgeWiresProgram_run (tag : Fin T) (edges : List (ℕ × ℕ)) :
    (leftEdgeWiresProgram tag).run edges = edges.mapIdx fun k e => (tag, ((0, e.1), (1, k))) := by
  simp only [leftEdgeWiresProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run,
    closedMap_mapIdx_pair]
  rfl

/-- The wires of the right ends of the edges. -/
def rightEdgeWiresProgram (tag : Fin T) :
    Program (List (ℕ × ℕ)) (List (LegWireRecord T)) (listBitEncoding closedEdgeBits)
      (listBitEncoding (legWireRecordBits T)) :=
  (mapFramedList (rightEdgeWireProgram tag)).comp (enumerateFramedList closedEdgeBits)

@[simp] theorem rightEdgeWiresProgram_run (tag : Fin T) (edges : List (ℕ × ℕ)) :
    (rightEdgeWiresProgram tag).run edges = edges.mapIdx fun k e => (tag, ((1, k), (0, e.2))) := by
  simp only [rightEdgeWiresProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run,
    closedMap_mapIdx_pair]
  rfl

/-- The weights of rows with the numbers of their rows. -/
def rowPlacesProgram {A : Type} (entry : BitEncoding A) :
    Program (List (List A)) (List (ℕ × A)) (listBitEncoding (listBitEncoding entry))
      (listBitEncoding (prodBitEncoding closedNatBits entry)) :=
  (flattenFramedList (prodBitEncoding closedNatBits entry)).comp
    ((mapFramedList (retainedWordRow (Program.identity (prodBitEncoding closedNatBits entry)))).comp
      (enumerateFramedList (listBitEncoding entry)))

@[simp] theorem rowPlacesProgram_run {A : Type} (entry : BitEncoding A) (rows : List (List A)) :
    (rowPlacesProgram entry).run rows = rowPlaces rows := by
  simp only [rowPlacesProgram, Program.comp_run, enumerateFramedList_run, mapFramedList_run,
    flattenFramedList_run, closedMap_mapIdx_pair, retainedWordRow_run, Program.identity_run, rowPlaces]

/-- The wire from the copying tensor of a row to a weight of it. -/
def weightWireProgram {A : Type} (entry : BitEncoding A) :
    Program (ℕ × (ℕ × (A × Fin T))) (LegWireRecord T)
      (prodBitEncoding closedNatBits (prodBitEncoding closedNatBits (prodBitEncoding entry (finBitEncoding T))))
      (legWireRecordBits T) :=
  let E := prodBitEncoding entry (finBitEncoding T)
  let I := prodBitEncoding closedNatBits (prodBitEncoding closedNatBits E)
  let j := projectFirst closedNatBits (prodBitEncoding closedNatBits E)
  let inner := projectSecond closedNatBits (prodBitEncoding closedNatBits E)
  let v := (projectFirst closedNatBits E).comp inner
  let t := (projectSecond entry (finBitEncoding T)).comp ((projectSecond closedNatBits E).comp inner)
  t.fanout (((constant I (finBitEncoding 3) 0).fanout v).fanout ((constant I (finBitEncoding 3) 2).fanout j))

@[simp] theorem weightWireProgram_run {A : Type} (entry : BitEncoding A) (j v : ℕ) (a : A) (t : Fin T) :
    (weightWireProgram entry).run (j, (v, (a, t))) = (t, ((0, v), (2, j))) := by
  simp [weightWireProgram]

theorem weightWireProgram_run_pair {A : Type} (entry : BitEncoding A) (j : ℕ) (p : ℕ × (A × Fin T)) :
    (weightWireProgram entry).run (j, p) = (p.2.2, ((0, p.1), (2, j))) := by
  rcases p with ⟨v, a, t⟩
  simp

/-- The wires at the weights of rows. -/
def weightWiresProgram {A : Type} (entry : BitEncoding A) :
    Program (List (List (A × Fin T))) (List (LegWireRecord T))
      (listBitEncoding (listBitEncoding (prodBitEncoding entry (finBitEncoding T))))
      (listBitEncoding (legWireRecordBits T)) :=
  (mapFramedList (weightWireProgram entry)).comp
    ((enumerateFramedList (prodBitEncoding closedNatBits (prodBitEncoding entry (finBitEncoding T)))).comp
      (rowPlacesProgram (prodBitEncoding entry (finBitEncoding T))))

@[simp] theorem weightWiresProgram_run {A : Type} (entry : BitEncoding A) (rows : List (List (A × Fin T))) :
    (weightWiresProgram entry).run rows = weightWires rows := by
  simp only [weightWiresProgram, Program.comp_run, rowPlacesProgram_run, enumerateFramedList_run,
    mapFramedList_run, closedMap_mapIdx_pair, weightWires]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [weightWireProgram_run_pair]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The mark rows of an instance record, on both sides. -/
abbrev closedRowsBits (P : Presentation l r) (T : ℕ) :=
  prodBitEncoding (cyclicMarkRowsBits P.leftFields.length T) (cyclicMarkRowsBits P.rightFields.length T)

/-- **The record of the diagram of an instance**, from the record of the instance, with the
numbers of tensors written as lists. -/
def closedDiagramRecordProgram (P : Presentation l r) (positive : 0 < T) :
    Program (CyclicInstanceRecord P T) (LegDiagramRecord P T) (cyclicInstanceRecordBits P T)
      (ClosedLegDiagram.legDiagramListedBits P T) :=
  let rows := projectSecond publicInputBits (closedRowsBits P T)
  let g := PlaneInput.publicToNumericProgram.comp (projectFirst publicInputBits (closedRowsBits P T))
  let left := (projectFirst (cyclicMarkRowsBits P.leftFields.length T)
    (cyclicMarkRowsBits P.rightFields.length T)).comp rows
  let right := (projectSecond (cyclicMarkRowsBits P.leftFields.length T)
    (cyclicMarkRowsBits P.rightFields.length T)).comp rows
  let edges := GraphCode.edgeRowsProgram.comp g
  let counts := (GraphCode.leftCountProgram.comp g).fanout
    ((GraphCode.rightCountProgram.comp g).fanout (GraphCode.edgeLengthProgram.comp g))
  let weights := ((flattenFramedList (cyclicMarkEntryBits P.leftFields.length T)).comp left).fanout
    ((flattenFramedList (cyclicMarkEntryBits P.rightFields.length T)).comp right)
  let leftWires := (appendFramedList (legWireRecordBits T)).comp
    (((leftEdgeWiresProgram (negOneTag positive)).comp edges).fanout
      ((weightWiresProgram (finBitEncoding P.leftFields.length)).comp left))
  let rightWires := (appendFramedList (legWireRecordBits T)).comp
    (((rightEdgeWiresProgram (oneTag positive)).comp edges).fanout
      ((weightWiresProgram (finBitEncoding P.rightFields.length)).comp right))
  counts.fanout (weights.fanout (leftWires.fanout rightWires))

theorem closedDiagramRecordProgram_run (P : Presentation l r) (positive : 0 < T)
    (g : PlaneInput) (left : List (List (Fin P.leftFields.length × Fin T)))
    (right : List (List (Fin P.rightFields.length × Fin T))) :
    (closedDiagramRecordProgram P positive).run (g, (left, right)) =
      closedDiagramRecord positive g.val left right := by
  have hg : PlaneInput.publicToNumericProgram.run g = g.val := rfl
  simp [closedDiagramRecordProgram, closedDiagramRecord, hg]

/-- The numbers of tensors, from lists to binary. -/
def closedCountsToBinary (P : Presentation l r) (T : ℕ) :
    Program (LegDiagramRecord P T) (LegDiagramRecord P T) (ClosedLegDiagram.legDiagramListedBits P T)
      (legDiagramRecordBits P T) :=
  (unaryToBinary.parallel (unaryToBinary.parallel unaryToBinary)).mapFirst _

@[simp] theorem closedCountsToBinary_run (P : Presentation l r) (T : ℕ) (x : LegDiagramRecord P T) :
    (closedCountsToBinary P T).run x = x := by
  rcases x with ⟨⟨a, b, e⟩, rest⟩
  simp [closedCountsToBinary]

namespace CyclicTaggedInput

/-- **The diagram of an instance**, written from the instance in polynomial time, for the
encoding of diagrams by the list of their tensors. -/
def closedDiagramProgram (positive : 0 < T) :
    Program (CyclicTaggedInput R T) (ClosedLegDiagram R T) (bits R T) (ClosedLegDiagram.listedBits R T) :=
  Program.ofPolytime _ _ (closedDiagram positive)
    (PolytimeComputable.transport_encoding (inputMap := record) (closedDiagram positive)
      (fun _ => rfl)
      (fun I => by
        change (ClosedLegDiagram.legDiagramListedBits P T).encode
            ((closedDiagramRecordProgram P positive).run (I.graph, (List.ofFn I.left, List.ofFn I.right))) =
          (ClosedLegDiagram.legDiagramListedBits P T).encode (I.closedDiagram positive).record
        rw [closedDiagramRecordProgram_run, closedDiagram_record])
      (closedDiagramRecordProgram P positive).polytime)

@[simp] theorem closedDiagramProgram_run (positive : 0 < T) (I : CyclicTaggedInput R T) :
    (closedDiagramProgram (R := R) positive).run I = I.closedDiagram positive := rfl

/-- The diagram of an instance, for the encoding of diagrams by their numbers of tensors. -/
def closedDiagramProgramBinary (positive : 0 < T) :
    Program (CyclicTaggedInput R T) (ClosedLegDiagram R T) (bits R T) (ClosedLegDiagram.bits R T) :=
  Program.ofPolytime _ _ (closedDiagram positive)
    (PolytimeComputable.transport_encoding (inputMap := record) (closedDiagram positive)
      (fun _ => rfl)
      (fun I => by
        change (legDiagramRecordBits P T).encode
            ((closedCountsToBinary P T).run ((closedDiagramRecordProgram P positive).run
              (I.graph, (List.ofFn I.left, List.ofFn I.right)))) =
          (legDiagramRecordBits P T).encode (I.closedDiagram positive).record
        rw [closedCountsToBinary_run, closedDiagramRecordProgram_run, closedDiagram_record])
      ((closedCountsToBinary P T).comp (closedDiagramRecordProgram P positive)).polytime)

/-- The encoding of values. -/
abbrev closedValueBits (P : Presentation l r) := valueBitEncoding P.field.toValueCodecPresentation

/-- **An instance is evaluated by one closed diagram**: the value of an instance is the value of
its diagram. -/
def toClosedDiagramQuery (positive : 0 < T) (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T) :
    StructuredFiniteQuery (bits R T) (ClosedLegDiagram.listedBits R T) (closedValueBits P) (closedValueBits P)
      value ClosedLegDiagram.value :=
  (ProgramRecovery.toStructuredFiniteQuery
    { transformProgram := closedDiagramProgram positive
      recoverProgram := projectSecond _ _
      correct := fun I => by
        rw [projectSecond_run, closedDiagramProgram_run, closedDiagram_value positive leftDivides rightDivides] } 0)

/-- An instance is evaluated by one closed diagram, for the encoding of diagrams by their numbers
of tensors. -/
def toClosedDiagramQueryBinary (positive : 0 < T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) :
    StructuredFiniteQuery (bits R T) (ClosedLegDiagram.bits R T) (closedValueBits P) (closedValueBits P)
      value ClosedLegDiagram.value :=
  (ProgramRecovery.toStructuredFiniteQuery
    { transformProgram := closedDiagramProgramBinary positive
      recoverProgram := projectSecond _ _
      correct := fun I => by
        rw [projectSecond_run]
        exact closedDiagram_value positive leftDivides rightDivides I } 0)

end CyclicTaggedInput

end SymPlGH.TwoSorted
