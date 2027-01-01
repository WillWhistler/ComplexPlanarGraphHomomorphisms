module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseBranchShrink
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# The phase table of the cofacial-pins evaluator as a program

The phase of the cofacial-pins evaluation is a sum over the edges of the graph
of a Boolean term in the labels of the two endpoints and their pin bits. A label
word of length `2n` carries the first label bit of every vertex, then the second
label bit of every vertex. Reads past the end of a word give `false`.

On an affine family of label words, given by an offset and a list of generators,
the evaluator needs the phase at the offset, the polar matrix of the phase on the
generators, and one mod-four unary tag per generator (`2` when the phase changes
along the generator, `0` otherwise). The pair (polar matrix, tags) is the
full-phase packet consumed by Gaussian pair completion. This file gives these
tables as plain functions and as one standard polynomial-time program
(Section 49).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

/-- The two label bits of vertex `v` in a block-layout label word for `n`
vertices: bit `v` and bit `n + v`. -/
def phaseLabel (n : ℕ) (labels : List Bool) (v : ℕ) : Bool × Bool :=
  (labels.getD v false, labels.getD (n + v) false)

/-- The phase contribution of one edge with endpoint labels `x`, `y` and
endpoint pin bits `kx`, `ky`: the product `Q(x)Q(y)` plus the two pin pairings. -/
def phaseEdgeTerm (x kx y ky : Bool × Bool) : Bool :=
  (x.1 && x.2 && y.1 && y.2) ^^ ((kx.1 && y.1) ^^ (kx.2 && y.2)) ^^
    ((ky.1 && x.1) ^^ (ky.2 && x.2))

/-- The phase at one label word: the XOR over all edges of the edge terms. -/
def cofacialPhaseAt (n : ℕ) (edges : List (ℕ × ℕ))
    (pinBits : List (Bool × Bool)) (labels : List Bool) : Bool :=
  edges.foldl (fun acc e => acc ^^
    phaseEdgeTerm (phaseLabel n labels e.1) (pinBits.getD e.1 (false, false))
      (phaseLabel n labels e.2) (pinBits.getD e.2 (false, false))) false

/-- Componentwise XOR of two label words; the first word's length is kept and
a short second word is padded with zeros. -/
abbrev xorWord (a b : List Bool) : List Bool := boolRowXorPadded a b

/-- The phase at the offset of an affine family, together with the full-phase
packet of the phase on the generators: the polar matrix and the unary tags. -/
def cofacialPhaseTable (n : ℕ) (edges : List (ℕ × ℕ))
    (pinBits : List (Bool × Bool)) (offset : List Bool)
    (gens : List (List Bool)) : Bool × BooleanFullPhaseBranchInput :=
  let f := cofacialPhaseAt n edges pinBits
  (f offset,
    (gens.map fun g => gens.map fun h =>
        f (xorWord (xorWord offset g) h) ^^ f (xorWord offset g) ^^
          f (xorWord offset h) ^^ f offset,
      gens.map fun g => if f (xorWord offset g) ^^ f offset then (2 : Fin 4) else 0))

/-- The graph data of the phase: the vertex count, the edges as pairs of
vertices, and the pin bits of the vertices. -/
abbrev CofacialGraphData := ℕ × (List (ℕ × ℕ) × List (Bool × Bool))

/-- The vertex count in binary; edges and pin bits as framed lists. -/
abbrev cofacialGraphDataEncoding : BitEncoding CofacialGraphData :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (prodBitEncoding boolBitEncoding boolBitEncoding)))

abbrev CofacialPinsProgramPhase.N := natBitEncoding
open CofacialPinsProgramPhase
abbrev B_cofacialPinsProgramPhase := boolBitEncoding
abbrev BB_cofacialPinsProgramPhase := prodBitEncoding B_cofacialPinsProgramPhase B_cofacialPinsProgramPhase
abbrev CofacialPinsProgramPhase.W := listBitEncoding B_cofacialPinsProgramPhase
abbrev CofacialPinsProgramPhase.WW := listBitEncoding W
abbrev LE_cofacialPinsProgramPhase := listBitEncoding (prodBitEncoding N N)
abbrev CofacialPinsProgramPhase.LP := listBitEncoding BB_cofacialPinsProgramPhase
/-- Retained data of one edge evaluation: vertex count, pin bits, labels. -/
abbrev CofacialPinsProgramPhase.Retained := (ℕ × List (Bool × Bool)) × List Bool
abbrev CofacialPinsProgramPhase.RetainedEncoding := prodBitEncoding (prodBitEncoding N LP) W
abbrev CofacialPinsProgramPhase.Graph := CofacialGraphData
abbrev GraphEncoding := cofacialGraphDataEncoding
abbrev CofacialPinsProgramPhase.CosetEncoding := prodBitEncoding W WW

/-- One fixed finite table for the edge term. -/
noncomputable def phaseEdgeTermProgram :
    Program (((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool)))
      Bool (prodBitEncoding (prodBitEncoding BB_cofacialPinsProgramPhase BB_cofacialPinsProgramPhase) (prodBitEncoding BB_cofacialPinsProgramPhase BB_cofacialPinsProgramPhase)) B_cofacialPinsProgramPhase :=
  ofFiniteDomain _ B_cofacialPinsProgramPhase fun input =>
    phaseEdgeTerm input.1.1 input.1.2 input.2.1 input.2.2

/-- The edge term of one edge, reading labels and pin bits from the retained
data. -/
noncomputable def CofacialPinsProgramPhase.edgeTermProgram :
    Program (Retained × (ℕ × ℕ)) Bool
      (prodBitEncoding RetainedEncoding (prodBitEncoding N N)) B_cofacialPinsProgramPhase := by
  let source := projectFirst RetainedEncoding (prodBitEncoding N N)
  let edge := projectSecond RetainedEncoding (prodBitEncoding N N)
  let count := (projectFirst N LP).comp ((projectFirst (prodBitEncoding N LP) W).comp source)
  let pins := (projectSecond N LP).comp ((projectFirst (prodBitEncoding N LP) W).comp source)
  let labels := (projectSecond (prodBitEncoding N LP) W).comp source
  let u := (projectFirst N N).comp edge
  let v := (projectSecond N N).comp edge
  let labelBit := fun (index : Program (Retained × (ℕ × ℕ)) ℕ
      (prodBitEncoding RetainedEncoding (prodBitEncoding N N)) N) =>
    (selectFramedListGetD B_cofacialPinsProgramPhase false).comp (index.fanout labels)
  let label := fun (vertex : Program (Retained × (ℕ × ℕ)) ℕ
      (prodBitEncoding RetainedEncoding (prodBitEncoding N N)) N) =>
    (labelBit vertex).fanout (labelBit (add.comp (count.fanout vertex)))
  let pin := fun (vertex : Program (Retained × (ℕ × ℕ)) ℕ
      (prodBitEncoding RetainedEncoding (prodBitEncoding N N)) N) =>
    (selectFramedListGetD BB_cofacialPinsProgramPhase (false, false)).comp (vertex.fanout pins)
  exact phaseEdgeTermProgram.comp
    (((label u).fanout (pin u)).fanout ((label v).fanout (pin v)))

@[simp] theorem CofacialPinsProgramPhase.edgeTermProgram_run (n : ℕ) (pinBits : List (Bool × Bool))
    (labels : List Bool) (e : ℕ × ℕ) :
    edgeTermProgram.run (((n, pinBits), labels), e) =
      phaseEdgeTerm (phaseLabel n labels e.1) (pinBits.getD e.1 (false, false))
        (phaseLabel n labels e.2) (pinBits.getD e.2 (false, false)) := by
  simp [edgeTermProgram, phaseEdgeTermProgram, phaseLabel,
    List.getD_eq_getElem?_getD]

/-- The phase at one label word, as a program on the graph data and the word. -/
noncomputable def cofacialPhaseAtProgram :
    Program (CofacialGraphData × List Bool) Bool
      (prodBitEncoding cofacialGraphDataEncoding (listBitEncoding boolBitEncoding))
      boolBitEncoding := by
  let graph := projectFirst GraphEncoding W
  let labels := projectSecond GraphEncoding W
  let count := (projectFirst N (prodBitEncoding LE_cofacialPinsProgramPhase LP)).comp graph
  let rest := (projectSecond N (prodBitEncoding LE_cofacialPinsProgramPhase LP)).comp graph
  let edges := (projectFirst LE_cofacialPinsProgramPhase LP).comp rest
  let pins := (projectSecond LE_cofacialPinsProgramPhase LP).comp rest
  let terms := (retainedWordRow edgeTermProgram).comp
    (((count.fanout pins).fanout labels).fanout edges)
  exact xorFramedListProgram.comp terms

@[simp] theorem cofacialPhaseAtProgram_run (n : ℕ) (edges : List (ℕ × ℕ))
    (pinBits : List (Bool × Bool)) (labels : List Bool) :
    cofacialPhaseAtProgram.run ((n, (edges, pinBits)), labels) =
      cofacialPhaseAt n edges pinBits labels := by
  simp [cofacialPhaseAtProgram, cofacialPhaseAt, List.foldl_map]

/-- The unary tag of one generator: `2` when the phase changes along it. -/
noncomputable def unaryTagProgram :
    Program ((Graph × List Bool) × List Bool) (Fin 4)
      (prodBitEncoding (prodBitEncoding GraphEncoding W) W) phase4BitEncoding := by
  let source := projectFirst (prodBitEncoding GraphEncoding W) W
  let generator := projectSecond (prodBitEncoding GraphEncoding W) W
  let graph := (projectFirst GraphEncoding W).comp source
  let offset := (projectSecond GraphEncoding W).comp source
  let moved := cofacialPhaseAtProgram.comp
    (graph.fanout (boolRowXorPaddedProgram.comp (offset.fanout generator)))
  let base := cofacialPhaseAtProgram.comp (graph.fanout offset)
  exact (ofFiniteDomain BB_cofacialPinsProgramPhase phase4BitEncoding fun bits : Bool × Bool =>
    if bits.1 ^^ bits.2 then (2 : Fin 4) else 0).comp (moved.fanout base)

@[simp] theorem unaryTagProgram_run (graph : Graph) (offset g : List Bool) :
    unaryTagProgram.run ((graph, offset), g) =
      if cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord offset g) ^^
          cofacialPhaseAt graph.1 graph.2.1 graph.2.2 offset
        then (2 : Fin 4) else 0 := by
  obtain ⟨n, edges, pins⟩ := graph
  simp [unaryTagProgram]

/-- One polar coefficient: the input is the graph data, the offset, a first
generator `g` and a second generator `h`. -/
noncomputable def polarCellProgram :
    Program (((Graph × List Bool) × List Bool) × List Bool) Bool
      (prodBitEncoding (prodBitEncoding (prodBitEncoding GraphEncoding W) W) W) B_cofacialPinsProgramPhase := by
  let source := projectFirst (prodBitEncoding (prodBitEncoding GraphEncoding W) W) W
  let second := projectSecond (prodBitEncoding (prodBitEncoding GraphEncoding W) W) W
  let inner := (projectFirst (prodBitEncoding GraphEncoding W) W).comp source
  let first := (projectSecond (prodBitEncoding GraphEncoding W) W).comp source
  let graph := (projectFirst GraphEncoding W).comp inner
  let offset := (projectSecond GraphEncoding W).comp inner
  let xorP := fun (a b : Program (((Graph × List Bool) × List Bool) × List Bool)
      (List Bool) (prodBitEncoding (prodBitEncoding (prodBitEncoding GraphEncoding W) W) W)
      W) => boolRowXorPaddedProgram.comp (a.fanout b)
  let phase := fun (word : Program (((Graph × List Bool) × List Bool) × List Bool)
      (List Bool) (prodBitEncoding (prodBitEncoding (prodBitEncoding GraphEncoding W) W) W)
      W) => cofacialPhaseAtProgram.comp (graph.fanout word)
  let xor4 : Program (((Bool × Bool) × Bool) × Bool) Bool
      (prodBitEncoding (prodBitEncoding BB_cofacialPinsProgramPhase B_cofacialPinsProgramPhase) B_cofacialPinsProgramPhase) B_cofacialPinsProgramPhase :=
    ofFiniteDomain _ B_cofacialPinsProgramPhase fun bits => bits.1.1.1 ^^ bits.1.1.2 ^^ bits.1.2 ^^ bits.2
  exact xor4.comp
    ((((phase (xorP (xorP offset first) second)).fanout
      (phase (xorP offset first))).fanout (phase (xorP offset second))).fanout
        (phase offset))

@[simp] theorem polarCellProgram_run (graph : Graph) (offset g h : List Bool) :
    polarCellProgram.run (((graph, offset), g), h) =
      (cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord (xorWord offset g) h) ^^
        cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord offset g) ^^
        cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord offset h) ^^
        cofacialPhaseAt graph.1 graph.2.1 graph.2.2 offset) := by
  obtain ⟨n, edges, pins⟩ := graph
  simp [polarCellProgram]

/-- One polar matrix row: the first generator is fixed and the row runs over
all generators. -/
noncomputable def polarRowProgram :
    Program (((Graph × List Bool) × List (List Bool)) × List Bool) (List Bool)
      (prodBitEncoding (prodBitEncoding (prodBitEncoding GraphEncoding W) WW) W) W := by
  let source := projectFirst (prodBitEncoding (prodBitEncoding GraphEncoding W) WW) W
  let first := projectSecond (prodBitEncoding (prodBitEncoding GraphEncoding W) WW) W
  let inner := (projectFirst (prodBitEncoding GraphEncoding W) WW).comp source
  let gens := (projectSecond (prodBitEncoding GraphEncoding W) WW).comp source
  exact (retainedWordRow polarCellProgram).comp ((inner.fanout first).fanout gens)

@[simp] theorem polarRowProgram_run (graph : Graph) (offset g : List Bool)
    (gens : List (List Bool)) :
    polarRowProgram.run (((graph, offset), gens), g) =
      gens.map fun h =>
        cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord (xorWord offset g) h) ^^
          cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord offset g) ^^
          cofacialPhaseAt graph.1 graph.2.1 graph.2.2 (xorWord offset h) ^^
          cofacialPhaseAt graph.1 graph.2.1 graph.2.2 offset := by
  simp only [polarRowProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, retainedWordRow_run, polarCellProgram_run]

/-- The phase table program: from the vertex count, the edges, the pin bits and
an affine family of label words, it prints the phase at the offset and the
full-phase packet (polar matrix, unary tags) of the phase on the generators. -/
noncomputable def cofacialPhaseTableProgram :
    Program (CofacialGraphData × (List Bool × List (List Bool)))
      (Bool × BooleanFullPhaseBranchInput)
      (prodBitEncoding cofacialGraphDataEncoding
        (prodBitEncoding (listBitEncoding boolBitEncoding)
          (listBitEncoding (listBitEncoding boolBitEncoding))))
      (prodBitEncoding boolBitEncoding booleanFullPhaseBranchInputEncoding) := by
  let graph := projectFirst GraphEncoding CosetEncoding
  let coset := projectSecond GraphEncoding CosetEncoding
  let offset := (projectFirst W WW).comp coset
  let gens := (projectSecond W WW).comp coset
  let base := graph.fanout offset
  let constant := cofacialPhaseAtProgram.comp base
  let tags := (retainedWordRow unaryTagProgram).comp (base.fanout gens)
  let polar := (retainedWordRow polarRowProgram).comp
    ((base.fanout gens).fanout gens)
  exact constant.fanout (polar.fanout tags)

/-- The phase table program computes the phase table. -/
@[simp] theorem cofacialPhaseTableProgram_run (n : ℕ) (edges : List (ℕ × ℕ))
    (pinBits : List (Bool × Bool)) (offset : List Bool) (gens : List (List Bool)) :
    cofacialPhaseTableProgram.run ((n, (edges, pinBits)), (offset, gens)) =
      cofacialPhaseTable n edges pinBits offset gens := by
  simp only [cofacialPhaseTableProgram, cofacialPhaseTable, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, retainedWordRow_run,
    polarRowProgram_run, unaryTagProgram_run,
    cofacialPhaseAtProgram_run]

/-- The phase table of the cofacial-pins evaluator is computable in polynomial
time, in the binary encoding of the vertex count and the framed encodings of the
edges, the pin bits, the offset and the generators. -/
theorem cofacialPhaseTable_polytime :
    PolytimeComputable
      (prodBitEncoding cofacialGraphDataEncoding
        (prodBitEncoding (listBitEncoding boolBitEncoding)
          (listBitEncoding (listBitEncoding boolBitEncoding))))
      (prodBitEncoding boolBitEncoding booleanFullPhaseBranchInputEncoding)
      (fun input : CofacialGraphData × (List Bool × List (List Bool)) =>
        cofacialPhaseTable input.1.1 input.1.2.1 input.1.2.2 input.2.1 input.2.2) := by
  have hrun : cofacialPhaseTableProgram.run = fun input : CofacialGraphData ×
      (List Bool × List (List Bool)) =>
      cofacialPhaseTable input.1.1 input.1.2.1 input.1.2.2 input.2.1 input.2.2 := by
    funext input
    obtain ⟨⟨n, edges, pins⟩, offset, gens⟩ := input
    exact cofacialPhaseTableProgram_run n edges pins offset gens
  exact hrun ▸ cofacialPhaseTableProgram.polytime

end SymPlGH.Paper.RealHadamard
