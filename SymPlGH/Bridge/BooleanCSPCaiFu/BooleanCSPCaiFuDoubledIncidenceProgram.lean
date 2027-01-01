module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubledIncidence
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Standard TM2 writer for the doubled incidence word

For each ordered port the machine emits its original index and that
index shifted by the edge count. The fixed shore chooses the order
within this pair. The typed graph proof is erased from the word.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiFuDoubledIncidence

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

abbrev BooleanCSPCaiFuDoubledIncidenceProgram.N := natBitEncoding
open BooleanCSPCaiFuDoubledIncidenceProgram
abbrev BooleanCSPCaiFuDoubledIncidenceProgram.L := listBitEncoding N
abbrev BooleanCSPCaiFuDoubledIncidenceProgram.rows := listBitEncoding numericRowBitEncoding

/-- Double one ordered physical row while carrying its original label. -/
def doubledLabelledRow {e : ℕ} (side : Bool) (original : Row e) : Row (e+e) :=
  ⟨original.label,ports side original.ports⟩

/-- The doubled graph keeps the separate labels and arities of a
mixed-width source roster. -/
def doubledLabelledRawCode (original : RawCode) : RawCode :=
  ⟨original.edgeCount+original.edgeCount,
    original.left.map (doubledLabelledRow false),original.right.map (doubledLabelledRow true)⟩

def doubledCode (keepLabels : Bool) (original : RawCode) : RawCode :=
  if keepLabels then doubledLabelledRawCode original else doubledRawCode original

def numericPair (side : Bool) (offset edge : ℕ) : List ℕ :=
  if side then [offset + edge, edge] else [edge, offset + edge]

def BooleanCSPCaiFuDoubledIncidenceProgram.pairProgram (side : Bool) : Program (ℕ × ℕ) (List ℕ) (prodBitEncoding N N) L := by
  let low := (singletonFramedList N).comp (projectSecond N N)
  let high := (singletonFramedList N).comp add
  let pair := if side then high.fanout low else low.fanout high
  exact ((appendFramedList N).comp pair).transport
    (fun input => numericPair side input.1 input.2) (by
      rintro ⟨offset, edge⟩
      cases side <;> simp [pair, low, high, numericPair])

def BooleanCSPCaiFuDoubledIncidenceProgram.portsProgram (side : Bool) :
    Program (ℕ × List ℕ) (List ℕ) (prodBitEncoding N L) L :=
  ((flattenFramedList N).comp (retainedWordRow (pairProgram side))).transport
    (fun input => input.2.flatMap (numericPair side input.1)) (by
      rintro ⟨offset, ports⟩
      simp [pairProgram, List.flatMap_def])

def BooleanCSPCaiFuDoubledIncidenceProgram.numericRow (keepLabels side : Bool) (offset : ℕ) (row : NumericRow) : NumericRow :=
  (if keepLabels then row.1 else 0,row.2.flatMap (numericPair side offset))

def BooleanCSPCaiFuDoubledIncidenceProgram.rowProgram (keepLabels side : Bool) :
    Program (ℕ × NumericRow) NumericRow (prodBitEncoding N numericRowBitEncoding) numericRowBitEncoding := by
  let getOffset := projectFirst N numericRowBitEncoding
  let getPorts := (projectSecond N L).comp (projectSecond N numericRowBitEncoding)
  let ports := (portsProgram side).comp (getOffset.fanout getPorts)
  let getRow := projectSecond N numericRowBitEncoding
  let label := if keepLabels then (projectFirst N L).comp getRow else constant _ N 0
  exact (label.fanout ports).transport
    (fun input => numericRow keepLabels side input.1 input.2) (by
      intro input
      cases keepLabels <;> simp [label,getRow,ports,getOffset,getPorts,portsProgram,numericRow])

theorem BooleanCSPCaiFuDoubledIncidenceProgram.rowProgram_run (keepLabels side : Bool) (input : ℕ × NumericRow) :
    (rowProgram keepLabels side).run input = numericRow keepLabels side input.1 input.2 := rfl

def codeSideProgram (keepLabels side : Bool) :
    Program NumericCode (List NumericRow) numericCodeBitEncoding rows :=
  (retainedWordRow (rowProgram keepLabels side)).comp
    (numericCountProgram.fanout (numericSideProgram side))

def BooleanCSPCaiFuDoubledIncidenceProgram.numericCode (keepLabels : Bool) (code : NumericCode) : NumericCode :=
  (code.1+code.1,(code.2.1.map (numericRow keepLabels false code.1),
    code.2.2.map (numericRow keepLabels true code.1)))

def numericProgram (keepLabels : Bool) :
    Program NumericCode NumericCode numericCodeBitEncoding numericCodeBitEncoding := by
  let count := add.comp (numericCountProgram.fanout numericCountProgram)
  let word := (codeSideProgram keepLabels false).fanout (codeSideProgram keepLabels true)
  exact (count.fanout word).transport (numericCode keepLabels) (by
    intro code
    simp [count,word,codeSideProgram,rowProgram_run,numericCode,numericCountProgram,numericSideProgram])

private theorem ports_toNumeric {e : ℕ} (side : Bool) (original : List (Fin e)) :
    (ports side original).map Fin.val = (original.map Fin.val).flatMap (numericPair side e) := by
  induction original with
  | nil => rfl
  | cons edge rest ih =>
    change ([firstPort side edge, secondPort side edge] ++ ports side rest).map Fin.val =
      numericPair side e edge.val ++ (rest.map Fin.val).flatMap (numericPair side e)
    rw [List.map_append, ih]
    cases side <;> simp [firstPort, secondPort, numericPair, Nat.add_comm]

private theorem row_toNumeric {e : ℕ} (side : Bool) (row : Row e) :
    (doubledRow side row).toNumeric = numericRow false side e row.toNumeric :=
  congrArg (fun ports : List ℕ => ((0 : ℕ),ports)) (ports_toNumeric side row.ports)

private theorem labelledRow_toNumeric {e : ℕ} (side : Bool) (row : Row e) :
    (doubledLabelledRow side row).toNumeric = numericRow true side e row.toNumeric :=
  congrArg (fun ports : List ℕ => (row.label,ports)) (ports_toNumeric side row.ports)

theorem code_toNumeric (keepLabels : Bool) (code : RawCode) :
    (doubledCode keepLabels code).toNumeric = numericCode keepLabels code.toNumeric := by
  cases keepLabels <;>
    simp [doubledCode,doubledRawCode,doubledLabelledRawCode,RawCode.toNumeric,numericCode,
      List.map_map,Function.comp_def,row_toNumeric,labelledRow_toNumeric]

def doubledCodeProgram (keepLabels : Bool) :
    Program RawCode RawCode rawCodeBitEncoding rawCodeBitEncoding where
  run := doubledCode keepLabels
  outputSize := PolynomialOutputSize.transport_encoding RawCode.toNumeric (doubledCode keepLabels)
    rawCode_toNumeric_encode (fun code => (congrArg numericCodeBitEncoding.encode
      (code_toNumeric keepLabels code).symm).trans (rawCode_toNumeric_encode _))
    (numericProgram keepLabels).outputSize
  polytime := PolytimeComputable.transport_encoding RawCode.toNumeric (doubledCode keepLabels)
    rawCode_toNumeric_encode (fun code => (congrArg numericCodeBitEncoding.encode
      (code_toNumeric keepLabels code).symm).trans (rawCode_toNumeric_encode _))
    (numericProgram keepLabels).polytime

/-- Polynomial-time writing of the complete dependent raw code. -/
def doubledRawCodeProgram : Program RawCode RawCode rawCodeBitEncoding rawCodeBitEncoding :=
  doubledCodeProgram false

/-- Polynomial-time writing of the doubled code with original
finite-roster labels in their input order. -/
def doubledLabelledRawCodeProgram : Program RawCode RawCode rawCodeBitEncoding rawCodeBitEncoding :=
  doubledCodeProgram true

/-- The doubling program computes the doubled labelled raw code. -/
@[simp] theorem doubledLabelledRawCodeProgram_run (code : RawCode) :
    doubledLabelledRawCodeProgram.run code = doubledLabelledRawCode code := rfl

end

end SymPlGH.Bridge.CaiFuDoubledIncidence
