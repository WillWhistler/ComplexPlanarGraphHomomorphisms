module

public import SymPlGH.Problem.TwoSorted.TwoSortedIncidenceWriter
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot

/-!
# Residue activity and insertion parity in a split grid

Each public vertex, including an isolate, has one degree residue.
Fixed tables give its activity bit and one insertion bit per Ising
layer. The activity test takes a conjunction, and the insertion
parities take the XOR in each layer over both shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core (boolToF2 boolToF2_xor)

/-- Fixed residue data of a single shore. -/
structure ShoreInsertionTable (layers : ℕ) where
  period : ℕ
  period_pos : 0 < period
  active : Fin period → Bool
  insertion : Fin period → Fin layers → Bool

variable {layers : ℕ}

/-- The residue of a degree modulo the period of the table. -/
def ShoreInsertionTable.residue (table : ShoreInsertionTable layers) (degree : ℕ) :
    Fin table.period :=
  ⟨degree % table.period, Nat.mod_lt _ table.period_pos⟩

/-- Whether the residue of a degree is active. -/
def ShoreInsertionTable.activeAt (table : ShoreInsertionTable layers) (degree : ℕ) : Bool :=
  table.active (table.residue degree)

/-- The insertion bit of a degree on a layer. -/
def ShoreInsertionTable.insertionAt (table : ShoreInsertionTable layers) (degree : ℕ)
    (layer : Fin layers) : Bool :=
  table.insertion (table.residue degree) layer

/-- All vertex residues are active, with the literal degree zero tested
on any isolated vertex. -/
def SplitResiduesActive (left right : ShoreInsertionTable layers) (input : PlaneInput) : Prop :=
  (∀ v : Fin input.val.leftVertices, left.activeAt (input.val.leftDegree v) = true) ∧
    (∀ v : Fin input.val.rightVertices, right.activeAt (input.val.rightDegree v) = true)

/-- The insertion mask in left-then-right vertex order. -/
def splitInsertionSites (left right : ShoreInsertionTable layers)
    (input : PlaneInput) (layer : Fin layers) : List Bool :=
  (List.ofFn fun v : Fin input.val.leftVertices => left.insertionAt (input.val.leftDegree v) layer) ++
    (List.ofFn fun v : Fin input.val.rightVertices => right.insertionAt (input.val.rightDegree v) layer)

/-- Total insertion parity of one layer on the supplied graph. -/
def splitInsertionParity (left right : ShoreInsertionTable layers)
    (input : PlaneInput) (layer : Fin layers) : Bool :=
  (splitInsertionSites left right input layer).foldl Bool.xor false

private theorem boolToF2_foldl_xor (bits : List Bool) (initial : Bool) :
    boolToF2 (bits.foldl Bool.xor initial) =
      boolToF2 initial + (bits.map boolToF2).sum := by
  induction bits generalizing initial with
  | nil => simp
  | cons bit rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, boolToF2_xor, add_assoc]

abbrev N_splitInsertionParityProgram := natBitEncoding
abbrev B_splitInsertionParityProgram := boolBitEncoding
abbrev LB_splitInsertionParityProgram := listBitEncoding B_splitInsertionParityProgram
abbrev IncidenceRowBits := listBitEncoding N_splitInsertionParityProgram
abbrev IncidenceRowsBits := listBitEncoding IncidenceRowBits

def incidenceRowDegreeProgram : Program (List ℕ) ℕ IncidenceRowBits N_splitInsertionParityProgram :=
  unaryToBinary.comp (framedListLengthUnary N_splitInsertionParityProgram)

private theorem incidenceRowDegreeProgram_run :
    incidenceRowDegreeProgram.run = (List.length : List ℕ → ℕ) := by
  funext row
  simp [incidenceRowDegreeProgram]

/-- Read the two lists of degrees in the original shore orders. -/
def splitDegreeRowsProgram :
    Program PlaneInput (List ℕ × List ℕ) publicInputBits
      (prodBitEncoding (listBitEncoding N_splitInsertionParityProgram) (listBitEncoding N_splitInsertionParityProgram)) :=
  let rows := (projectSecond publicInputBits
    (prodBitEncoding IncidenceRowsBits IncidenceRowsBits)).comp incidenceGaugeRecordProgram
  let degrees := mapFramedList incidenceRowDegreeProgram
  (degrees.parallel degrees).comp rows

/-- The degree rows program lists the left and right degrees of the input. -/
@[simp] theorem splitDegreeRowsProgram_run (input : PlaneInput) :
    splitDegreeRowsProgram.run input =
      (List.ofFn input.val.leftDegree, List.ofFn input.val.rightDegree) := by
  change (input.val.leftIncidenceRows.map incidenceRowDegreeProgram.run,
    input.val.rightIncidenceRows.map incidenceRowDegreeProgram.run) = _
  rw [incidenceRowDegreeProgram_run, GraphCode.leftIncidenceRows_eq_ofFn,
    GraphCode.rightIncidenceRows_eq_ofFn]
  simp only [List.map_ofFn, Function.comp_def, List.length_replicate]

def degreeResidueProgram (table : ShoreInsertionTable layers) :
    Program ℕ (Fin table.period) N_splitInsertionParityProgram (finBitEncoding table.period) := by
  let quotient := naturalDivMod.comp ((Program.identity N_splitInsertionParityProgram).fanout (constant N_splitInsertionParityProgram N_splitInsertionParityProgram table.period))
  let remainder := (projectSecond N_splitInsertionParityProgram N_splitInsertionParityProgram).comp quotient
  exact Program.ofPolytime _ _ table.residue (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := remainder.polytime)
    · intro _; rfl
    · intro degree
      change N_splitInsertionParityProgram.encode (remainder.run degree) = N_splitInsertionParityProgram.encode (degree % table.period)
      simp [remainder, quotient])

@[simp] theorem degreeResidueProgram_run (table : ShoreInsertionTable layers)
    (degree : ℕ) : (degreeResidueProgram table).run degree = table.residue degree := rfl

abbrev ResidueRows (left right : ShoreInsertionTable layers) :=
  List (Fin left.period) × List (Fin right.period)

abbrev SplitInsertionParityProgram.ResidueRowsBits (left right : ShoreInsertionTable layers) :
    BitEncoding (ResidueRows left right) :=
  prodBitEncoding (listBitEncoding (finBitEncoding left.period))
    (listBitEncoding (finBitEncoding right.period))
open SplitInsertionParityProgram

/-- Read the exact degree residues for fixed tables on both shores. -/
def splitDegreeResidueRowsProgram (left right : ShoreInsertionTable layers) :
    Program PlaneInput (ResidueRows left right) publicInputBits (ResidueRowsBits left right) :=
  ((mapFramedList (degreeResidueProgram left)).parallel
    (mapFramedList (degreeResidueProgram right))).comp splitDegreeRowsProgram

/-- The residue rows program lists the residues of all degrees on both shores. -/
@[simp] theorem splitDegreeResidueRowsProgram_run (left right : ShoreInsertionTable layers)
    (input : PlaneInput) :
    (splitDegreeResidueRowsProgram left right).run input =
      (List.ofFn (fun v : Fin input.val.leftVertices => left.residue (input.val.leftDegree v)),
       List.ofFn (fun v : Fin input.val.rightVertices => right.residue (input.val.rightDegree v))) := by
  simp only [splitDegreeResidueRowsProgram, Program.comp_run, Program.parallel_run,
    splitDegreeRowsProgram_run, mapFramedList_run, degreeResidueProgram_run,
    List.map_ofFn, Function.comp_def]

def residueValuesProgram {A : Type} (left right : ShoreInsertionTable layers)
    (bits : BitEncoding A) (leftValue : Fin left.period → A) (rightValue : Fin right.period → A) :
    Program (ResidueRows left right) (List A × List A) (ResidueRowsBits left right)
      (prodBitEncoding (listBitEncoding bits) (listBitEncoding bits)) :=
  (mapFramedList (ofFiniteDomain (finBitEncoding left.period) bits leftValue)).parallel
    (mapFramedList (ofFiniteDomain (finBitEncoding right.period) bits rightValue))

@[simp] theorem residueValuesProgram_run {A : Type} (left right : ShoreInsertionTable layers)
    (bits : BitEncoding A) (leftValue : Fin left.period → A) (rightValue : Fin right.period → A)
    (rows : ResidueRows left right) :
    (residueValuesProgram left right bits leftValue rightValue).run rows =
      (rows.1.map leftValue, rows.2.map rightValue) := rfl

/-- Read any two fixed residue tables into rows in public shore order. -/
def splitResidueValuesProgram {A : Type} (left right : ShoreInsertionTable layers)
    (bits : BitEncoding A) (leftValue : Fin left.period → A) (rightValue : Fin right.period → A) :
    Program PlaneInput (List A × List A) publicInputBits
      (prodBitEncoding (listBitEncoding bits) (listBitEncoding bits)) :=
  (residueValuesProgram left right bits leftValue rightValue).comp
    (splitDegreeResidueRowsProgram left right)

/-- The residue values program reads the left and right residue values of the split sites. -/
@[simp] theorem splitResidueValuesProgram_run {A : Type} (left right : ShoreInsertionTable layers)
    (bits : BitEncoding A) (leftValue : Fin left.period → A) (rightValue : Fin right.period → A)
    (input : PlaneInput) :
    (splitResidueValuesProgram left right bits leftValue rightValue).run input =
      (List.ofFn (fun v : Fin input.val.leftVertices => leftValue (left.residue (input.val.leftDegree v))),
       List.ofFn (fun v : Fin input.val.rightVertices => rightValue (right.residue (input.val.rightDegree v)))) := by
  simp only [splitResidueValuesProgram, Program.comp_run, residueValuesProgram_run,
    splitDegreeResidueRowsProgram_run, List.map_ofFn, Function.comp_def]

/-- The physical activity test reads both shore tables. -/
def splitResiduesActiveProgram (left right : ShoreInsertionTable layers) :
    Program PlaneInput Bool publicInputBits B_splitInsertionParityProgram :=
  andBoolProgram.comp
    ((allBoolFramedListProgram.parallel allBoolFramedListProgram).comp
      (splitResidueValuesProgram left right B_splitInsertionParityProgram left.active right.active))

/-- The activity program accepts exactly when all residues are active. -/
@[simp] theorem splitResiduesActiveProgram_eq_true_iff
    (left right : ShoreInsertionTable layers) (input : PlaneInput) :
    (splitResiduesActiveProgram left right).run input = true ↔ SplitResiduesActive left right input := by
  simp only [splitResiduesActiveProgram, Program.comp_run, Program.parallel_run,
    andBoolProgram_run, splitResidueValuesProgram_run, Bool.and_eq_true,
    allBoolFramedListProgram_eq_true_iff, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, SplitResiduesActive,
    ShoreInsertionTable.activeAt]

def siteListForResiduesProgram (left right : ShoreInsertionTable layers)
    (layer : Fin layers) :
    Program (ResidueRows left right) (List Bool) (ResidueRowsBits left right) LB_splitInsertionParityProgram :=
  (appendFramedList B_splitInsertionParityProgram).comp
    (residueValuesProgram left right B_splitInsertionParityProgram (fun degree => left.insertion degree layer)
      (fun degree => right.insertion degree layer))

/-- Print the full insertion mask of a layer in the physical vertex order. -/
def splitSiteListProgram (left right : ShoreInsertionTable layers) (layer : Fin layers) :
    Program PlaneInput (List Bool) publicInputBits LB_splitInsertionParityProgram :=
  (siteListForResiduesProgram left right layer).comp (splitDegreeResidueRowsProgram left right)

/-- The site list program lists the split sites of a layer of the input. -/
@[simp] theorem splitSiteListProgram_run (left right : ShoreInsertionTable layers)
    (layer : Fin layers) (input : PlaneInput) :
    (splitSiteListProgram left right layer).run input = splitInsertionSites left right input layer := by
  simp only [splitSiteListProgram, siteListForResiduesProgram, Program.comp_run,
    splitDegreeResidueRowsProgram_run, residueValuesProgram_run, appendFramedList_run,
    List.map_ofFn, Function.comp_def, splitInsertionSites,
    ShoreInsertionTable.insertionAt]

def insertionParityForResiduesProgram (left right : ShoreInsertionTable layers)
    (layer : Fin layers) :
    Program (ResidueRows left right) Bool (ResidueRowsBits left right) B_splitInsertionParityProgram :=
  xorFramedListProgram.comp (siteListForResiduesProgram left right layer)

@[simp] theorem insertionParityForResiduesProgram_source_run
    (left right : ShoreInsertionTable layers) (input : PlaneInput) (layer : Fin layers) :
    (insertionParityForResiduesProgram left right layer).run
        ((splitDegreeResidueRowsProgram left right).run input) =
      splitInsertionParity left right input layer := by
  change xorFramedListProgram.run ((splitSiteListProgram left right layer).run input) = _
  rw [splitSiteListProgram_run, xorFramedListProgram_run]
  rfl

/-- The parity of one fixed layer. -/
def splitInsertionParityAtProgram (left right : ShoreInsertionTable layers)
    (layer : Fin layers) : Program PlaneInput Bool publicInputBits B_splitInsertionParityProgram :=
  (insertionParityForResiduesProgram left right layer).comp (splitDegreeResidueRowsProgram left right)

/-- Running `splitInsertionParityAtProgram` on `input` returns `splitInsertionParity left right
    input layer`. -/
@[simp] theorem splitInsertionParityAtProgram_run (left right : ShoreInsertionTable layers)
    (layer : Fin layers) (input : PlaneInput) :
    (splitInsertionParityAtProgram left right layer).run input =
      splitInsertionParity left right input layer := by
  simp only [splitInsertionParityAtProgram, Program.comp_run, insertionParityForResiduesProgram_source_run]

/-- Compute all layer parities in their fixed order. -/
def splitInsertionParityProgram (left right : ShoreInsertionTable layers) :
    Program PlaneInput (List Bool) publicInputBits LB_splitInsertionParityProgram :=
  (listFixedPrograms (ResidueRowsBits left right) B_splitInsertionParityProgram
    (List.ofFn (insertionParityForResiduesProgram left right))).comp
      (splitDegreeResidueRowsProgram left right)

/-- Running `splitInsertionParityProgram` on `input` returns `List.ofFn (splitInsertionParity left
    right input)`. -/
@[simp] theorem splitInsertionParityProgram_run (left right : ShoreInsertionTable layers)
    (input : PlaneInput) :
    (splitInsertionParityProgram left right).run input =
      List.ofFn (splitInsertionParity left right input) := by
  simp only [splitInsertionParityProgram, Program.comp_run, listFixedPrograms_run,
    List.map_ofFn, Function.comp_def, insertionParityForResiduesProgram_source_run]

end SymPlGH.TwoSorted
