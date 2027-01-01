module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorContours
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# The numbered pure-block face emitter

An original edge number addresses its unique black visit. The old
left sites precede the copied visits. The sleeve columns precede
the selected triangle and correcting square columns. Flags preserve
which physical arms use the grouped conjugate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted

/-- Original edge number, arrival vertex, and outgoing edge sign. -/
abbrev ReverseFaceVisitRow := ℕ × (ℕ × Bool)

abbrev N_reverseFaceEmitter := natBitEncoding
abbrev U_reverseFaceEmitter := unaryNatBitEncoding
abbrev B_reverseFaceEmitter := boolBitEncoding
abbrev ReverseFaceEmitter.V := prodBitEncoding N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)
open ReverseFaceEmitter
abbrev ReverseFaceEmitter.W := listBitEncoding V
abbrev ReverseFaceEmitter.F := listBitEncoding W
abbrev ReverseFaceEmitter.VV := prodBitEncoding V V
abbrev ReverseFaceEmitter.Pairs := listBitEncoding VV
private abbrev L := listBitEncoding N_reverseFaceEmitter

/-- Three literal copied visit IDs with the column's orientation bit. -/
abbrev ReverseFaceColumnRow := ℕ × (ℕ × (ℕ × Bool))

abbrev ReverseFaceEmitter.C := prodBitEncoding N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter))
abbrev ReverseFaceEmitter.CS := listBitEncoding C
abbrev ReverseFaceEmitter.Arms := listBitEncoding (prodBitEncoding (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) B_reverseFaceEmitter)

def ReverseFaceEmitter.firstVisit : Program (List ReverseFaceVisitRow) ReverseFaceVisitRow W V :=
  (selectFramedListGetD V (0,0,false)).comp
    ((constant W N_reverseFaceEmitter 0).fanout (Program.identity W))

def visitPairs : Program (List ReverseFaceVisitRow) (List (ReverseFaceVisitRow × ReverseFaceVisitRow)) W Pairs :=
  (zipFramedListsWithDefault V V (0,0,false)).comp
    ((dropLastFramedList V).fanout (dropFirstFramedList V))

@[simp] theorem visitPairs_run (row : List ReverseFaceVisitRow) :
    visitPairs.run row = row.zip row.tail := by
  simp only [visitPairs,Program.comp_run,Program.fanout_run,dropLastFramedList_run,dropFirstFramedList_run,
    List.drop_one]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq V V _ _ _ (by simp)]
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i hi hj
    simp only [List.getElem_zip,List.getElem_dropLast]

def repairsOfFace (row : List ReverseFaceVisitRow) : List ReverseFaceColumnRow :=
  ((row.zip row.tail).filter (fun p => p.1.2.2 == p.2.2.2)).map
    (fun p => ((row.headD (0,0,false)).1,p.2.1,p.2.1,!p.1.2.2))

def trianglesOfFace (row : List ReverseFaceVisitRow) : List ReverseFaceColumnRow :=
  (row.tail.zip row.tail.tail).map
    (fun p => ((row.headD (0,0,false)).1,p.1.1,p.2.1,p.1.2.2))

/-- The fan columns of a face row: its repair columns followed by its triangle columns. -/
def reverseFaceColumnsOfRow (row : List ReverseFaceVisitRow) : List ReverseFaceColumnRow :=
  repairsOfFace row ++ trianglesOfFace row

def repairNeeded : Program (ReverseFaceVisitRow × ReverseFaceVisitRow) Bool VV B_reverseFaceEmitter := by
  let sign := (projectSecond N_reverseFaceEmitter B_reverseFaceEmitter).comp (projectSecond N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter))
  exact (ofFiniteDomain (prodBitEncoding B_reverseFaceEmitter B_reverseFaceEmitter) B_reverseFaceEmitter (fun p : Bool × Bool => p.1 == p.2)).comp
    ((sign.comp (projectFirst V V)).fanout (sign.comp (projectSecond V V)))

def repairColumn : Program (ReverseFaceVisitRow × (ReverseFaceVisitRow × ReverseFaceVisitRow))
    ReverseFaceColumnRow (prodBitEncoding V VV) C := by
  let root := projectFirst V VV
  let pair := projectSecond V VV
  let num := projectFirst N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)
  let prev := (projectFirst V V).comp pair
  let next := (projectSecond V V).comp pair
  let atNext := num.comp next
  let sign := (ofFiniteDomain B_reverseFaceEmitter B_reverseFaceEmitter Bool.not).comp
    ((projectSecond N_reverseFaceEmitter B_reverseFaceEmitter).comp ((projectSecond N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)).comp prev))
  exact (num.comp root).fanout (atNext.fanout (atNext.fanout sign))

def triangleColumn : Program (ReverseFaceVisitRow × (ReverseFaceVisitRow × ReverseFaceVisitRow))
    ReverseFaceColumnRow (prodBitEncoding V VV) C := by
  let root := projectFirst V VV
  let pair := projectSecond V VV
  let num := projectFirst N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)
  let prev := (projectFirst V V).comp pair
  let next := (projectSecond V V).comp pair
  let sign := (projectSecond N_reverseFaceEmitter B_reverseFaceEmitter).comp ((projectSecond N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)).comp prev)
  exact (num.comp root).fanout ((num.comp prev).fanout ((num.comp next).fanout sign))

/-- The paid finite row rule. The head names the root on the given
ordered measured face, and all other entries keep their original visit IDs. -/
def reverseFaceColumnsOfRowProgram : Program (List ReverseFaceVisitRow) (List ReverseFaceColumnRow) W CS := by
  let repair := (retainedWordRow repairColumn).comp
    (firstVisit.fanout ((filterFramedList repairNeeded).comp visitPairs))
  let tri := (retainedWordRow triangleColumn).comp
    (firstVisit.fanout (visitPairs.comp (dropFirstFramedList V)))
  exact (appendFramedList C).comp (repair.fanout tri)

/-- Running `reverseFaceColumnsOfRowProgram` on `row` returns `reverseFaceColumnsOfRow row`. -/
@[simp] theorem reverseFaceColumnsOfRowProgram_run (row : List ReverseFaceVisitRow) :
    reverseFaceColumnsOfRowProgram.run row = reverseFaceColumnsOfRow row := by
  have need : repairNeeded.run = fun p => p.1.2.2 == p.2.2.2 := rfl
  simp only [reverseFaceColumnsOfRowProgram,reverseFaceColumnsOfRow,repairsOfFace,trianglesOfFace,
    Program.comp_run,Program.fanout_run,appendFramedList_run,retainedWordRow_run,filterFramedList_run,
    visitPairs_run,dropFirstFramedList_run,List.drop_one,need,firstVisit,selectFramedListGetD_run,
    Program.identity_run,constant_run,repairColumn,triangleColumn]
  cases row <;> rfl

def sleeveArms (n : ℕ) (v : ReverseFaceVisitRow) : List ((ℕ × ℕ) × Bool) :=
  [( (v.2.1,v.1),false),((n+v.1,v.1),true)]

def sleeveArmsProgram : Program (ℕ × ReverseFaceVisitRow) (List ((ℕ × ℕ) × Bool))
    (prodBitEncoding N_reverseFaceEmitter V) Arms := by
  let I := prodBitEncoding N_reverseFaceEmitter V
  let n := projectFirst N_reverseFaceEmitter V
  let v := projectSecond N_reverseFaceEmitter V
  let e := (projectFirst N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)).comp v
  let peak := (projectFirst N_reverseFaceEmitter B_reverseFaceEmitter).comp ((projectSecond N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)).comp v)
  let copied := add.comp (n.fanout e)
  let flag (left : Program (ℕ × ReverseFaceVisitRow) ℕ I N_reverseFaceEmitter) (b : Bool) :=
    (left.fanout e).fanout (constant I B_reverseFaceEmitter b)
  exact listFixedPrograms I (prodBitEncoding (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) B_reverseFaceEmitter)
    [flag peak false,flag copied true]

@[simp] theorem sleeveArmsProgram_run (n : ℕ) (v : ReverseFaceVisitRow) :
    sleeveArmsProgram.run (n,v) = sleeveArms n v := by
  simp [sleeveArmsProgram,sleeveArms]

def fanArms (n m c : ℕ) (star : ReverseFaceColumnRow) : List ((ℕ × ℕ) × Bool) :=
  [((n+star.1,m+c),star.2.2.2), ((n+star.2.1,m+c),!star.2.2.2), ((n+star.2.2.1,m+c),!star.2.2.2)]

def fanArmsProgram : Program ((ℕ × ℕ) × (ℕ × ReverseFaceColumnRow)) (List ((ℕ × ℕ) × Bool))
    (prodBitEncoding (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) (prodBitEncoding N_reverseFaceEmitter C)) Arms := by
  let Counts := prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter
  let Entry := prodBitEncoding N_reverseFaceEmitter C
  let I := prodBitEncoding Counts Entry
  let numbers := projectFirst Counts Entry
  let n := (projectFirst N_reverseFaceEmitter N_reverseFaceEmitter).comp numbers
  let m := (projectSecond N_reverseFaceEmitter N_reverseFaceEmitter).comp numbers
  let entry := projectSecond Counts Entry
  let index := (projectFirst N_reverseFaceEmitter C).comp entry
  let star := (projectSecond N_reverseFaceEmitter C).comp entry
  let tail := (projectSecond N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter))).comp star
  let last := (projectSecond N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)).comp tail
  let sign := (projectSecond N_reverseFaceEmitter B_reverseFaceEmitter).comp last
  let other := (ofFiniteDomain B_reverseFaceEmitter B_reverseFaceEmitter Bool.not).comp sign
  let centre := add.comp (m.fanout index)
  let arm (atVisit : Program ((ℕ × ℕ) × (ℕ × ReverseFaceColumnRow)) ℕ I N_reverseFaceEmitter)
      (bit : Program ((ℕ × ℕ) × (ℕ × ReverseFaceColumnRow)) Bool I B_reverseFaceEmitter) :=
    ((add.comp (n.fanout atVisit)).fanout centre).fanout bit
  exact listFixedPrograms I (prodBitEncoding (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) B_reverseFaceEmitter)
    [arm ((projectFirst N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter))).comp star) sign,
     arm ((projectFirst N_reverseFaceEmitter (prodBitEncoding N_reverseFaceEmitter B_reverseFaceEmitter)).comp tail) other,
     arm ((projectFirst N_reverseFaceEmitter B_reverseFaceEmitter).comp last) other]

@[simp] theorem fanArmsProgram_run (n m c : ℕ) (star : ReverseFaceColumnRow) :
    fanArmsProgram.run ((n,m),(c,star)) = fanArms n m c star := by
  simp [fanArmsProgram,fanArms]

/-- Unary old vertex and edge counts, and the complete signed face rows. -/
abbrev ReverseFaceEmitterInput := (ℕ × ℕ) × List (List ReverseFaceVisitRow)

/-- The bit encoding of the input of the face emitter. -/
abbrev reverseFaceEmitterInputBits := prodBitEncoding (prodBitEncoding U_reverseFaceEmitter U_reverseFaceEmitter) F

/-- Both shore counts, literal flagged edge row and the three unary payments
(visits, kept fan columns, conjugate fan arms). -/
abbrev ReverseFaceEmitterOutput := (ℕ × ℕ) ×
  (List ((ℕ × ℕ) × Bool) × (ℕ × (ℕ × ℕ)))

/-- The bit encoding of the output of the face emitter. -/
abbrev reverseFaceEmitterOutputBits := prodBitEncoding (prodBitEncoding U_reverseFaceEmitter U_reverseFaceEmitter)
  (prodBitEncoding Arms (prodBitEncoding U_reverseFaceEmitter (prodBitEncoding U_reverseFaceEmitter U_reverseFaceEmitter)))

/-- The fan columns of all faces of the emitter input. -/
def reverseFaceEmitterColumns (input : ReverseFaceEmitterInput) : List ReverseFaceColumnRow :=
  input.2.flatMap reverseFaceColumnsOfRow

/-- The fan arms of the emitter input, one numbered list per column with its flag. -/
def reverseFaceEmitterFanArms (input : ReverseFaceEmitterInput) : List ((ℕ × ℕ) × Bool) :=
  (reverseFaceEmitterColumns input).mapIdx (fun i c => fanArms input.1.1 input.1.2 i c) |>.flatten

/-- The output of the pure-block face emitter: the vertex counts, the fan arms and the columns. -/
def reverseFaceEmit (input : ReverseFaceEmitterInput) : ReverseFaceEmitterOutput :=
  let fan := reverseFaceEmitterFanArms input
  let columns := reverseFaceEmitterColumns input
  ((input.1.1 + input.1.2, input.1.2 + columns.length),
    ((input.2.flatten.flatMap (sleeveArms input.1.1)) ++ fan,
      (input.2.flatten.length, columns.length, (fan.filter Prod.snd).length)))

/-- The counts are paid by the supplied header and face words. Each
column's three arms are issued independently, including the two copies
of a correcting square's repeated endpoint. -/
def reverseFaceEmitterProgram :
    Program ReverseFaceEmitterInput ReverseFaceEmitterOutput reverseFaceEmitterInputBits reverseFaceEmitterOutputBits := by
  let Counts := prodBitEncoding U_reverseFaceEmitter U_reverseFaceEmitter
  let header := projectFirst Counts F
  let n := (projectFirst U_reverseFaceEmitter U_reverseFaceEmitter).comp header
  let m := (projectSecond U_reverseFaceEmitter U_reverseFaceEmitter).comp header
  let faces := projectSecond Counts F
  let visits := (flattenFramedList V).comp faces
  let columns := ((flattenFramedList C).comp (mapFramedList reverseFaceColumnsOfRowProgram)).comp faces
  let armBits := prodBitEncoding (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) B_reverseFaceEmitter
  let sleeve := (flattenFramedList armBits).comp
    ((retainedWordRow sleeveArmsProgram).comp ((unaryToBinary.comp n).fanout visits))
  let fan := (flattenFramedList armBits).comp ((retainedWordRow fanArmsProgram).comp
    (((unaryToBinary.comp n).fanout (unaryToBinary.comp m)).fanout ((enumerateFramedList C).comp columns)))
  let arms := (appendFramedList armBits).comp (sleeve.fanout fan)
  let numColumns := (framedListLengthUnary C).comp columns
  let numVisits := (framedListLengthUnary V).comp visits
  let conjugate := (framedListLengthUnary armBits).comp
    ((filterFramedList (projectSecond (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) B_reverseFaceEmitter)).comp fan)
  let left := addUnary.comp (n.fanout m)
  let right := addUnary.comp (m.fanout numColumns)
  exact (left.fanout right).fanout (arms.fanout (numVisits.fanout (numColumns.fanout conjugate)))

/-- The emitter program computes the reverse face emission. -/
@[simp] theorem reverseFaceEmitterProgram_run (input : ReverseFaceEmitterInput) :
    reverseFaceEmitterProgram.run input = reverseFaceEmit input := by
  have fanRead (indices : ℕ × ℕ) (i : ℕ) (v : ReverseFaceColumnRow) :
      fanArmsProgram.run (indices,(i,v)) = fanArms indices.1 indices.2 i v := fanArmsProgram_run ..
  have cols : reverseFaceColumnsOfRowProgram.run = reverseFaceColumnsOfRow :=
    funext reverseFaceColumnsOfRowProgram_run
  have count : addUnary.run input.1 = input.1.1 + input.1.2 := rfl
  have mark : (projectSecond (prodBitEncoding N_reverseFaceEmitter N_reverseFaceEmitter) B_reverseFaceEmitter).run =
      (Prod.snd : (ℕ × ℕ) × Bool → Bool) := rfl
  simp only [reverseFaceEmitterProgram,reverseFaceEmit,reverseFaceEmitterColumns,reverseFaceEmitterFanArms,
    Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,flattenFramedList_run,
    mapFramedList_run,cols,retainedWordRow_run,appendFramedList_run,
    enumerateFramedList_run,List.mapIdx_eq_ofFn,List.map_ofFn,Function.comp_def,fanRead,
    unaryToBinary_run,sleeveArmsProgram_run,framedListLengthUnary_run,filterFramedList_run,mark,count,addUnary_run]
  rw [List.flatMap_def,List.flatMap_def]

end SymPlGH.ProjectingSpider
