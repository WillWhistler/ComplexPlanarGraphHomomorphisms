module

public import SymPlGH.Source.Numeric.NumericCheckerboardBigonUpdate
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveSelection
public import SymPlGH.Complexity.Structured.IndexRemovalTwo

/-!
# A checkerboard move in the original dart names

A move stores its four displayed darts in the order `d, e, mate d,
mate e`. Each edge is named by the smaller of its two original darts.
The primal and dual lists record the two path edges separately, so a
leaf contributes its attachment to the primal list and its bounded
disk edge to the dual list.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

abbrev N_numericCheckerboardScheduleEdits := natBitEncoding
abbrev NumericCheckerboardScheduleEdits.Row := listBitEncoding N_numericCheckerboardScheduleEdits
open NumericCheckerboardScheduleEdits
abbrev NumericCheckerboardScheduleEdits.Kind := finBitEncoding 3
abbrev NumericCheckerboardScheduleEdits.Map := numericCheckerboardMapBits
abbrev NumericCheckerboardScheduleEdits.Address := numericCheckerboardMoveAddressBits
abbrev NumericCheckerboardScheduleEdits.Edges := prodBitEncoding Row Row

/-- The tag and four original darts, then the two lists of original
primal and dual edge identifiers. -/
abbrev NumericCheckerboardEdit := (Fin 3 × List ℕ) × (List ℕ × List ℕ)

/-- The bit encoding of checkerboard edits: a move kind, a row and a list of edges. -/
abbrev numericCheckerboardEditBits : BitEncoding NumericCheckerboardEdit :=
  prodBitEncoding (prodBitEncoding Kind Row) Edges

abbrev NumericCheckerboardScheduleEdits.readNumber (word : List ℕ) (index : ℕ) := word[index]?.getD 0

/-- Read the two edges by their original endpoints and assign their
primal or dual roles from the selected kind. -/
def numericCheckerboardEdit (kind : Fin 3) (original_darts : List ℕ) : NumericCheckerboardEdit :=
  let first := min (readNumber original_darts 0) (readNumber original_darts 2)
  let second := min (readNumber original_darts 1) (readNumber original_darts 3)
  ((kind,original_darts),if kind = 0 then ([first,second],[])
    else if kind = 1 then ([],[first,second]) else ([first],[second]))

noncomputable def boolForKind (tag : Fin 3) :
    Program (Fin 3) Bool Kind boolBitEncoding :=
  ofFiniteDomain Kind boolBitEncoding (fun kind => decide (kind = tag))

@[simp] theorem boolForKind_run (tag kind : Fin 3) :
    (boolForKind tag).run kind = decide (kind = tag) := rfl

abbrev EditInput := prodBitEncoding Kind Row

noncomputable def readOriginalDart (index : ℕ) :
    Program (Fin 3 × List ℕ) ℕ EditInput N_numericCheckerboardScheduleEdits :=
  (selectFramedListGetD N_numericCheckerboardScheduleEdits 0).comp ((constant EditInput N_numericCheckerboardScheduleEdits index).fanout (projectSecond Kind Row))

@[simp] theorem readOriginalDart_run (kind : Fin 3) (word : List ℕ) (index : ℕ) :
    (readOriginalDart index).run (kind,word) = readNumber word index := by
  simp [readOriginalDart]

/-- Print one record from its retained tag and the displayed original
dart numbers. -/
noncomputable def numericCheckerboardEditProgram :
    Program (Fin 3 × List ℕ) NumericCheckerboardEdit EditInput numericCheckerboardEditBits := by
  let tag := projectFirst Kind Row
  let hasTwo := (boolForKind 0).comp tag
  let hasBigon := (boolForKind 1).comp tag
  let first := minNatural.comp ((readOriginalDart 0).fanout (readOriginalDart 2))
  let second := minNatural.comp ((readOriginalDart 1).fanout (readOriginalDart 3))
  let firstOnly := (singletonFramedList N_numericCheckerboardScheduleEdits).comp first
  let secondOnly := (singletonFramedList N_numericCheckerboardScheduleEdits).comp second
  let both := (consFramedList N_numericCheckerboardScheduleEdits).comp (first.fanout secondOnly)
  let empty := constant EditInput Row []
  let dt := both.fanout empty
  let bg := empty.fanout both
  let lf := firstOnly.fanout secondOnly
  let afterFirst := (selectByBool Edges).comp (hasBigon.fanout (bg.fanout lf))
  exact (Program.identity EditInput).fanout
    ((selectByBool Edges).comp (hasTwo.fanout (dt.fanout afterFirst)))

/-- Running `numericCheckerboardEditProgram` on `(kind,original_darts)` returns
    `numericCheckerboardEdit kind original_darts`. -/
@[simp] theorem numericCheckerboardEditProgram_run (kind : Fin 3) (original_darts : List ℕ) :
    numericCheckerboardEditProgram.run (kind,original_darts) = numericCheckerboardEdit kind original_darts := by
  simp [numericCheckerboardEditProgram,numericCheckerboardEdit]

/-- The four addresses removed by a move in the current numbering. A
bigon uses the face successor, and a vertex move the vertex successor. -/
def numericCheckerboardErased (map : NumericCheckerboardMap) (address : NumericCheckerboardMoveAddress) : List ℕ :=
  let view := if address.1 = 1 then (numericMapFaceTable map,map.2) else map
  numericDegreeTwoErased view address.2

/-- The same displayed roster writer covers all three kinds of move. -/
noncomputable def numericCheckerboardErasedProgram :
    Program (NumericCheckerboardMap × NumericCheckerboardMoveAddress) (List ℕ) (prodBitEncoding Map Address) Row := by
  let map := projectFirst Map Address
  let address := projectSecond Map Address
  let tag := (projectFirst Kind N_numericCheckerboardScheduleEdits).comp address
  let dart := (projectSecond Kind N_numericCheckerboardScheduleEdits).comp address
  let dual := numericCheckerboardDualProgram.comp map
  let isBigon := (boolForKind 1).comp tag
  let view := (selectByBool Map).comp (isBigon.fanout (dual.fanout map))
  exact numericDegreeTwoErasedProgram.comp (view.fanout dart)

/-- Running `numericCheckerboardErasedProgram` on `(map,address)` returns
    `numericCheckerboardErased map address`. -/
@[simp] theorem numericCheckerboardErasedProgram_run
    (map : NumericCheckerboardMap) (address : NumericCheckerboardMoveAddress) :
    numericCheckerboardErasedProgram.run (map,address) = numericCheckerboardErased map address := by
  simp [numericCheckerboardErasedProgram,numericCheckerboardErased]

/-- Each move erases four darts. -/
@[simp] theorem numericCheckerboardErased_length
    (map : NumericCheckerboardMap) (address : NumericCheckerboardMoveAddress) :
    (numericCheckerboardErased map address).length = 4 := rfl

end SymPlGH.Source
