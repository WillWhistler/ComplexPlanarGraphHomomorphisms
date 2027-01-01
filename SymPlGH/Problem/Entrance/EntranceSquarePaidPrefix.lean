module

public import SymPlGH.Problem.Initial.InitialSquareVacuumNumbers
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Retain the original sites and append the square's paid sources

The owner, its two bank sources and their selected labels enter
through one paid row. The owner stays at its original index.
The attached left and right sources follow the original prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} (P : Presentation l r)

/-- Retained physical coupon and its associated original bank sources. -/
abbrev EntrancePaidOwnerRow := PaidEntranceTemplate P × FoldedOwnerVacuumRow

/-- Original owner site, completed square, left and right paid
sources, and the right and left bank numerals used by those sources. -/
abbrev EntrancePaidSquareRow :=
  ℕ × (PaidEntranceTemplate P × ((PaidEntranceTemplate P × PaidEntranceTemplate P) × (ℕ × ℕ)))

abbrev N_entranceSquarePaidPrefix := natBitEncoding
private abbrev U := unaryNatBitEncoding
abbrev EntranceSquarePaidPrefix.Numbers := prodBitEncoding N_entranceSquarePaidPrefix N_entranceSquarePaidPrefix
open EntranceSquarePaidPrefix
private abbrev Counts := prodBitEncoding U U
abbrev Mark_entranceSquarePaidPrefix := foldedOwnerVacuumRowBits
abbrev EntranceSquarePaidPrefix.Paid := paidEntranceTemplateBits P
abbrev OwnerBits_entranceSquarePaidPrefix := prodBitEncoding (Paid P) Mark_entranceSquarePaidPrefix
abbrev EntranceSquarePaidPrefix.Sources := prodBitEncoding (Paid P) (Paid P)
abbrev Attached := prodBitEncoding (Sources P) Numbers
abbrev EntranceSquarePaidPrefix.Complete := prodBitEncoding (Paid P) (Attached P)
abbrev SquareBits := prodBitEncoding N_entranceSquarePaidPrefix (Complete P)
abbrev EntranceSquarePaidPrefix.Old := listBitEncoding (OwnerBits_entranceSquarePaidPrefix P)
abbrev EntranceSquarePaidPrefix.Squares := listBitEncoding (SquareBits P)
abbrev Positions_entranceSquarePaidPrefix := listBitEncoding N_entranceSquarePaidPrefix

/-- The bit encoding of `EntrancePaidOwnerRow P`. -/
abbrev entrancePaidOwnerRowBits : BitEncoding (EntrancePaidOwnerRow P) := OwnerBits_entranceSquarePaidPrefix P

/-- The bit encoding of `EntrancePaidSquareRow P`. -/
abbrev entrancePaidSquareRowBits : BitEncoding (EntrancePaidSquareRow P) := SquareBits P

/-- The owner row of a paid square. -/
def paidSquareOwnerRow (oldCount rank : ℕ) (square : EntrancePaidSquareRow P) : EntrancePaidOwnerRow P :=
  (square.2.1,
    (some (oldCount+2*rank+1,square.2.2.2.1),some (oldCount+2*rank,square.2.2.2.2)))

def paidSquareOwnerRowProgram :
    Program (EntrancePaidSquareRow P × (ℕ × ℕ)) (EntrancePaidOwnerRow P)
      (prodBitEncoding (SquareBits P) Numbers) (OwnerBits_entranceSquarePaidPrefix P) := by
  let input := prodBitEncoding (SquareBits P) Numbers
  let square := (projectSecond N_entranceSquarePaidPrefix (Complete P)).comp (projectFirst (SquareBits P) Numbers)
  let owner := (projectFirst (Paid P) (Attached P)).comp square
  let bank := (projectSecond (Sources P) Numbers).comp ((projectSecond (Paid P) (Attached P)).comp square)
  let size := projectSecond (SquareBits P) Numbers
  let base := (projectFirst N_entranceSquarePaidPrefix N_entranceSquarePaidPrefix).comp size
  let rank := (projectSecond N_entranceSquarePaidPrefix N_entranceSquarePaidPrefix).comp size
  let left := add.comp (base.fanout (multiplication.comp ((constant input N_entranceSquarePaidPrefix 2).fanout rank)))
  let right := add.comp (left.fanout (constant input N_entranceSquarePaidPrefix 1))
  let named := optionSome Numbers
  let sources := (named.comp (right.fanout ((projectFirst N_entranceSquarePaidPrefix N_entranceSquarePaidPrefix).comp bank))).fanout
    (named.comp (left.fanout ((projectSecond N_entranceSquarePaidPrefix N_entranceSquarePaidPrefix).comp bank)))
  exact owner.fanout sources

private theorem paidSquareOwnerRowProgram_run (square : EntrancePaidSquareRow P) (oldCount rank : ℕ) :
    (paidSquareOwnerRowProgram P).run (square,oldCount,rank) = paidSquareOwnerRow P oldCount rank square := by
  simp only [paidSquareOwnerRowProgram,paidSquareOwnerRow,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,optionSome_run,constant_run,add_run,multiplication_run]

abbrev EntranceSquarePaidPrefix.Census := prodBitEncoding (Squares P) (prodBitEncoding Positions_entranceSquarePaidPrefix N_entranceSquarePaidPrefix)
abbrev Indexed_entranceSquarePaidPrefix := prodBitEncoding N_entranceSquarePaidPrefix (OwnerBits_entranceSquarePaidPrefix P)
abbrev Lookup_entranceSquarePaidPrefix := prodBitEncoding (Census P) (Indexed_entranceSquarePaidPrefix P)

def retainedSquareOwnerProgram (fallback : PaidEntranceTemplate P) :
    Program ((List (EntrancePaidSquareRow P) × (List ℕ × ℕ)) × (ℕ × EntrancePaidOwnerRow P))
      (EntrancePaidOwnerRow P) (Lookup_entranceSquarePaidPrefix P) (OwnerBits_entranceSquarePaidPrefix P) := by
  let old := projectSecond (Census P) (Indexed_entranceSquarePaidPrefix P)
  let census := projectFirst (Census P) (Indexed_entranceSquarePaidPrefix P)
  let squares := (projectFirst (Squares P) (prodBitEncoding Positions_entranceSquarePaidPrefix N_entranceSquarePaidPrefix)).comp census
  let header := (projectSecond (Squares P) (prodBitEncoding Positions_entranceSquarePaidPrefix N_entranceSquarePaidPrefix)).comp census
  let sites := (projectFirst Positions_entranceSquarePaidPrefix N_entranceSquarePaidPrefix).comp header
  let n := (projectSecond Positions_entranceSquarePaidPrefix N_entranceSquarePaidPrefix).comp header
  let original := (projectFirst N_entranceSquarePaidPrefix (OwnerBits_entranceSquarePaidPrefix P)).comp old
  let order := (firstIndexFramedList N_entranceSquarePaidPrefix).comp (original.fanout sites)
  let lookup := (selectOptionalFramedList (SquareBits P)).comp (order.fanout squares)
  let fallbackSquare : EntrancePaidSquareRow P := (0,fallback,(fallback,fallback),0,0)
  let fresh := (mapOptionWithRetained (paidSquareOwnerRowProgram P) fallbackSquare).comp
    (lookup.fanout (n.fanout order))
  let result := (mapOptionProgram (projectSecond (SquareBits P) (OwnerBits_entranceSquarePaidPrefix P))
      (fallbackSquare, (fallback, none, none))).comp fresh
  let defaultRow := (projectSecond N_entranceSquarePaidPrefix (OwnerBits_entranceSquarePaidPrefix P)).comp old
  let present := (optionIsSome (OwnerBits_entranceSquarePaidPrefix P)).comp result
  let selected := (optionGetD (OwnerBits_entranceSquarePaidPrefix P) (fallback,none,none)).comp result
  exact (selectByBool (OwnerBits_entranceSquarePaidPrefix P)).comp (present.fanout (selected.fanout defaultRow))

attribute [local irreducible] paidSquareOwnerRowProgram firstIndexFramedList

private theorem retainedSquareOwnerProgram_run (fallback : PaidEntranceTemplate P)
    (squares : List (EntrancePaidSquareRow P)) (sites : List ℕ) (n i : ℕ) (old : EntrancePaidOwnerRow P) :
    let atSquare := sites.idxOf i
    (retainedSquareOwnerProgram P fallback).run ((squares,sites,n),i,old) =
      (squares[atSquare]?.map (paidSquareOwnerRow P n atSquare)).getD old := by
  intro rank
  simp only [retainedSquareOwnerProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    selectOptionalFramedList_run,firstIndexFramedList_run,mapOptionWithRetained_run,mapOptionProgram_run,
    optionIsSome_run,optionGetD_run,selectByBool_run,Option.map_map,Function.comp_def,paidSquareOwnerRowProgram_run]
  cases squares[rank]? <;> rfl

def squareSourceRows (square : EntrancePaidSquareRow P) : List (EntrancePaidOwnerRow P) :=
  [(square.2.2.1.1,none,none),(square.2.2.1.2,none,none)]

def squareSourceRowsProgram :
    Program (EntrancePaidSquareRow P) (List (EntrancePaidOwnerRow P)) (SquareBits P) (Old P) := by
  let parts := (projectFirst (Sources P) Numbers).comp
    ((projectSecond (Paid P) (Attached P)).comp (projectSecond N_entranceSquarePaidPrefix (Complete P)))
  let vacant := constant (SquareBits P) Mark_entranceSquarePaidPrefix (none,none)
  exact listFixedPrograms (SquareBits P) (OwnerBits_entranceSquarePaidPrefix P)
    [((projectFirst (Paid P) (Paid P)).comp parts).fanout vacant,
      ((projectSecond (Paid P) (Paid P)).comp parts).fanout vacant]

/-- Write both banks in the same order as the fixed original square
rows, preserving every original vertex index. -/
def entrancePaidSquarePrefixProgram (fallback : PaidEntranceTemplate P) :
    Program (List (EntrancePaidOwnerRow P) × List (EntrancePaidSquareRow P)) (List (EntrancePaidOwnerRow P))
      (prodBitEncoding (Old P) (Squares P)) (Old P) := by
  let old := projectFirst (Old P) (Squares P)
  let squares := projectSecond (Old P) (Squares P)
  let size := (lengthFramedList (OwnerBits_entranceSquarePaidPrefix P)).comp old
  let sites := (mapFramedList (projectFirst N_entranceSquarePaidPrefix (Complete P))).comp squares
  let context := squares.fanout (sites.fanout size)
  let updated := (indexedRetainedWordRow (retainedSquareOwnerProgram P fallback)).comp (context.fanout old)
  let new := (flattenFramedList (OwnerBits_entranceSquarePaidPrefix P)).comp ((mapFramedList (squareSourceRowsProgram P)).comp squares)
  exact (appendFramedList (OwnerBits_entranceSquarePaidPrefix P)).comp (updated.fanout new)

/-- The paid square prefix replaces each old row `i` that is the source of a square by that
    square's paid owner row, keeps the other old rows, and appends the source rows of all squares. -/
theorem entrancePaidSquarePrefixProgram_run (fallback : PaidEntranceTemplate P)
    (old : List (EntrancePaidOwnerRow P)) (squares : List (EntrancePaidSquareRow P)) :
    (entrancePaidSquarePrefixProgram P fallback).run (old,squares) =
      (old.mapIdx fun i row =>
        let rank := (squares.map Prod.fst).idxOf i
        (squares[rank]?.map (paidSquareOwnerRow P old.length rank)).getD row) ++
      squares.flatMap (squareSourceRows P) := by
  simp only [entrancePaidSquarePrefixProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    lengthFramedList_run,mapFramedList_run,indexedRetainedWordRow_run,retainedSquareOwnerProgram_run,
    appendFramedList_run,flattenFramedList_run,List.flatMap_def]
  rfl

/-- The paid square prefix has length the number of old rows plus twice the number of squares. -/
theorem entrancePaidSquarePrefixProgram_length (fallback : PaidEntranceTemplate P)
    (old : List (EntrancePaidOwnerRow P)) (squares : List (EntrancePaidSquareRow P)) :
    ((entrancePaidSquarePrefixProgram P fallback).run (old,squares)).length = old.length+squares.length*2 := by
  rw [entrancePaidSquarePrefixProgram_run,List.length_append,List.length_mapIdx]
  congr 1
  induction squares with
  | nil => rfl
  | cons square tail prior =>
    simp only [List.flatMap_cons,squareSourceRows,List.cons_append,List.nil_append,List.length_cons,Nat.add_mul,one_mul]
    rw [prior]

/-- The completed square occupies the precise old address named in
its selected row. The rank is read in the original square order. -/
theorem entrancePaidSquarePrefixProgram_atSquare (fallback : PaidEntranceTemplate P)
    (old : List (EntrancePaidOwnerRow P)) (squares : List (EntrancePaidSquareRow P))
    (i : Fin squares.length) (inside : (squares.get i).1 < old.length)
    (unique : (squares.map Prod.fst).Nodup) :
    ((entrancePaidSquarePrefixProgram P fallback).run (old,squares))[(squares.get i).1]? =
      some (paidSquareOwnerRow P old.length i.val (squares.get i)) := by
  have rank : (squares.map Prod.fst).idxOf (squares.get i).1 = i.val := by
    have atIndex := unique.idxOf_getElem i.val (by simpa only [List.length_map] using i.isLt)
    rw [List.getElem_map] at atIndex
    exact atIndex
  rw [entrancePaidSquarePrefixProgram_run,List.getElem?_append_left (by simpa only [List.length_mapIdx] using inside),
    List.getElem?_eq_getElem (by simpa only [List.length_mapIdx] using inside),List.getElem_mapIdx,rank]
  dsimp only
  rw [List.getElem?_eq_getElem i.isLt,Option.map_some,Option.getD_some]
  rfl

private theorem squareSourceRows_at (squares : List (EntrancePaidSquareRow P))
    (i : Fin squares.length) (right : Bool) :
    (squares.flatMap (squareSourceRows P))[2*i.val+(if right then 1 else 0)]? =
      some ((if right then (squares.get i).2.2.1.2 else (squares.get i).2.2.1.1),none,none) := by
  induction squares with
  | nil => exact Fin.elim0 i
  | cons square tail previous =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases right <;> rfl
    · have position : 2*(j.val+1)+(if right then 1 else 0) = 2*j.val+(if right then 1 else 0)+2 := by omega
      change (squareSourceRows P square ++ tail.flatMap (squareSourceRows P))[2*(j.val+1)+(if right then 1 else 0)]? = _
      rw [position,List.getElem?_append_right (by simp [squareSourceRows])]
      simpa only [squareSourceRows,List.length_cons,List.length_nil,Nat.add_sub_cancel,
        List.get_eq_getElem,Fin.val_succ,List.getElem_cons_succ] using previous j

/-- Both appended bank rows supply the actual paid sources named by
the retained owner and have no vacuum slots of their own. -/
theorem entrancePaidSquarePrefixProgram_atSource (fallback : PaidEntranceTemplate P)
    (old : List (EntrancePaidOwnerRow P)) (squares : List (EntrancePaidSquareRow P))
    (i : Fin squares.length) (right : Bool) :
    ((entrancePaidSquarePrefixProgram P fallback).run (old,squares))[old.length+2*i.val+(if right then 1 else 0)]? =
      some ((if right then (squares.get i).2.2.1.2 else (squares.get i).2.2.1.1),none,none) := by
  rw [entrancePaidSquarePrefixProgram_run,List.getElem?_append_right (by simp only [List.length_mapIdx]; omega),
     List.length_mapIdx,show old.length+2*i.val+(if right then 1 else 0)-old.length =
       2*i.val+(if right then 1 else 0) by omega]
  exact squareSourceRows_at P squares i right

end SymPlGH.TwoSorted.NativeSourceOneRoster
