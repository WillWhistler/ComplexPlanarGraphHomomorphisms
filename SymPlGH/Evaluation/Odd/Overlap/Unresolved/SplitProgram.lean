module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SplitOverlap
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.InversionSign
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledRawProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# The split of an overlap input as list programs

See Section 15.

For fixed classes `lab` of the site types and `cls` of the spinors, the two parts `splitRawQ`,
`splitRawP` of a raw pair (`SplitOverlap.lean`), the entries of the sign of the two reorderings and
the test for a block of a spinor from a fixed list are computed by list programs:
`splitRawQProgram`, `splitRawPProgram`, `splitLettersProgram`, `anyBlockProgram`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity.Structured
open Doubling (blockBits)

abbrev SplitProgram.NB := natBitEncoding
open SplitProgram
abbrev SplitProgram.NL := listBitEncoding natBitEncoding
abbrev SplitProgram.BoB := boolBitEncoding

section Generic

variable {α : Type} (e : BitEncoding α)

/-- The indices of the entries satisfying a predicate. -/
def selIdxProgram (pred : Program α Bool e BoB) : Program (List α) (List ℕ) (listBitEncoding e) NL :=
  (mapFramedList (projectFirst NB e)).comp
    ((filterFramedList (pred.comp (projectSecond NB e))).comp (enumerateFramedList e))

/-- The selection program returns the selected positions. -/
theorem selIdxProgram_run (pred : Program α Bool e BoB) (l : List α) :
    (selIdxProgram e pred).run l = selIdx pred.run l := by
  unfold selIdxProgram
  rw [Program.comp_run, Program.comp_run, mapFramedList_run, filterFramedList_run,
    enumerateFramedList_run]
  rfl

/-- The indices of the entries satisfying a predicate, then those of the others. -/
def splitOrderProgram (pred : Program α Bool e BoB) : Program (List α) (List ℕ) (listBitEncoding e) NL :=
  (appendFramedList NB).comp ((selIdxProgram e pred).fanout
    (selIdxProgram e ((ofFiniteDomain BoB BoB fun b => !b).comp pred)))

/-- The split order program returns the split order. -/
theorem splitOrderProgram_run (pred : Program α Bool e BoB) (l : List α) :
    (splitOrderProgram e pred).run l = splitOrder pred.run l := by
  simp only [splitOrderProgram, Program.comp_run, Program.fanout_run, appendFramedList_run,
    selIdxProgram_run, splitOrder]
  rfl

end Generic

variable {S : SiteAlphabet} {m : ℕ}

abbrev SplitProgram.WB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)
abbrev BL_splitProgram (m : ℕ) := listBitEncoding (blockBits m)

/-- The positions of a block relabelled by a list. -/
def relabelOneProgram (m : ℕ) : Program (Block m × List ℕ) (Block m) (prodBitEncoding (blockBits m) NL)
    (blockBits m) :=
  ((projectFirst (finBitEncoding m) NL).comp (projectFirst (blockBits m) NL)).fanout
    ((mapFramedList (firstIndexFramedList NB)).comp
      ((attachRetainedToFramedList NB NL).comp
        (((projectSecond (finBitEncoding m) NL).comp (projectFirst (blockBits m) NL)).fanout
          (projectSecond (blockBits m) NL))))

/-- The program relabelling one block replaces its positions by their indices in the order. -/
theorem relabelOneProgram_run (β : Block m) (order : List ℕ) :
    (relabelOneProgram m).run (β, order) = (β.1, β.2.map order.idxOf) := by
  simp [relabelOneProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-- A block list relabelled by a list. -/
def relabelBlocksProgram (m : ℕ) : Program (List (Block m) × List ℕ) (List (Block m))
    (prodBitEncoding (BL_splitProgram m) NL) (BL_splitProgram m) :=
  (mapFramedList (relabelOneProgram m)).comp (attachRetainedToFramedList (blockBits m) NL)

/-- The program relabelling blocks returns the relabelled blocks. -/
theorem relabelBlocksProgram_run (bl : List (Block m)) (order : List ℕ) :
    (relabelBlocksProgram m).run (bl, order) = relabelBlocks order bl := by
  simp [relabelBlocksProgram, relabelBlocks, Program.comp_run, relabelOneProgram_run]

/-- The positions of a block moved down by `k`. -/
def downOneProgram (m : ℕ) : Program (Block m × ℕ) (Block m) (prodBitEncoding (blockBits m) NB)
    (blockBits m) :=
  ((projectFirst (finBitEncoding m) NL).comp (projectFirst (blockBits m) NB)).fanout
    ((mapFramedList subtract).comp
      ((attachRetainedToFramedList NB NB).comp
        (((projectSecond (finBitEncoding m) NL).comp (projectFirst (blockBits m) NB)).fanout
          (projectSecond (blockBits m) NB))))

/-- A block list moved down by `k`. -/
def downBlocksProgram (m : ℕ) : Program (List (Block m) × ℕ) (List (Block m))
    (prodBitEncoding (BL_splitProgram m) NB) (BL_splitProgram m) :=
  (mapFramedList (downOneProgram m)).comp (attachRetainedToFramedList (blockBits m) NB)

/-- The program shifting blocks down returns the shifted blocks. -/
theorem downBlocksProgram_run (bl : List (Block m)) (k : ℕ) :
    (downBlocksProgram m).run (bl, k) = downBlocks k bl := by
  simp [downBlocksProgram, downOneProgram, downBlocks, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

/-- The blocks of a class. -/
def classBlocksProgram (cls : Fin m → Bool) : Program (List (Block m)) (List (Block m)) (BL_splitProgram m) (BL_splitProgram m) :=
  filterFramedList ((ofFiniteDomain (finBitEncoding m) BoB cls).comp (projectFirst (finBitEncoding m) NL))

/-- The class program keeps the blocks of the class. -/
theorem classBlocksProgram_run (cls : Fin m → Bool) (bl : List (Block m)) :
    (classBlocksProgram cls).run bl = bl.filter fun β => cls β.1 := by
  unfold classBlocksProgram
  rw [filterFramedList_run]
  rfl

variable (lab : Fin S.types → Bool) (cls : Fin m → Bool)

abbrev SplitProgram.RB (S : SiteAlphabet) (m : ℕ) := rawProductPairBits S m

/-- The word of the positions of class `b`. -/
def classWordProgram (lab : Fin S.types → Bool) : Program (List (Fin S.types)) (List (Fin S.types))
    (WB S) (WB S) :=
  filterFramedList (ofFiniteDomain (finBitEncoding S.types) BoB lab)

/-- The class word program keeps the letters of the class. -/
theorem classWordProgram_run (u : List (Fin S.types)) :
    (classWordProgram lab).run u = u.filter lab := by
  unfold classWordProgram
  rw [filterFramedList_run]
  rfl

/-- The relabelled first and second block lists of a raw pair. -/
def relabelledListsProgram : Program (RawProductPair S m) (List (Block m) × List (Block m)) (RB S m)
    (prodBitEncoding (BL_splitProgram m) (BL_splitProgram m)) :=
  let W := WB S
  let P := prodBitEncoding (BL_splitProgram m) (BL_splitProgram m)
  let order := (splitOrderProgram (finBitEncoding S.types) (ofFiniteDomain (finBitEncoding S.types) BoB lab)).comp
    (projectFirst W P)
  ((relabelBlocksProgram m).comp (((projectFirst (BL_splitProgram m) (BL_splitProgram m)).comp (projectSecond W P)).fanout order)).fanout
    ((relabelBlocksProgram m).comp (((projectSecond (BL_splitProgram m) (BL_splitProgram m)).comp (projectSecond W P)).fanout order))

/-- The relabelled lists program outputs the relabelled lists. -/
theorem relabelledListsProgram_run (raw : RawProductPair S m) :
    (relabelledListsProgram lab (m := m)).run raw =
      (relabelBlocks (splitOrder lab raw.1) raw.2.1, relabelBlocks (splitOrder lab raw.1) raw.2.2) := by
  simp only [relabelledListsProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, relabelBlocksProgram_run, splitOrderProgram_run]
  rfl

/-- **The part of class `true` of a raw pair.** -/
def splitRawQProgram : Program (RawProductPair S m) (RawProductPair S m) (RB S m) (RB S m) :=
  let W := WB S
  let P := prodBitEncoding (BL_splitProgram m) (BL_splitProgram m)
  ((classWordProgram lab).comp (projectFirst W P)).fanout
    ((((classBlocksProgram cls).comp (projectFirst (BL_splitProgram m) (BL_splitProgram m))).fanout
      ((classBlocksProgram cls).comp (projectSecond (BL_splitProgram m) (BL_splitProgram m)))).comp
        (relabelledListsProgram lab))

/-- The program outputs the first class of the split raw pair. -/
theorem splitRawQProgram_run (raw : RawProductPair S m) :
    (splitRawQProgram lab cls).run raw = splitRawQ lab cls raw := by
  change ((classWordProgram lab).run raw.1,
    (classBlocksProgram cls).run ((relabelledListsProgram lab).run raw).1,
    (classBlocksProgram cls).run ((relabelledListsProgram lab).run raw).2) = _
  rw [relabelledListsProgram_run, classBlocksProgram_run, classBlocksProgram_run, classWordProgram_run]
  rfl

/-- **The part of class `false` of a raw pair.** -/
def splitRawPProgram : Program (RawProductPair S m) (RawProductPair S m) (RB S m) (RB S m) :=
  let W := WB S
  let P := prodBitEncoding (BL_splitProgram m) (BL_splitProgram m)
  let k : Program (RawProductPair S m) ℕ (RB S m) NB :=
    (lengthFramedList (finBitEncoding S.types)).comp ((classWordProgram lab).comp (projectFirst W P))
  let lists := relabelledListsProgram lab (m := m)
  let notCls : Fin m → Bool := fun i => !cls i
  ((classWordProgram fun t => !lab t).comp (projectFirst W P)).fanout
    (((downBlocksProgram m).comp ((((classBlocksProgram notCls).comp
        (projectFirst (BL_splitProgram m) (BL_splitProgram m))).comp lists).fanout k)).fanout
      ((downBlocksProgram m).comp ((((classBlocksProgram notCls).comp
        (projectSecond (BL_splitProgram m) (BL_splitProgram m))).comp lists).fanout k)))

/-- The program outputs the second class of the split raw pair. -/
theorem splitRawPProgram_run (raw : RawProductPair S m) :
    (splitRawPProgram lab cls).run raw = splitRawP lab cls raw := by
  change ((classWordProgram fun t => !lab t).run raw.1,
    (downBlocksProgram m).run ((classBlocksProgram fun i => !cls i).run
      ((relabelledListsProgram lab).run raw).1,
      (lengthFramedList (finBitEncoding S.types)).run ((classWordProgram lab).run raw.1)),
    (downBlocksProgram m).run ((classBlocksProgram fun i => !cls i).run
      ((relabelledListsProgram lab).run raw).2,
      (lengthFramedList (finBitEncoding S.types)).run ((classWordProgram lab).run raw.1))) = _
  rw [relabelledListsProgram_run, classBlocksProgram_run, classBlocksProgram_run, classWordProgram_run,
    classWordProgram_run, lengthFramedList_run, downBlocksProgram_run, downBlocksProgram_run]
  rfl

abbrev SplitProgram.NBo := prodBitEncoding natBitEncoding boolBitEncoding

/-- The entries (index, parity bit) of the blocks of one class. -/
def classLettersProgram (cls : Fin m → Bool) (par : Fin m → ZMod 2) :
    Program (List (Block m)) (List (ℕ × Bool)) (BL_splitProgram m) (listBitEncoding NBo) :=
  (mapFramedList ((projectFirst NB (blockBits m)).fanout
    ((ofFiniteDomain (finBitEncoding m) BoB fun i => zbit (par i)).comp
      ((projectFirst (finBitEncoding m) NL).comp (projectSecond NB (blockBits m)))))).comp
    ((filterFramedList ((ofFiniteDomain (finBitEncoding m) BoB cls).comp
      ((projectFirst (finBitEncoding m) NL).comp (projectSecond NB (blockBits m))))).comp
      (enumerateFramedList (blockBits m)))

/-- The entries of the reordering of a block list moving the class `true` first. -/
def splitLettersProgram (par : Fin m → ZMod 2) :
    Program (List (Block m)) (List (ℕ × Bool)) (BL_splitProgram m) (listBitEncoding NBo) :=
  (appendFramedList NBo).comp ((classLettersProgram cls par).fanout
    (classLettersProgram (fun i => !cls i) par))

/-- The class letters program returns the Koszul letters of the selected blocks. -/
theorem classLettersProgram_run (cls : Fin m → Bool) (par : Fin m → ZMod 2) (bl : List (Block m)) :
    (classLettersProgram cls par).run bl =
      kzLetters (fun i => ((bl[i]?).map fun β => par β.1).getD 0) (selIdx (fun β => cls β.1) bl) := by
  simp only [classLettersProgram, Program.comp_run, mapFramedList_run,
    filterFramedList_run, enumerateFramedList_run, kzLetters, selIdx, List.map_map]
  apply List.map_congr_left
  intro e he
  have he' := (List.mem_filter.mp he).1
  have he'' : e ∈ enumPos bl := he'
  obtain ⟨h1, h2⟩ := mem_enumPos.mp he''
  simp [List.getElem?_eq_getElem h1, h2, projectFirst_run, projectSecond_run]

/-- The split letters program outputs the Koszul letters of the split order. -/
theorem splitLettersProgram_run (par : Fin m → ZMod 2) (bl : List (Block m)) :
    (splitLettersProgram cls par).run bl =
      kzLetters (fun i => ((bl[i]?).map fun β => par β.1).getD 0) (splitOrder (fun β => cls β.1) bl) := by
  simp only [splitLettersProgram, Program.comp_run, Program.fanout_run, appendFramedList_run,
    classLettersProgram_run, splitOrder, kzLetters, List.map_append]

/-- Some block of a raw pair is a block of a spinor marked by `z`. -/
def anyBlockProgram (z : Fin m → Bool) : Program (RawProductPair S m) Bool (RB S m) BoB :=
  anyBoolFramedListProgram.comp
    ((mapFramedList ((ofFiniteDomain (finBitEncoding m) BoB z).comp (projectFirst (finBitEncoding m) NL))).comp
      ((appendFramedList (blockBits m)).comp (projectSecond (WB S) (prodBitEncoding (BL_splitProgram m) (BL_splitProgram m)))))

/-- The program accepts exactly when some block has a marked label. -/
theorem anyBlockProgram_run (z : Fin m → Bool) (raw : RawProductPair S m) :
    (anyBlockProgram z).run raw = true ↔ ∃ β ∈ raw.2.1 ++ raw.2.2, z β.1 = true := by
  simp only [anyBlockProgram, Program.comp_run, anyBoolFramedListProgram_eq_true_iff, mapFramedList_run,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨β, hβ, rfl⟩, h⟩
    exact ⟨β, hβ, by simpa [projectFirst_run] using h⟩
  · rintro ⟨β, hβ, h⟩
    exact ⟨_, ⟨β, hβ, rfl⟩, by simpa [projectFirst_run] using h⟩

end SymPlGH.Evaluation.Odd.Overlap
