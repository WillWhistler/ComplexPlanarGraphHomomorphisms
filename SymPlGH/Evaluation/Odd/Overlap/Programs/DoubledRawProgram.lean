module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestDoubling
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# The doubled pair as a program

See Section 15.

`doubledRawProgram` computes `Doubling.doubledRaw` (the blocks of `a` and of `b` relabelled to
their densities, and the unit at every site that `b` misses) from a zero-test input, with list
programs of the structured cost model: maps, a filter of the enumerated word against the
positions of `b`, and an append.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Doubling

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The encoding of a block. -/
abbrev blockBits (m : ℕ) : BitEncoding (Block m) :=
  prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding)

/-- Relabel a block by `Fin.castAdd`. -/
def castBlock (m T : ℕ) : Program (Block m) (Block (m + T)) (blockBits m) (blockBits (m + T)) :=
  ((ofFiniteDomain (finBitEncoding m) (finBitEncoding (m + T)) (Fin.castAdd T)).comp
    (projectFirst (finBitEncoding m) (listBitEncoding natBitEncoding))).fanout
      (projectSecond (finBitEncoding m) (listBitEncoding natBitEncoding))

/-- The positions of a block list. -/
def positionsProgram (m : ℕ) :
    Program (List (Block m)) (List ℕ) (listBitEncoding (blockBits m))
      (listBitEncoding natBitEncoding) :=
  (flattenFramedList natBitEncoding).comp
    (mapFramedList (projectSecond (finBitEncoding m) (listBitEncoding natBitEncoding)))

/-- The positions program outputs the positions of the blocks. -/
theorem positionsProgram_run (m : ℕ) (bl : List (Block m)) :
    (positionsProgram m).run bl = positions bl := by
  change (bl.map Prod.snd).flatten = bl.flatMap Prod.snd
  induction bl with
  | nil => rfl
  | cons β bl ih => simp [ih]

/-- Membership of a natural number in a list. -/
def memProgram : Program (List ℕ × ℕ) Bool
    (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding) boolBitEncoding :=
  anyBoolFramedListProgram.comp
    ((mapFramedList equal).comp (attachRetainedToFramedList natBitEncoding natBitEncoding))

/-- Folding a list of booleans with `or` from `acc` is `acc` or some entry is true. -/
theorem foldl_or (l : List Bool) (acc : Bool) :
    l.foldl (fun a v => a || v) acc = (acc || l.any id) := by
  induction l generalizing acc with
  | nil => simp
  | cons v l ih => simp [List.foldl, ih, Bool.or_assoc]

/-- The membership program decides membership of `i` in `ps`. -/
theorem memProgram_run (ps : List ℕ) (i : ℕ) : memProgram.run (ps, i) = decide (i ∈ ps) := by
  change ((ps.map fun p => (p, i)).map equal.run).foldl (fun a v => a || v) false = _
  rw [foldl_or]
  simp only [Bool.false_or, List.map_map]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.any_cons, Function.comp_apply, equal_run, id, ih,
      List.mem_cons]
    by_cases h : p = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Boolean negation. -/
def notProgram : Program Bool Bool boolBitEncoding boolBitEncoding :=
  (selectByBool boolBitEncoding).comp ((Program.identity boolBitEncoding).fanout
    ((constant boolBitEncoding boolBitEncoding false).fanout
      (constant boolBitEncoding boolBitEncoding true)))

/-- The negation program negates. -/
theorem notProgram_run (b : Bool) : notProgram.run b = !b := by
  cases b <;> rfl

/-- The encoding of an enumerated letter with the positions of `b`. -/
abbrev entryBits (T : ℕ) : BitEncoding ((ℕ × Fin T) × List ℕ) :=
  prodBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding T)) (listBitEncoding natBitEncoding)

/-- The test that a position is not covered. -/
def unitPred (T : ℕ) : Program ((ℕ × Fin T) × List ℕ) Bool (entryBits T) boolBitEncoding :=
  notProgram.comp (memProgram.comp
    ((projectSecond (prodBitEncoding natBitEncoding (finBitEncoding T))
        (listBitEncoding natBitEncoding)).fanout
      ((projectFirst natBitEncoding (finBitEncoding T)).comp
        (projectFirst (prodBitEncoding natBitEncoding (finBitEncoding T))
          (listBitEncoding natBitEncoding)))))

/-- The unit predicate holds at an entry exactly when its position is not covered. -/
theorem unitPred_run (T : ℕ) (e : (ℕ × Fin T) × List ℕ) :
    (unitPred T).run e = !decide (e.1.1 ∈ e.2) := by
  change notProgram.run (memProgram.run (e.2, e.1.1)) = _
  rw [memProgram_run, notProgram_run]

/-- The unit block at an uncovered position. -/
def unitMap (m T : ℕ) : Program ((ℕ × Fin T) × List ℕ) (Block (m + T)) (entryBits T)
    (blockBits (m + T)) :=
  ((ofFiniteDomain (finBitEncoding T) (finBitEncoding (m + T)) (Fin.natAdd m)).comp
    ((projectSecond natBitEncoding (finBitEncoding T)).comp
      (projectFirst (prodBitEncoding natBitEncoding (finBitEncoding T))
        (listBitEncoding natBitEncoding)))).fanout
    ((singletonFramedList natBitEncoding).comp
      ((projectFirst natBitEncoding (finBitEncoding T)).comp
        (projectFirst (prodBitEncoding natBitEncoding (finBitEncoding T))
          (listBitEncoding natBitEncoding))))

/-- The unit map program sends an uncovered position to the unit block of its type at that
    position. -/
theorem unitMap_run (m T : ℕ) (e : (ℕ × Fin T) × List ℕ) :
    (unitMap m T).run e = (Fin.natAdd m e.1.2, [e.1.1]) := rfl

/-- The unit blocks at the positions of the word that `b` misses. -/
def unitsProgram (m T : ℕ) :
    Program (List (Fin T) × List (Block m)) (List (Block (m + T)))
      (prodBitEncoding (listBitEncoding (finBitEncoding T)) (listBitEncoding (blockBits m)))
      (listBitEncoding (blockBits (m + T))) :=
  (mapFramedList (unitMap m T)).comp ((filterFramedList (unitPred T)).comp
    ((attachRetainedToFramedList (prodBitEncoding natBitEncoding (finBitEncoding T))
        (listBitEncoding natBitEncoding)).comp
      (((enumerateFramedList (finBitEncoding T)).comp
          (projectFirst (listBitEncoding (finBitEncoding T)) (listBitEncoding (blockBits m)))).fanout
        ((positionsProgram m).comp
          (projectSecond (listBitEncoding (finBitEncoding T)) (listBitEncoding (blockBits m)))))))

/-- The units program lists the unit blocks at the positions of the word not covered by the blocks. -/
theorem unitsProgram_run (m T : ℕ) (word : List (Fin T)) (bl : List (Block m)) :
    (unitsProgram m T).run (word, bl) =
      (((word.mapIdx fun i t => (i, t)).map fun e => (e, positions bl)).filter
        fun e => !decide (e.1.1 ∈ e.2)).map fun e => (Fin.natAdd m e.1.2, [e.1.1]) := by
  have hp : ∀ e, (unitPred T).run e = !decide (e.1.1 ∈ e.2) := unitPred_run T
  have hm : ∀ e, (unitMap m T).run e = (Fin.natAdd m e.1.2, [e.1.1]) := unitMap_run m T
  simp [unitsProgram, positionsProgram_run]
  rw [funext hm, funext hp]

/-- Indexing a list by position is mapping over its index range. -/
theorem mapIdx_pair {α : Type} (l : List α) :
    l.mapIdx (fun i t => (i, t)) = (List.finRange l.length).map fun i => (i.val, l[i]) := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp

/-- The unit blocks at the uncovered positions agree with the output of the units program. -/
theorem uncovered_eq {m : ℕ} {S : SiteAlphabet} (word : List (Fin S.types)) (pb : List ℕ) :
    (uncovered word pb).map (fun i => ((Fin.natAdd m word[i], [i.val]) : Block (m + S.types))) =
      (((word.mapIdx fun i t => (i, t)).map fun e => (e, pb)).filter
        fun e => !decide (e.1.1 ∈ e.2)).map fun e => (Fin.natAdd m e.1.2, [e.1.1]) := by
  rw [mapIdx_pair, List.map_map, List.filter_map, List.map_map]
  unfold uncovered
  refine congrArg₂ List.map rfl ?_
  congr 1

/-- The rows of the doubled pair. -/
def doubledRawProgram (S : SiteAlphabet) (m : ℕ) :
    Program (RawProductPair S m) (RawProductPair (doubledAlphabet S) (m + S.types))
      (rawProductPairBits S m) (rawProductPairBits (doubledAlphabet S) (m + S.types)) :=
  let W := listBitEncoding (finBitEncoding S.types)
  let KB := listBitEncoding (blockBits m)
  let P := prodBitEncoding KB KB
  let ket := (projectFirst KB KB).comp (projectSecond W P)
  let bra := (projectSecond KB KB).comp (projectSecond W P)
  (projectFirst W P).fanout (((mapFramedList (castBlock m S.types)).comp ket).fanout
    ((appendFramedList (blockBits (m + S.types))).comp
      (((mapFramedList (castBlock m S.types)).comp bra).fanout
        ((unitsProgram m S.types).comp ((projectFirst W P).fanout bra)))))

/-- The doubled raw program outputs the doubled raw pair. -/
theorem doubledRawProgram_run {L : ExactFieldPresentation} {S : SiteAlphabet}
    (spinors : SpinorList L S) (raw : RawProductPair S spinors.size) :
    (doubledRawProgram S spinors.size).run raw = doubledRaw spinors raw := by
  obtain ⟨word, ket, bra⟩ := raw
  change (word, (ket.map (castBlock spinors.size S.types).run,
      bra.map (castBlock spinors.size S.types).run ++
        (unitsProgram spinors.size S.types).run (word, bra))) = _
  rw [unitsProgram_run, ← uncovered_eq]
  rfl

end Doubling

end SymPlGH.Evaluation.Odd.Overlap
