module

public import SymPlGH.Core.Native.NativeFringeReplayWordProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Follow the exact replay with bounded word-table prefixes

Every swap contributes three rows with existing operands. The
old letter addresses and the size of the occurrence directory
are preserved through the whole tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NativeFringeReplayWordTape.N := natBitEncoding
open NativeFringeReplayWordTape
abbrev NativeFringeReplayWordTape.Ref := prodBitEncoding N N
private abbrev Name := optionBitEncoding (prodBitEncoding N boolBitEncoding)
abbrev NativeFringeReplayWordTape.State := fringeWordTableBits
/-- The bit encoding of replay tapes: a state and a list of references. -/
abbrev fringeWordReplayTapeBits := prodBitEncoding State (listBitEncoding Ref)

private theorem rootsSet_fits {n : ℕ} {roots : List ℕ} (fit : ∀ i ∈ roots, i < n) (site : ℕ) :
    ∀ i ∈ roots.set site (n+2), i < n+3 := by
  intro i mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · have := fit i old
    omega
  · omega

/-- Every emitted prefix is a typed extension of the original
word table. It allocates exactly three rows per interchange. -/
theorem WordDag.fringeWordReplayPrefix_exact {n : ℕ} (d : WordDag ℕ n) (roots : List ℕ)
    (fit : ∀ a ∈ roots, a < n) (moves : List (ℕ × ℕ))
    (present : ∀ move ∈ moves, move.1 < roots.length ∧ move.2 < roots.length) :
    ∃ (width : ℕ) (next : WordDag ℕ width) (directory : List ℕ),
      stateAfter fringeWordReplayStep.run (d.addressedWord,roots) moves = (next.addressedWord,directory) ∧
      width = n + 3 * moves.length ∧ directory.length = roots.length ∧ (∀ a ∈ directory, a < width) ∧
      next.addressedWord.filterMap Prod.fst = d.addressedWord.filterMap Prod.fst := by
  induction moves generalizing n roots with
  | nil => exact ⟨n,d,roots,rfl,by simp,rfl,fit,rfl⟩
  | cons move trail ih =>
    obtain ⟨left,right⟩ := present move List.mem_cons_self
    let i : Fin n := ⟨roots[move.1],fit _ (List.getElem_mem left)⟩
    let j : Fin n := ⟨roots[move.2],fit _ (List.getElem_mem right)⟩
    let written := d.afterFringeInterchange i j
    let updated := roots.set move.1 (n+2)
    have run : fringeWordReplayStep.run ((d.addressedWord,roots),move) = (written.addressedWord,updated) :=
      d.fringeWordReplayStep_exact i j roots move.1 move.2
        (List.getElem?_eq_getElem left) (List.getElem?_eq_getElem right)
    have survivors : updated.length = roots.length := List.length_set
    have named : ∀ a ∈ trail, a.1 < updated.length ∧ a.2 < updated.length := fun a h =>
      survivors.symm ▸ present a (List.mem_cons_of_mem move h)
    obtain ⟨width,next,directory,step,amount,same,live,marks⟩ := ih written updated (rootsSet_fits fit move.1) named
    have retained : written.addressedWord.filterMap Prod.fst = d.addressedWord.filterMap Prod.fst := by
      simp only [written,WordDag.afterFringeInterchange,WordDag.addressedWord_push,List.filterMap_append,
        List.filterMap_cons,List.filterMap_nil,WordNode.map,WordNode.addressedRow,List.append_nil]
    refine ⟨width,next,directory,?_,by rw [amount,List.length_cons]; omega,same.trans survivors,live,
      marks.trans retained⟩
    change stateAfter fringeWordReplayStep.run (fringeWordReplayStep.run ((d.addressedWord,roots),move)) trail = _
    rw [run]
    exact step

/-- Read the tape as a single polynomial-time program, using
the bounded original word table at every swap. -/
def fringeWordReplayTapeProgram :
    Program (FringeWordTable × List (ℕ × ℕ)) FringeWordTable fringeWordReplayTapeBits State :=
  let budget := physicalMonomialBudget fringeWordReplayTapeBits 512 2
  let initial := projectFirst State (listBitEncoding Ref)
  let tape := projectSecond State (listBitEncoding Ref)
  let fold := cappedThreadFold State Ref fringeWordReplayStep ([],[])
  (projectSecond unaryNatBitEncoding State).comp (fold.comp ((budget.fanout initial).fanout tape))

/-- The complete framed state at a prefix fits a quadratic
bit allowance in the original word table, directory and tape.
Only the original letter names and the new operand numerals
contribute to this estimate. -/
theorem WordDag.fringeWordReplayPrefix_size {n : ℕ} (d : WordDag ℕ n) (roots : List ℕ)
    (fit : ∀ a ∈ roots, a < n) (moves : List (ℕ × ℕ))
    (present : ∀ move ∈ moves, move.1 < roots.length ∧ move.2 < roots.length)
    (used rest : List (ℕ × ℕ)) (split : moves = used ++ rest) :
    State.size (stateAfter fringeWordReplayStep.run (d.addressedWord,roots) used) ≤
      512 * (fringeWordReplayTapeBits.size ((d.addressedWord,roots),moves) + 1)^2 := by
  let size := fringeWordReplayTapeBits.size ((d.addressedWord,roots),moves)
  let room := size + 1
  have positive : 1 ≤ room := by omega
  have sourceSize : size = 2*(2*addressedWordBits.size d.addressedWord + 1 + (listBitEncoding N).size roots)
      + 1 + (listBitEncoding Ref).size moves := by
    simp only [size,State,fringeWordTableBits,prodBitEncoding_size]
  have inputRows : addressedWordBits.size d.addressedWord ≤ size := by omega
  have inputRoots : roots.length ≤ size := by
    have := length_le_listBitEncodingSize N roots
    omega
  have maxWidth : n ≤ size := by
    have h := length_le_listBitEncodingSize addressedWordRowBits d.addressedWord
    rw [addressedWord_length] at h
    exact h.trans inputRows
  have movesSize : used.length ≤ size := by
    have h := length_le_listBitEncodingSize Ref moves
    have count : moves.length = used.length + rest.length := by rw [split,List.length_append]
    omega
  have prior a (atUsed : a ∈ used) : a.1 < roots.length ∧ a.2 < roots.length :=
    present a (split.symm ▸ List.mem_append_left _ atUsed)
  obtain ⟨width,table,directory,reached,amount,counts,live,names⟩ :=
    d.fringeWordReplayPrefix_exact roots fit used prior
  have widthBound : width ≤ 4*room := by omega
  have counted : directory.length ≤ room := by omega
  have oldName (row : AddressedWordRow) (listed : row ∈ table.addressedWord) : Name.size row.1 ≤ room := by
    cases read : row.1 with
    | none => simpa only [Name,optionBitEncoding_size_none] using positive
    | some name =>
      have inTable : name ∈ table.addressedWord.filterMap Prod.fst :=
        List.mem_filterMap.mpr ⟨row,listed,read⟩
      rw [names] at inTable
      obtain ⟨old,oldRow,old_read⟩ := List.mem_filterMap.mp inTable
      have cost := bitEncoding_size_le_listBitEncoding_size_of_mem addressedWordRowBits
        d.addressedWord old oldRow
      have nameCost : Name.size old.1 ≤ addressedWordRowBits.size old := by
        rw [show addressedWordRowBits = prodBitEncoding Name WordCursor.cursorRowBits from rfl,prodBitEncoding_size]
        omega
      rw [← old_read]
      exact ((nameCost.trans cost).trans inputRows).trans (Nat.le_succ _)
  have eachRow (row : AddressedWordRow) (listed : row ∈ table.addressedWord) :
      addressedWordRowBits.size row ≤ 24*room := by
    have a := oldName row listed
    have b := table.addressedWord_rowSize_le listed
    change addressedWordRowBits.size row ≤ 2*Name.size row.1+3*width+10 at b
    omega
  have eachRoot (a : ℕ) (listed : a ∈ directory) : N.size a ≤ 4*room := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self a).trans ((live a listed).le.trans widthBound)
  have tableSize : addressedWordBits.size table.addressedWord ≤ 202*room^2 := by
    have bound := listBitEncoding_size_le addressedWordRowBits table.addressedWord (24*room) eachRow
    rw [addressedWord_length] at bound
    apply bound.trans
    have product := Nat.mul_le_mul widthBound (show 24*room+1 ≤ 25*room by omega)
    nlinarith
  have rootsSize : (listBitEncoding N).size directory ≤ 12*room^2 := by
    have bound := listBitEncoding_size_le N directory (4*room) eachRoot
    apply bound.trans
    have product := Nat.mul_le_mul counted (show 4*room+1 ≤ 5*room by omega)
    nlinarith
  rw [reached]
  change State.size (table.addressedWord,directory) ≤ 512*room^2
  rw [show State = prodBitEncoding addressedWordBits (listBitEncoding N) from rfl,prodBitEncoding_size]
  nlinarith

/-- The capped writer performs the exact same sequence for
valid original root addresses and the recorded tape. -/
theorem WordDag.fringeWordReplayTapeProgram_exact {n : ℕ} (d : WordDag ℕ n) (roots : List ℕ)
    (fit : ∀ a ∈ roots, a < n) (moves : List (ℕ × ℕ))
    (present : ∀ move ∈ moves, move.1 < roots.length ∧ move.2 < roots.length) :
    fringeWordReplayTapeProgram.run ((d.addressedWord,roots),moves) =
      stateAfter fringeWordReplayStep.run (d.addressedWord,roots) moves := by
  change ((cappedThreadFold State Ref fringeWordReplayStep ([],[])).run
    (((physicalMonomialBudget fringeWordReplayTapeBits 512 2).run ((d.addressedWord,roots),moves),
      (d.addressedWord,roots)),moves)).2 = _
  rw [physicalMonomialBudget_run,cappedThreadFold_run_of_prefixBound State Ref fringeWordReplayStep
    ([],[]) (d.addressedWord,roots) (512*(fringeWordReplayTapeBits.size ((d.addressedWord,roots),moves)+1)^2)
    moves (d.fringeWordReplayPrefix_size roots fit moves present)]
  rfl

end SymPlGH.NativeOwner
