module

public import SymPlGH.Core.Native.NativeWordCursorScanStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.ListSizeMonotone
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Read the word-cursor tape in polynomial time

The original table is fixed throughout a scan. Every newly read
address already occurs in the table; the saved list grows by at
most one frame per step.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

private theorem scanBits_size (s : ScanState) :
    scanBits.size s = 2*(listBitEncoding cursorRowBits).size s.1 + 1 +
      (2*natBitEncoding.size s.2.1 + 1 + (listBitEncoding frameBits).size s.2.2) := by
  simp only [scanBits, prodBitEncoding_size]

private theorem frameBits_size (f : Frame) : frameBits.size f = 6 + natBitEncoding.size f.2.2 := by
  simp only [frameBits, prodBitEncoding_size, boolBitEncoding_size]
  omega

private theorem rowAddresses_fit (rows : List CursorRow) (addr : ℕ) (q : ℕ)
    (tableFit : (listBitEncoding cursorRowBits).size rows ≤ q) (positive : 1 ≤ q) :
    let row := rows[addr]?.getD (false,false,0,0)
    natBitEncoding.size row.2.2.1 ≤ q ∧ natBitEncoding.size row.2.2.2 ≤ q := by
  cases h : rows[addr]? with
  | none =>
      have z : natBitEncoding.size 0 ≤ 1 := by decide
      exact ⟨z.trans positive, z.trans positive⟩
  | some row =>
      have fits := (bitEncoding_size_le_listBitEncoding_size_of_mem cursorRowBits rows row
        (List.mem_of_getElem? h)).trans tableFit
      change natBitEncoding.size row.2.2.1 ≤ q ∧ natBitEncoding.size row.2.2.2 ≤ q
      change (prodBitEncoding boolBitEncoding (prodBitEncoding boolBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding))).size row ≤ q at fits
      simp only [prodBitEncoding_size, boolBitEncoding_size] at fits
      omega

private def addressBound (q : ℕ) (s : ScanState) : Prop :=
  (listBitEncoding cursorRowBits).size s.1 ≤ q ∧
    natBitEncoding.size s.2.1 ≤ q ∧ ∀ f ∈ s.2.2, frameBits.size f ≤ q+6

private theorem addressBound_initial (s : ScanState) (q : ℕ) (fit : scanBits.size s ≤ q) :
    addressBound q s := by
  rw [scanBits_size] at fit
  refine ⟨by omega, by omega, fun f mem => ?_⟩
  have fits := bitEncoding_size_le_listBitEncoding_size_of_mem frameBits s.2.2 f mem
  omega

private theorem scanStep_bounds (s : ScanState) (right : Bool) (q : ℕ)
    (fit : addressBound q s) (positive : 1 ≤ q) :
    addressBound q (scanStep s right) ∧ (scanStep s right).2.2.length ≤ s.2.2.length+1 := by
  rcases s with ⟨rows,addr,up⟩
  rcases fit with ⟨tableFit, indexFit, framesFit⟩
  change (listBitEncoding cursorRowBits).size rows ≤ q at tableFit
  change natBitEncoding.size addr ≤ q at indexFit
  change ∀ f ∈ up, frameBits.size f ≤ q+6 at framesFit
  have grow (idx : ℕ) (frame : Frame) (idxFit : natBitEncoding.size idx ≤ q)
      (frameFit : natBitEncoding.size frame.2.2 ≤ q) :
      addressBound q (rows,idx,frame::up) ∧ (frame::up).length ≤ up.length+1 := by
    refine ⟨⟨tableFit, idxFit, ?_⟩, by simp⟩
    intro f mem
    change f ∈ frame::up at mem
    rcases List.mem_cons.mp mem with rfl|old
    · rw [frameBits_size]
      omega
    · exact framesFit _ old
  have readFit := rowAddresses_fit rows addr q tableFit positive
  dsimp only at readFit
  unfold scanStep
  dsimp only
  generalize rows[addr]?.getD (false,false,0,0) = row at readFit ⊢
  rcases row with ⟨live,dual,left,other⟩
  rcases readFit with ⟨leftFit, rightFit⟩
  change natBitEncoding.size left ≤ q at leftFit
  change natBitEncoding.size other ≤ q at rightFit
  have zeroFit : natBitEncoding.size 0 ≤ q := (show natBitEncoding.size 0 ≤ 1 by decide).trans positive
  cases live
  · exact ⟨⟨tableFit, indexFit, framesFit⟩, Nat.le_succ _⟩
  · cases dual
    · cases right
      · exact grow left (false,false,other) leftFit rightFit
      · exact grow other (false,true,left) rightFit leftFit
    · exact grow left (true,false,0) leftFit zeroFit

private theorem scanFold_bounds (s : ScanState) (steps : List Bool) (q : ℕ)
    (fit : addressBound q s) (positive : 1 ≤ q) :
    let t := steps.foldl scanStep s
    addressBound q t ∧ t.2.2.length ≤ s.2.2.length+steps.length := by
  induction steps generalizing s with
  | nil => simpa using fit
  | cons right steps ih =>
      have bound := scanStep_bounds s right q fit positive
      have rest := ih (scanStep s right) bound.1
      simp only [List.foldl_cons, List.length_cons]
      exact ⟨rest.1, by have h := rest.2; have one := bound.2; omega⟩

theorem scan_prefix_bound :
    IntermediateStateSizeBound scanBits boolBitEncoding scanStepProgram.run
      (monomialMajorant 32 2) := by
  intro start instructions consumed remaining split
  let b := (inputEncoding scanBits boolBitEncoding).size (start,instructions)
  have parts : b = 2*scanBits.size start + 1 + (listBitEncoding boolBitEncoding).size instructions :=
    prodBitEncoding_size _ _ _
  have fit : scanBits.size start ≤ b := by omega
  have positive : 1 ≤ b := by omega
  have count : consumed.length ≤ b := by
    have len := length_le_listBitEncodingSize boolBitEncoding instructions
    have instructionFits : (listBitEncoding boolBitEncoding).size instructions ≤ b := by omega
    rw [split, List.length_append] at len
    rw [split] at instructionFits
    omega
  have old : start.2.2.length ≤ b := by
    have len := length_le_listBitEncodingSize frameBits start.2.2
    rw [scanBits_size] at fit
    omega
  let t := consumed.foldl scanStep start
  have bounds := scanFold_bounds start consumed b (addressBound_initial start b fit) positive
  change addressBound b t ∧ t.2.2.length ≤ start.2.2.length+consumed.length at bounds
  rcases bounds with ⟨⟨tableFit, indexFit, framesFit⟩, countFit⟩
  have savedLength : t.2.2.length ≤ 2*b := by omega
  have savedBits : (listBitEncoding frameBits).size t.2.2 ≤ 2*((2*b)*(b+7)+1) := by
    exact (listBitEncoding_size_le frameBits t.2.2 (b+6) framesFit).trans (by gcongr)
  simp only [stateAfter, scanStepProgram_run, monomialMajorant_eval]
  change scanBits.size t ≤ 32*(b+1)^2
  rw [scanBits_size]
  nlinarith

/-- Read the path and construct its reverse replay tape in the
standard bit model. -/
noncomputable def scanProgram :
    Program (ScanState × List Bool) ScanState (inputEncoding scanBits boolBitEncoding) scanBits :=
  threadedListFold scanBits boolBitEncoding scanStepProgram 32 2 scan_prefix_bound

/-- The scan program runs the cursor scan along the steps. -/
theorem scanProgram_run (state : ScanState) (steps : List Bool) :
    scanProgram.run (state,steps) = steps.foldl scanStep state := by
  simp only [scanProgram, threadedListFold_run, foldWords, scanStepProgram_run]

end SymPlGH.NativeOwner.WordCursor
