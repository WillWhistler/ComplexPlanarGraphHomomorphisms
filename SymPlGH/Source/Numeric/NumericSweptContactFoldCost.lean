module

public import SymPlGH.Source.Numeric.NumericSweptContactBook
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.Linarith

/-!
# Polynomial size of the threaded wire-contact tables

Each job adds two positions to each column. A column entry is an
original input number or a fresh position within the current
length. This bounds the intermediate bit size on all inputs.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding
private abbrev Row := listBitEncoding N
abbrev NumericSweptContactFoldCost.State := numericSweptWireContactStateBits
open NumericSweptContactFoldCost
abbrev NumericSweptContactFoldCost.Job := numericSweptWireContactJobBits

private theorem bits_le_value (n : ℕ) : N.size n ≤ n := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem table_cell_bound {bound : ℕ} {row : List ℕ} (cells : ∀ a ∈ row, N.size a ≤ bound)
    (atIndex : ℕ) : N.size (row[atIndex]?.getD 0) ≤ bound := by
  cases h : row[atIndex]? with
  | none =>
    rw [Option.getD_none]
    exact (bits_le_value 0).trans (Nat.zero_le _)
  | some v =>
    obtain ⟨inside,value⟩ := List.getElem?_eq_some_iff.mp h
    exact cells v (value ▸ List.getElem_mem inside)

private theorem mem_set_value {row : List ℕ} {pos value a : ℕ} (h : a ∈ row.set pos value) :
    a = value ∨ a ∈ row := by
  obtain ⟨i,inside,read⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_set] at read
  split at read
  · exact Or.inl read.symm
  · have valid : i < row.length := by simpa only [List.length_set] using inside
    exact Or.inr (read ▸ List.getElem_mem valid)

private theorem step_size_values (old : NumericSweptWireContactState) (job : NumericSweptWireContactJob)
    (bound : ℕ) (width : old.1.1.length+1 ≤ bound) (cursor : N.size old.2 ≤ bound)
    (jobSize : N.size job.1.2 ≤ bound) (rotation : ∀ a ∈ old.1.1, N.size a ≤ bound)
    (mate : ∀ a ∈ old.1.2, N.size a ≤ bound) :
    let next := numericSweptWireContactStep old job
    (∀ a ∈ next.1.1, N.size a ≤ bound) ∧ (∀ a ∈ next.1.2, N.size a ≤ bound) ∧
      N.size next.2 ≤ bound := by
  let d := numericSweptContactJobSource old job
  let m := old.1.2[d]?.getD 0
  let n := old.1.1.length
  have start : N.size d ≤ bound := by
    cases h : job.1.1
    · simpa [d,numericSweptContactJobSource,h] using cursor
    · simpa [d,numericSweptContactJobSource,h] using jobSize
  have endSize : N.size m ≤ bound := table_cell_bound mate d
  have nSize : N.size n ≤ bound := (bits_le_value n).trans (by omega)
  have nextSize : N.size (n+1) ≤ bound := (bits_le_value _).trans width
  refine ⟨?_,?_,nextSize⟩
  · intro a h
    change a ∈ old.1.1 ++ [n+1,n] at h
    rcases List.mem_append.mp h with oldHit | added
    · exact rotation a oldHit
    · rcases (show a = n+1 ∨ a = n by simpa using added) with rfl | rfl <;> assumption
  · intro a h
    change a ∈ ((old.1.2.set d n).set m (n+1)) ++ [d,m] at h
    rcases List.mem_append.mp h with hit | hit
    · rcases mem_set_value hit with rfl | before
      · exact nextSize
      · rcases mem_set_value before with rfl | oldHit
        · exact nSize
        · exact mate a oldHit
    · rcases (show a = d ∨ a = m by simpa using hit) with rfl | rfl <;> assumption

/-- A quadratic bound applies to every prefix of the framed list,
including malformed original indices. -/
theorem numericSweptWireContactStep_intermediateSize :
    IntermediateStateSizeBound State Job numericSweptWireContactStepProgram.run (monomialMajorant 128 2) := by
  intro initial entries consumed remaining prefixRead
  let input := (inputEncoding State Job).size (initial,entries)
  let bound := 3*input+2
  let next := stateAfter numericSweptWireContactStepProgram.run initial consumed
  have expand : input = 2*(2*(2*Row.size initial.1.1+1+Row.size initial.1.2)+1+N.size initial.2)+1+
      (listBitEncoding Job).size entries := by
    simp only [input,prodBitEncoding_size]
  have rotSmall : initial.1.1.length ≤ input := by
    have h : initial.1.1.length ≤ Row.size initial.1.1 := length_le_listBitEncodingSize N _
    omega
  have mateSmall : initial.1.2.length ≤ input := by
    have h : initial.1.2.length ≤ Row.size initial.1.2 := length_le_listBitEncodingSize N _
    omega
  have entrySmall : entries.length ≤ input := by
    have := length_le_listBitEncodingSize Job entries
    omega
  have fitValues (used : List NumericSweptWireContactJob) (fit : used.length ≤ entries.length)
      (contained : ∀ j ∈ used, j ∈ entries) :
      let state := stateAfter numericSweptWireContactStepProgram.run initial used
      (∀ a ∈ state.1.1, N.size a ≤ bound) ∧ (∀ a ∈ state.1.2, N.size a ≤ bound) ∧ N.size state.2 ≤ bound := by
    induction used using List.reverseRecOn with
    | nil =>
      change (∀ a ∈ initial.1.1, N.size a ≤ bound) ∧
        (∀ a ∈ initial.1.2, N.size a ≤ bound) ∧ N.size initial.2 ≤ bound
      refine ⟨?_,?_,by omega⟩
      · intro a hit
        have h : N.size a ≤ Row.size initial.1.1 := elementSize_le_listBitEncodingSize N hit
        omega
      · intro a hit
        have h : N.size a ≤ Row.size initial.1.2 := elementSize_le_listBitEncodingSize N hit
        omega
    | append_singleton rest job ih =>
      obtain ⟨rot,mate,cursor⟩ := ih (by simp only [List.length_append,List.length_singleton] at fit; omega)
        (fun a hit => contained a (List.mem_append_left _ hit))
      let state := stateAfter numericSweptWireContactStepProgram.run initial rest
      have width : state.1.1.length = initial.1.1.length+2*rest.length := by
        simpa only [state,stateAfter,numericSweptWireContactStepProgram_run] using
          (numericSweptContactJobs_fold_lengths initial rest).1
      have ahead : state.1.1.length+1 ≤ bound := by
        simp only [List.length_append,List.length_singleton] at fit
        omega
      have starts : N.size job.1.2 ≤ bound := by
        have present : job ∈ entries := contained job (List.mem_append_right _ (by simp))
        have size := elementSize_le_listBitEncodingSize Job present
        have startWithin : N.size job.1.2 ≤ Job.size job := by
          have layout : Job.size job = 2*(2*boolBitEncoding.size job.1.1+1+N.size job.1.2)+1+
              (prodBitEncoding N N).size job.2 := by
            simp only [prodBitEncoding_size]
          omega
        exact startWithin.trans (size.trans (by omega))
      simpa only [state,stateAfter,List.foldl_append,List.foldl_cons,List.foldl_nil,
        numericSweptWireContactStepProgram_run] using step_size_values state job bound ahead cursor starts rot mate
  have count : consumed.length ≤ entries.length := by rw [prefixRead,List.length_append]; omega
  obtain ⟨rot,mate,cursor⟩ := fitValues consumed count (fun j hit => prefixRead ▸ List.mem_append_left _ hit)
  have rotCount : next.1.1.length = initial.1.1.length+2*consumed.length := by
    simpa only [next,stateAfter,numericSweptWireContactStepProgram_run] using
      (numericSweptContactJobs_fold_lengths initial consumed).1
  have mateCount : next.1.2.length = initial.1.2.length+2*consumed.length := by
    simpa only [next,stateAfter,numericSweptWireContactStepProgram_run] using
      (numericSweptContactJobs_fold_lengths initial consumed).2
  have rLen : next.1.1.length ≤ 3*input := by omega
  have mLen : next.1.2.length ≤ 3*input := by omega
  have rBits : Row.size next.1.1 ≤ 2*(3*input*(bound+1)+1) := by
    have r : Row.size next.1.1 ≤ 2*(next.1.1.length*(bound+1)+1) :=
      listBitEncoding_size_le N _ bound rot
    exact r.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ rLen) _))
  have mBits : Row.size next.1.2 ≤ 2*(3*input*(bound+1)+1) := by
    have m : Row.size next.1.2 ≤ 2*(next.1.2.length*(bound+1)+1) :=
      listBitEncoding_size_le N _ bound mate
    exact m.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ mLen) _))
  have layout : State.size next = 2*(2*Row.size next.1.1+1+Row.size next.1.2)+1+N.size next.2 := by
    simp only [prodBitEncoding_size]
  change N.size next.2 ≤ bound at cursor
  change State.size next ≤ (monomialMajorant 128 2).eval input
  rw [layout,monomialMajorant_eval]
  dsimp only [bound] at cursor rBits mBits
  nlinarith [Nat.zero_le input]

/-- The program folding the contact step over a list of jobs. -/
noncomputable def numericSweptContactFoldProgram :
    Program (NumericSweptWireContactState × List NumericSweptWireContactJob) NumericSweptWireContactState
      (inputEncoding State Job) State :=
  threadedListFold State Job numericSweptWireContactStepProgram 128 2 numericSweptWireContactStep_intermediateSize

/-- The fold program folds the contact step over the jobs. -/
@[simp] theorem numericSweptContactFoldProgram_run (state : NumericSweptWireContactState)
    (jobs : List NumericSweptWireContactJob) :
    numericSweptContactFoldProgram.run (state,jobs) = jobs.foldl numericSweptWireContactStep state := by
  simp only [numericSweptContactFoldProgram,threadedListFold_run,foldWords,numericSweptWireContactStepProgram_run]

end SymPlGH.Source
