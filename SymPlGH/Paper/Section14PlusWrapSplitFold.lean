module

public import SymPlGH.Paper.Section14PlusWrapSplitCorrect
public import SymPlGH.Paper.Section14PlusWrapSplitStep
public import SymPlGH.Paper.Section14PlusWrapSplitSize
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold

/-! The bounded iteration computing the cut references and their occurrences. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14Record

open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Evaluation.Odd.Record.EvenProg (boundedFold boundedFold_run)

def cutFoldP : Program (List CutJob × List CutDB) (List CutJob)
    (prodBitEncoding cutJobsB (listBitEncoding cutDBB)) cutJobsB :=
  boundedFold cutJobsB cutDBB cutWaveP [] 260 4

private theorem waveFold (z : CutJob) (db : CutDB) (f : ℕ) :
    (List.replicate f db).foldl (fun l e => cutWaveP.run (l, e)) [z] = cutLayer db f z := by
  induction f with
  | zero => rfl
  | succ f ih =>
    rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      cutWaveP_run, cutLayer_advance]

private theorem copies_ge (db : CutDB) (f : ℕ) :
    f ≤ (listBitEncoding cutDBB).size (List.replicate f db) := by
  induction f with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    rw [List.replicate_succ, listBitEncoding_size_cons']
    omega

/-- The cap suffices even for the intermediate layers of the ordinary list fold. -/
theorem cutFoldP_run (z : CutJob) (db : CutDB) (f : ℕ) :
    cutFoldP.run ([z], List.replicate f db) = cutLayer db f z := by
  unfold cutFoldP
  rw [boundedFold_run]
  · exact waveFold z db f
  intro l l' he
  have hlen : l.length ≤ f := by
    rw [← List.length_replicate (a := db) (n := f), he, List.length_append]
    omega
  have hl : l = List.replicate l.length db := by
    have h := congrArg (List.take l.length) he
    rwa [List.take_left, List.take_replicate, Nat.min_eq_left hlen, eq_comm] at h
  unfold stateAfter
  rw [hl, waveFold, prodBitEncoding_size]
  dsimp only
  cases f with
  | zero =>
    rw [show l.length = 0 by omega, cutLayer]
    have hx := Nat.le_self_pow (n := 4) (by decide)
      (2 * cutJobsB.size [z] + 1 + (listBitEncoding cutDBB).size (List.replicate 0 db) + 1)
    omega
  | succ f =>
    refine (cutLayer_size db z l.length).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hh := copies_ge db f
    rw [List.replicate_succ, listBitEncoding_size_cons' cutDBB, show cutJobsB.size [z] = _ from lsize_singleton cutJobB z]
    omega

end SymPlGH.Paper.Section14Composite
