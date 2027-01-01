module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrack

/-! The size of the trace emitted during insertion of a symbolic cup. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- In each transition the emitted steps and the new terminal action come
from a fixed finite table. -/
theorem cupFragment_size (n : ℕ) (t : DTok P) (r : List (DTok P)) :
    cupTraceB.size (cupFragment Cat ws n t r) ≤ 1024 := by
  dsimp only [cupFragment]
  split_ifs <;> decide

theorem trackedTick_trace_step (s : TrackedScan P) :
    cupTraceB.size (trackedTick Cat ws s).2 ≤ cupTraceB.size s.2 + 1024 := by
  rcases s with ⟨⟨a, rest, n⟩, prev, act⟩
  cases rest with
  | nil => exact Nat.le_add_right _ _
  | cons t r =>
    let z := cupFragment Cat ws n t r
    have hz : cupTraceB.size z ≤ 1024 := cupFragment_size Cat ws n t r
    have ha : stepsBits.size (prev ++ z.1) + 2 = stepsBits.size prev + stepsBits.size z.1 :=
      listBitEncoding_size_append stepBits prev z.1
    change cupTraceB.size (prev ++ z.1, z.2) ≤ cupTraceB.size (prev, act) + 1024
    simp only [cupTraceB, prodBitEncoding_size] at hz ⊢
    omega

theorem trackedTick_trace_bound (ts : List (DTok P)) (n k : ℕ) :
    cupTraceB.size ((trackedTick Cat ws)^[k] (([], ts, n), [], 0)).2 ≤ 1024 * (k + 1) := by
  induction k with
  | zero =>
    change cupTraceB.size ([], 0) ≤ 1024
    decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply (trackedTick_trace_step Cat ws _).trans
    omega


end SymPlGH.Paper.Section14Record
