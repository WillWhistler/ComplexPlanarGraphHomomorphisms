module

public import SymPlGH.Problem.Measured.MeasuredBodyRosterWriter
public import PlanarHom.FiniteCycleSublistCuts
public import PlanarHom.GraphComponentMachines
public import PlanarHom.ListContextFilterMachines
public import PlanarHom.ListDecompositionMachines
public import PlanarHom.BinaryDivisionMachine
public import PlanarHom.BinarySubtractionMachine

/-!
# Read a body graft from the original numbered rotations

Each occurrence has two consecutive port numbers. A graft reads the
new owner's row by the mate number and cuts it there, preserving the
order of both pieces. The parent cut is looked up by its original port.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

abbrev NumberedBodyGraft.N := BitEncoding.nat
open NumberedBodyGraft
abbrev NumberedBodyGraft.L := N.list
abbrev NumberedBodyGraft.Rows := L.list

/-- Number the two ports of an occurrence consecutively. -/
def bodyDartNumber (edge : ℕ) (side : Bool) : ℕ := 2 * edge + (if side then 1 else 0)

/-- Switch the side of the same numbered occurrence. -/
def bodyDartMate (d : ℕ) : ℕ := d - d % 2 + (1 - d % 2)

/-- The body dart number of edge `e` divided by two is `e`. -/
@[simp] theorem bodyDartNumber_edge (e : ℕ) (s : Bool) : bodyDartNumber e s / 2 = e := by
  cases s
  · simp [bodyDartNumber]
  · unfold bodyDartNumber
    simp only [ite_true]
    omega

/-- The body dart mate of the dart numbered `(e, s)` is the dart numbered `(e, not s)`. -/
@[simp] theorem bodyDartMate_number (e : ℕ) (s : Bool) :
    bodyDartMate (bodyDartNumber e s) = bodyDartNumber e (!s) := by
  cases s <;> simp [bodyDartMate,bodyDartNumber]

/-- Binary arithmetic finds the mate using the same occurrence bits. -/
theorem fp_bodyDartMate : FP N N bodyDartMate := by
  let modTwo := ((fp_id N).pair (fp_const N N 2)).comp
    (BinaryArithmetic.fp_division.comp (fp_snd N N))
  let even := ((fp_id N).pair modTwo).comp BinaryArithmetic.fp_subtraction
  let flipped := ((fp_const N N 1).pair modTwo).comp BinaryArithmetic.fp_subtraction
  exact (even.pair flipped).comp BinaryArithmetic.fp_addition

/-- Recut the original cyclic row at the first retained port. -/
def recutBodyRow (input : ℕ × List ℕ) : List ℕ :=
  let cursor := input.2.idxOf input.1
  input.2.drop cursor ++ input.2.take cursor

/-- Remove the incoming mate and read the remaining row in cyclic order. -/
def bodyRowAfterMate (input : ℕ × List ℕ) : List ℕ :=
  let cursor := input.2.idxOf input.1
  input.2.drop (cursor + 1) ++ input.2.take cursor

/-- Both pieces are selected by the same binary index. -/
theorem fp_bodyRowAfterMate : FP (N.prod L) L bodyRowAfterMate := by
  let cursor := GraphComponentMachines.fp_index
  let row := fp_snd N L
  let following := (cursor.pair (fp_const (N.prod L) N 1)).comp BinaryArithmetic.fp_addition
  let suffix := (following.pair row).comp (ListDropMachines.fp_drop N 0)
  let before := (cursor.pair row).comp (PositiveBlockProgram.fp_take N 0)
  exact (suffix.pair before).comp (ListMutationMachines.fp_append N)

/-- Read the complete row starting at the named cap. -/
theorem fp_recutBodyRow : FP (N.prod L) L recutBodyRow := by
  let cursor := GraphComponentMachines.fp_index
  let row := fp_snd N L
  let suffix := (cursor.pair row).comp (ListDropMachines.fp_drop N 0)
  let before := (cursor.pair row).comp (PositiveBlockProgram.fp_take N 0)
  exact (suffix.pair before).comp (ListMutationMachines.fp_append N)

private theorem bodyRow_pieces (a : ℕ) (front back : List ℕ)
    (unique : (front ++ a :: back).Nodup) :
    (front ++ a :: back).idxOf a = front.length ∧
    (front ++ a :: back).take front.length = front ∧ (front ++ a :: back).drop front.length = a :: back := by
  refine ⟨FiniteCycleSublistCuts.idxOf_split unique rfl,?_,?_⟩
  · rw [List.take_append_of_le_length le_rfl,List.take_length]
  · exact List.drop_left

/-- The new gap is the original gap preceding the named port. -/
theorem recutBodyRow_at (a : ℕ) (front back : List ℕ) (unique : (front ++ a :: back).Nodup) :
    recutBodyRow (a,front ++ a :: back) = a :: (back ++ front) := by
  simp only [recutBodyRow]
  rw [(bodyRow_pieces a front back unique).1,(bodyRow_pieces a front back unique).2.1,
    (bodyRow_pieces a front back unique).2.2,List.cons_append]

/-- The two pieces of the child are traversed from the original
incoming mate towards its printed successor. -/
theorem bodyRowAfterMate_at (a : ℕ) (front back : List ℕ) (unique : (front ++ a :: back).Nodup) :
    bodyRowAfterMate (a,front ++ a :: back) = back ++ front := by
  simp only [bodyRowAfterMate]
  rw [(bodyRow_pieces a front back unique).1,(bodyRow_pieces a front back unique).2.1,
    ← List.drop_drop,(bodyRow_pieces a front back unique).2.2]
  rfl

/-- The row containing a literal dart is found by a membership scan. -/
def numberedBodyOwnerRow (input : ℕ × List (List ℕ)) : List ℕ :=
  (input.2.filter (fun row => decide (input.1 ∈ row))).headD []

/-- Computing the numbered body owner row is in polynomial time. -/
theorem fp_numberedBodyOwnerRow : FP (N.prod Rows) L numberedBodyOwnerRow :=
  (ListContextFilterMachines.fp_filterWithContext N L _ GraphComponentMachines.fp_mem).comp
    (ListDecompositionMachines.fp_headD L [])

/-- A rotation table has only one owner row for any given dart. -/
theorem numberedBodyOwnerRow_at (a : ℕ) (pre : List (List ℕ)) (row : List ℕ) (post : List (List ℕ)) (present : a ∈ row)
    (earlierAbsent : ∀ previous ∈ pre, a ∉ previous) :
    numberedBodyOwnerRow (a,pre ++ row :: post) = row := by
  have filtered : pre.filter (fun previous => decide (a ∈ previous)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro previous inFilter
    have reads := List.mem_filter.mp inFilter
    exact earlierAbsent previous reads.1 (of_decide_eq_true reads.2)
  unfold numberedBodyOwnerRow
  simp [List.filter_append,filtered,present]

/-- Find the first parent port of the selected forest in the current row. -/
def numberedBodyForestPorts (input : List ℕ × List ℕ) : List ℕ :=
  input.2.filter (fun d => decide (d/2 ∈ input.1))

/-- Computing the numbered body forest ports is in polynomial time. -/
theorem fp_numberedBodyForestPorts : FP (L.prod L) L numberedBodyForestPorts := by
  let d := fp_snd L N
  let edge := (d.pair (fp_const (L.prod N) N 2)).comp
    (BinaryArithmetic.fp_division.comp (fp_fst N N))
  exact ListContextFilterMachines.fp_filterWithContext L N _
    ((edge.pair (fp_fst L N)).comp GraphComponentMachines.fp_mem)

abbrev GraftArgs := L.prod (Rows.prod N)
abbrev NumberedBodyGraft.Edit := N.prod (N.prod L)

/-- One original parent dart suffices to emit the measured roster edit.
The child's row is recovered from the full original rotation table. -/
def numberedBodyGraft (input : List ℕ × (List (List ℕ) × ℕ)) : ℕ × (ℕ × List ℕ) :=
  let d := input.2.2
  let mate := bodyDartMate d
  (input.1.idxOf d,1,bodyRowAfterMate (mate,numberedBodyOwnerRow (mate,input.2.1)))

/-- Computing the numbered body graft edit is in polynomial time. -/
theorem fp_numberedBodyGraft : FP GraftArgs Edit numberedBodyGraft := by
  let parent := fp_fst L (Rows.prod N)
  let original := (fp_snd L (Rows.prod N)).comp (fp_fst Rows N)
  let d := (fp_snd L (Rows.prod N)).comp (fp_snd Rows N)
  let mate := d.comp fp_bodyDartMate
  let cut := (d.pair parent).comp GraphComponentMachines.fp_index
  let localRow := (mate.pair original).comp fp_numberedBodyOwnerRow
  let child := (mate.pair localRow).comp fp_bodyRowAfterMate
  exact cut.pair ((fp_const GraftArgs N 1).pair child)

end SymPlGH
