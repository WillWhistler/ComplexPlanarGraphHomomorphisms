module

public import PlanarHom.RoutingMachinePrimitives
public import PlanarHom.ListDropMachines
public import PlanarHom.ListMutationMachines
public import PlanarHom.BinaryAdditionMachine
public import PlanarHom.ListDedupMachines
public import PlanarHom.ListFlattenMachines

/-!
# Write a measured contour graft or cap at its recorded cut

The record supplies the cut index, the number of consumed ports,
and the child row. The writer keeps the untouched original prefix
and suffix in order. The same program handles a two-port cap with
an empty inserted row.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

/-- A measured boundary edit consumes a given interval and inserts
its given child row at the same numerical position. -/
def writeBodyRoster (input : List ℕ × (ℕ × (ℕ × List ℕ))) : List ℕ :=
  input.1.take input.2.1 ++ (input.2.2.2 ++ input.1.drop (input.2.1 + input.2.2.1))

/-- The writer uses the framed list operations at binary indices. -/
theorem fp_writeBodyRoster :
    FP (BitEncoding.nat.list.prod (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat.list)))
      BitEncoding.nat.list writeBodyRoster := by
  let N := BitEncoding.nat
  let L := N.list
  let args := N.prod (N.prod L)
  let old := fp_fst L args
  let edit := fp_snd L args
  let cut := edit.comp (fp_fst N (N.prod L))
  let command := edit.comp (fp_snd N (N.prod L))
  let count := command.comp (fp_fst N L)
  let child := command.comp (fp_snd N L)
  let endIndex := (cut.pair count).comp BinaryArithmetic.fp_addition
  let front := (cut.pair old).comp (PositiveBlockProgram.fp_take N 0)
  let back := (endIndex.pair old).comp (ListDropMachines.fp_drop N 0)
  let suffix := (child.pair back).comp (ListMutationMachines.fp_append N)
  exact (front.pair suffix).comp (ListMutationMachines.fp_append N)

/-- The measured split is respected for any numbering of the
original names, including the empty child row of a cap. -/
theorem writeBodyRoster_at_originalCut {A : Type*} (name : A → ℕ)
    (front consumed back child : List A) :
    writeBodyRoster ((front ++ (consumed ++ back)).map name,front.length,consumed.length,child.map name) =
      (front ++ (child ++ back)).map name := by
  simp only [writeBodyRoster,List.map_append]
  have oldFront :
      (front.map name ++ (consumed.map name ++ back.map name)).take front.length = front.map name := by
    rw [List.take_append_of_le_length (by simp),← List.length_map name,List.take_length]
  have oldBack :
      (front.map name ++ (consumed.map name ++ back.map name)).drop (front.length + consumed.length) =
        back.map name := by
    rw [← List.append_assoc]
    have cut : front.length + consumed.length = (front.map name ++ consumed.map name).length := by simp
    rw [cut,List.drop_left]
  rw [oldFront,oldBack]

/-- Use the saved cuts to write a whole measured graft and cap sequence. -/
def writeBodyRosterSequence (input : List ℕ × List (ℕ × (ℕ × List ℕ))) : List ℕ :=
  input.2.foldl (fun old edit => writeBodyRoster (old,edit)) input.1

open ListFlattenMachines in
/-- Writing a body roster edit increases the payload size by at most the payload size of the edit's
    written list. -/
theorem writeBodyRoster_payload (old : List ℕ) (edit : ℕ × (ℕ × List ℕ)) :
    payloadSize BitEncoding.nat (writeBodyRoster (old,edit)) ≤
      payloadSize BitEncoding.nat old + payloadSize BitEncoding.nat edit.2.2 := by
  let survivors := old.take edit.1 ++ old.drop (edit.1+edit.2.1)
  have suffix : List.Sublist (old.drop (edit.1+edit.2.1)) (old.drop edit.1) := by
    rw [← List.drop_drop]
    exact List.drop_sublist ..
  have sublist : List.Sublist survivors old := by
    have kept := (List.Sublist.refl (old.take edit.1)).append suffix
    rwa [List.take_append_drop] at kept
  have paid := ListDedupMachines.payloadSize_sublist BitEncoding.nat sublist
  rw [show survivors = old.take edit.1 ++ old.drop (edit.1+edit.2.1) from rfl,payloadSize_append] at paid
  simp only [writeBodyRoster,payloadSize_append]
  omega

open ListFlattenMachines in
private theorem writeBodyRosterSequence_payload (old : List ℕ) (edits : List (ℕ × (ℕ × List ℕ))) :
    payloadSize BitEncoding.nat (writeBodyRosterSequence (old,edits)) ≤
      payloadSize BitEncoding.nat old + (edits.map (fun e => payloadSize BitEncoding.nat e.2.2)).sum := by
  induction edits generalizing old with
  | nil => simp [writeBodyRosterSequence]
  | cons e rest ih =>
    have later := ih (writeBodyRoster (old,e))
    have one := writeBodyRoster_payload old e
    simp only [writeBodyRosterSequence,List.foldl_cons,List.map_cons,List.sum_cons] at later ⊢
    omega

/-- A sequence of measured edits uses polynomial time in the
framed input. Intermediate rows have linear encoded size. -/
theorem fp_writeBodyRosterSequence :
    FP (BitEncoding.nat.list.prod (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat.list)).list)
      BitEncoding.nat.list writeBodyRosterSequence := by
  let N := BitEncoding.nat
  let L := N.list
  let E := N.prod (N.prod L)
  let bound : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  apply ListFoldMachines.fp_foldl E L (fun old edit => writeBodyRoster (old,edit)) fp_writeBodyRoster bound
  intro old edits i _
  let n := ((L.prod E.list).encode (old,edits)).length
  have nRead : n = 2*(L.encode old).length+(E.list.encode edits).length+1 :=
    BitEncoding.prod_length _ _ _
  have listRead : (edits.map (fun e => (E.encode e).length)).sum ≤ (E.list.encode edits).length := by
    have amount := ListFlattenMachines.payloadSize_le_word E edits
    rw [ListFlattenMachines.payloadSize_eq] at amount
    omega
  let charge (e : ℕ × (ℕ × List ℕ)) := ListFlattenMachines.payloadSize N e.2.2
  have paysChild (edit : ℕ × (ℕ × List ℕ)) :
      charge edit ≤ (E.encode edit).length := by
    have native := ListFlattenMachines.payloadSize_le_word N edit.2.2
    have whole := BitEncoding.prod_length N (N.prod L) edit
    have tail := BitEncoding.prod_length N L edit.2
    change (E.encode edit).length = _ at whole
    dsimp [charge,E,L] at native whole tail ⊢
    omega
  have sumBound : (edits.map charge).sum ≤ (edits.map (fun e => (E.encode e).length)).sum :=
    List.sum_le_sum (fun e _ => paysChild e)
  have takeBound := ListFlattenMachines.sum_take_le charge edits i
  have oldBound := ListFlattenMachines.payloadSize_le_word N old
  have thisBound := writeBodyRosterSequence_payload old (edits.take i)
  have payload :
      ListFlattenMachines.payloadSize N (writeBodyRosterSequence (old,edits.take i)) ≤ n := by
    change _ ≤ ListFlattenMachines.payloadSize N old + (List.map charge (edits.take i)).sum at thisBound
    dsimp [N,L] at thisBound oldBound nRead ⊢
    omega
  change (L.encode (writeBodyRosterSequence (old,edits.take i))).length ≤ bound.eval n
  simp only [bound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact (ListFlattenMachines.word_length_le_payload N _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 payload) 1)

end SymPlGH
