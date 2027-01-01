module

public import SymPlGH.Problem.Ordered.OrderedGraphDisk
public import SymPlGH.Bridge.Palette.PaletteOrdinaryResidualContour

/-!
# Closing the residual edges of an ordered graph disk

The boundary carries both positions of every residual wire. The
noncrossing matching admits a sequence of adjacent caps. Each cap
sums exactly the colour assigned to the removed occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.NoncrossingBouquet
open SymPlGH.Bridge
open scoped Classical

variable {C K : Type} [Fintype C] [Field K]
  {conjugate : K →+* K} {tables : Set (Matrix C C K)}

/-- The closed colouring sum over the residual wire colours. -/
def residualContourValue {E : Type} [Fintype E] [DecidableEq E] (ports : List (Dart E))
    (D : OrderedGraphDisk conjugate tables ports.length) : K :=
  ∑ assignment : E → C, D.tensor (contourAssignment ports (assignment ∘ Prod.fst))

private theorem cap_residual_pair {E : Type} [Fintype E] [DecidableEq E]
    (front back : List (Dart E)) (selected : Dart E)
    (nodup : (front ++ selected :: (selected.1,!selected.2) :: back).Nodup)
    (D : OrderedGraphDisk conjugate tables
      (front ++ selected :: (selected.1,!selected.2) :: back).length) :
    let word := front ++ selected :: (selected.1,!selected.2) :: back
    let rest := eraseOccurrence selected.1 word
    ∃ capped : OrderedGraphDisk conjugate tables rest.length,
      residualContourValue rest capped = residualContourValue word D := by
  let word := front ++ selected :: (selected.1,!selected.2) :: back
  let rest := eraseOccurrence selected.1 word
  let width := split_contour_pair_count front back selected
  have surviving : rest.map (remainingLift selected.1) = front ++ back :=
    eraseOccurrence_decomposition word nodup selected front back rfl
  have count : rest.length = front.length + back.length := by
    simpa only [List.length_append,List.length_map] using congrArg List.length surviving
  let chosen := D.castPortCount width
  let capped := chosen.capAdjacent (a := front.length) (b := back.length)
  refine ⟨capped.castPortCount count.symm,?_⟩
  let split := Equiv.funSplitAt selected.1 C
  let read (assignment : E → C) := D.tensor (contourAssignment word (assignment ∘ Prod.fst))
  unfold residualContourValue
  change _ = ∑ assignment, read assignment
  rw [← split.symm.sum_comp read, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr (by ext; simp)
  intro other _
  rw [OrderedGraphDisk.tensor_castPortCount]
  let pins := contourAssignment rest (other ∘ Prod.fst) ∘ Fin.cast count.symm
  let left := pins ∘ Fin.castAdd back.length
  let right := pins ∘ Fin.natAdd front.length
  change capped.tensor pins = _
  have appendPins : Fin.append left right = pins := Fin.append_castAdd_natAdd
  rw [← appendPins, OrderedGraphDisk.tensor_capAdjacent]
  apply Finset.sum_congr rfl
  intro colour _
  let original := split.symm (colour,other)
  have atSelected : original selected.1 = colour := by
    simp [original,split,Equiv.funSplitAt,Equiv.piSplitAt]
  have keeps : other ∘ Prod.fst = (original ∘ Prod.fst) ∘ remainingLift selected.1 := by
    funext a
    simp [original,split,Equiv.funSplitAt,Equiv.piSplitAt,remainingLift,a.1.property]
  have values : pins =
      Fin.append (contourAssignment front (original ∘ Prod.fst))
        (contourAssignment back (original ∘ Prod.fst)) := by
    unfold pins
    rw [keeps]
    exact contourAssignment_survivors rest (remainingLift selected.1) front back surviving count _
  have leftValue : left = contourAssignment front (original ∘ Prod.fst) := by
    funext i
    exact (congrFun values (Fin.castAdd back.length i)).trans (Fin.append_left _ _ _)
  have rightValue : right = contourAssignment back (original ∘ Prod.fst) := by
    funext i
    exact (congrFun values (Fin.natAdd front.length i)).trans (Fin.append_right _ _ _)
  have constant : (![colour,colour] : Fin 2 → C) = fun _ => colour := by
    funext i
    fin_cases i <;> rfl
  have ordered := contourAssignment_splitPair front back selected (original ∘ Prod.fst)
  have exactPins :
      Fin.append left (Fin.append (fun _ : Fin 2 => colour) right) ∘ Fin.cast width =
        contourAssignment word (original ∘ Prod.fst) := by
    funext i
    have h := congrFun ordered (Fin.cast width i)
    simpa only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self,atSelected,
      leftValue,rightValue,constant] using h.symm
  change chosen.tensor (Fin.append left (Fin.append (fun _ : Fin 2 => colour) right)) =
    read original
  simp only [chosen,OrderedGraphDisk.tensor_castPortCount,exactPins,read]

private theorem exists_closedDisk_of_noncrossing_aux (length : ℕ) :
    ∀ (E : Type) [Fintype E] [DecidableEq E] (ports : List (Dart E)),
    ports.length = length → ports.Nodup → (∀ a, a ∈ ports) →
    (∀ e f : E, e ≠ f → PortNoncrossing
      (ports.idxOf (e,true)) (ports.idxOf (e,false))
      (ports.idxOf (f,true)) (ports.idxOf (f,false))) →
    ∀ D : OrderedGraphDisk conjugate tables ports.length,
    ∃ closed : OrderedGraphDisk conjugate tables 0,
      closed.tensor Fin.elim0 = residualContourValue ports D := by
  induction length using Nat.strong_induction_on with
  | ind length ih =>
    intro E _ _ ports len nodup full noncrossing D
    by_cases nonempty : Nonempty E
    · let _ : Nonempty E := nonempty
      obtain ⟨selected,front,back,rfl⟩ := exists_adjacent_reverse_pair ports nodup full noncrossing
      let word := front ++ selected :: (selected.1,!selected.2) :: back
      let rest := eraseOccurrence selected.1 word
      obtain ⟨next,closedValue⟩ := cap_residual_pair front back selected nodup D
      have size : rest.length + 2 = length :=
        (eraseOccurrence_length word nodup selected front back rfl).trans len
      obtain ⟨closed,value⟩ := ih rest.length (by omega) {e : E // e ≠ selected.1}
        rest rfl (eraseOccurrence_nodup selected.1 word nodup)
        (eraseOccurrence_full selected.1 word full)
        (eraseOccurrence_noncrossing selected.1 word nodup full noncrossing) next
      exact ⟨closed,value.trans closedValue⟩
    · cases ports with
      | cons selected rest => exact (nonempty ⟨selected.1⟩).elim
      | nil =>
        let _ : IsEmpty E := ⟨fun e => nonempty ⟨e⟩⟩
        refine ⟨D,?_⟩
        unfold residualContourValue
        rw [show (Finset.univ : Finset (E → C)) = {default} from Finset.univ_unique,
          Finset.sum_singleton]
        apply congrArg D.tensor
        funext i
        exact Fin.elim0 i

/-- Every noncrossing residual contour closes to an actual disk with
the exact residual colouring sum and a certified contraction. -/
theorem exists_closedDisk_of_noncrossing {E : Type} [Fintype E] [DecidableEq E]
    (ports : List (Dart E)) (nodup : ports.Nodup) (full : ∀ a, a ∈ ports)
    (noncrossing : ∀ e f : E, e ≠ f → PortNoncrossing
      (ports.idxOf (e,true)) (ports.idxOf (e,false))
      (ports.idxOf (f,true)) (ports.idxOf (f,false)))
    (D : OrderedGraphDisk conjugate tables ports.length) :
    ∃ closed : OrderedGraphDisk conjugate tables 0,
      closed.tensor Fin.elim0 = residualContourValue ports D :=
  exists_closedDisk_of_noncrossing_aux ports.length E ports rfl nodup full noncrossing D

end SymPlGH
