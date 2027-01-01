module

public import SymPlGH.Problem.Native.NativePortMarkWordRead
public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedCopyClosureValue

/-!
# Close the numbered input of an actual marked site circuit

Put the original marked point at the circuit's input vertex by
appending its literal word there. Once the current cancels, the
root becomes private in the same drawing. The original output
positions remain in their physical order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical BigOperators

variable {l r a : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A gadget whose last port carries a neutral current has a balanced last marked port. -/
theorem ResidueBoundaryGadget.lastMarkedPortBalanced_of_neutral
    {word : Fin (a+1) → Bool} (G : ResidueBoundaryGadget R word)
    (neutral : R.CurrentNeutral (word (Fin.last a)) (G.portCurrent (Fin.last a))) :
    G.LastMarkedPortBalanced := by
  constructor
  · intro v root
    rw [← G.typed (Fin.last a),ResidueBoundaryGadget.portCurrent,root] at neutral
    change (G.input.graph.val.leftDegree v : ZMod R.leftOrder) -
      ((G.input.leftMarks v).map R.left_grade).sum = 0 at neutral
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp neutral).symm
  · intro v root
    rw [← G.typed (Fin.last a),ResidueBoundaryGadget.portCurrent,root] at neutral
    change (G.input.graph.val.rightDegree v : ZMod R.rightOrder) -
      ((G.input.rightMarks v).map R.right_grade).sum = 0 at neutral
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp neutral).symm

namespace MarkedRectangularOperator

variable {side : Bool} {outside : Fin a → Bool} {incoming : R.PortCurrent}
    {outgoing : Fin a → R.PortCurrent}
    (body : MarkedRectangularOperator R (fun _ : Fin 1 => side) outside
      (fun _ => incoming) outgoing)

abbrev NumberedMarkedRootClosure.oldWord := operatorContour (fun _ : Fin 1 => side) outside
open NumberedMarkedRootClosure
abbrev NumberedMarkedRootClosure.first (a : ℕ) := Fin.castAdd a (0 : Fin 1).rev

theorem first_shore : oldWord (side := side) (outside := outside) (first a) = side :=
  Fin.append_left _ _ (0 : Fin 1).rev

variable (marks : List (ShoreMark P side))

def NumberedMarkedRootClosure.rootMarks := body.gadget.appendPortWord (first a)
  ((first_shore (side := side) (outside := outside)).symm ▸ marks)

abbrev NumberedMarkedRootClosure.cycle := (finAddFlip : Fin (1+a) ≃ Fin (a+1))

private theorem old_last :
    (cycle (a := a)).symm (Fin.last a) = first a := by
  have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
  rw [last]
  exact (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd (0 : Fin 1) a).symm

theorem old_output (i : Fin a) :
    (cycle (a := a)).symm (Fin.castAdd 1 i) = Fin.natAdd 1 i :=
  (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i 1).symm

def rotatedRoot := (rootMarks body marks).rotateMarkedBoundary (a := 1) (b := a)

private theorem wordCharge_reindex {u v : Bool} (h : u = v) (word : List (ShoreMark P v)) :
    ResidueBoundaryGadget.markWordCharge R u (h.symm ▸ word) =
      ResidueBoundaryGadget.markWordCharge R v word := by
  subst v
  rfl

variable (charge : shoreComponent R side incoming =
  -(EffectiveProduct.markGrade R side marks : ZMod (R.shoreOrder side)))

set_option backward.isDefEq.respectTransparency false in
include charge in
private theorem markedRoot_neutral :
    R.CurrentNeutral side ((rootMarks body marks).portCurrent (first a)) := by
  unfold rootMarks
  rw [ResidueBoundaryGadget.appendPortWord_current]
  have grade : ResidueBoundaryGadget.markWordCharge R
      (oldWord (side := side) (outside := outside) (first a))
      ((first_shore (side := side) (outside := outside)).symm ▸ marks) =
        ResidueBoundaryGadget.markWordCharge R side marks :=
    wordCharge_reindex (first_shore (side := side) (outside := outside)) marks
  rw [grade]
  have entry := body.entry (0 : Fin 1)
  change R.CurrentNeutral side (body.gadget.portCurrent (first a) + incoming) at entry
  cases side
  · change (body.gadget.portCurrent (first a)).1 + incoming.1 = 0 at entry
    change incoming.1 = -(((marks.map R.left_grade).sum : ℕ) : ZMod R.leftOrder) at charge
    change (body.gadget.portCurrent (first a)).1 - ((marks.map R.left_grade).sum : ℕ) = 0
    rw [charge,← sub_eq_add_neg] at entry
    exact entry
  · change (body.gadget.portCurrent (first a)).2 + incoming.2 = 0 at entry
    change incoming.2 = -(((marks.map R.right_grade).sum : ℕ) : ZMod R.rightOrder) at charge
    change (body.gadget.portCurrent (first a)).2 - ((marks.map R.right_grade).sum : ℕ) = 0
    rw [charge,← sub_eq_add_neg] at entry
    exact entry

include charge in
theorem root_balanced :
    (rotatedRoot body marks).LastMarkedPortBalanced := by
  apply ResidueBoundaryGadget.lastMarkedPortBalanced_of_neutral
  change R.CurrentNeutral ((oldWord (side := side) (outside := outside)) ((cycle (a := a)).symm (Fin.last a)))
    ((rotatedRoot body marks).portCurrent (Fin.last a))
  rw [rotatedRoot,ResidueBoundaryGadget.rotateMarkedBoundary_current,old_last,first_shore]
  exact markedRoot_neutral body marks charge

include charge in
def forgetRoot := (rotatedRoot body marks).forgetLastMarkedPort (root_balanced body marks charge)

theorem forgetRoot_word :
    ((oldWord (side := side) (outside := outside) ∘ (cycle (a := a)).symm) ∘ Fin.castAdd 1) ∘
        Fin.cast (Nat.zero_add a) =
      operatorContour (Fin.elim0 : Fin 0 → Bool) outside := by
  funext j
  have index : j = Fin.natAdd 0 (Fin.cast (Nat.zero_add a) j) := Fin.ext (by simp only [Fin.val_cast,Fin.val_natAdd,Nat.zero_add])
  conv_rhs => rw [index]
  rw [operatorContour,Fin.append_right]
  simp only [Function.comp_apply,old_output,oldWord,operatorContour,Fin.append_right]

include charge in
def markClosureBoundary : ResidueBoundaryGadget R
    (operatorContour (Fin.elim0 : Fin 0 → Bool) outside) :=
  forgetRoot_word ▸ (forgetRoot body marks charge).castMarkedBoundary (Nat.zero_add a)

private theorem castMarkWord_input {n : ℕ} {u v : Fin n → Bool} (eq : u = v)
    (G : ResidueBoundaryGadget R u) : (eq ▸ G : ResidueBoundaryGadget R v).input = G.input := by
  subst v
  rfl

include charge in
/-- Add the original marks, then hide the balanced root. The
result's exposed interval is exactly the old output interval. -/
def closeNumberedMarkedRoot : MarkedRectangularOperator R Fin.elim0 outside Fin.elim0 outgoing where
  gadget := markClosureBoundary body marks charge
  entry i := i.elim0
  exit i := by
    unfold markClosureBoundary
    rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.castMarkedBoundary_current]
    have idx : Fin.cast (Nat.zero_add a) (Fin.natAdd 0 i) = i :=
      Fin.ext (by simp only [Fin.val_cast,Fin.val_natAdd,Nat.zero_add])
    rw [idx]
    change R.CurrentNeutral (outside i) ((rotatedRoot body marks).portCurrent (Fin.castAdd 1 i) - outgoing i)
    unfold rotatedRoot
    rw [ResidueBoundaryGadget.rotateMarkedBoundary_current,old_output]
    unfold rootMarks
    rw [ResidueBoundaryGadget.appendPortWord_current_of_ne]
    · exact body.exit i
    · intro same
      have value := congrArg Fin.val same
      change 1 + i.val = 0 at value
      omega

/-- Closing a numbered root with marks appends the marks at the socket number of the first port. -/
theorem closeNumberedMarkedRoot_input :
    (closeNumberedMarkedRoot body marks charge).gadget.input =
      body.gadget.input.appendMarkWordAt side (localSocketNumber (body.gadget.ports (first a))).2 marks := by
  change (markClosureBoundary body marks charge).input = _
  unfold markClosureBoundary
  rw [castMarkWord_input]
  change (rootMarks body marks).input = _
  exact body.gadget.appendPortWord_input_at_number (first a) side first_shore marks

private theorem castMarkWord_port {n : ℕ} {u v : Fin n → Bool} (eq : u = v)
    (G : ResidueBoundaryGadget R u) (j : Fin n) :
    localSocketNumber ((eq ▸ G : ResidueBoundaryGadget R v).ports j) = localSocketNumber (G.ports j) := by
  subst v
  rfl

/-- The hidden input's number is removed from the boundary word,
and the exterior port addresses are the very same old ones. -/
theorem closeNumberedMarkedRoot_port (i : Fin a) :
    localSocketNumber ((closeNumberedMarkedRoot body marks charge).gadget.ports (Fin.natAdd 0 i)) =
      localSocketNumber (body.gadget.ports (Fin.natAdd 1 i)) := by
  change localSocketNumber ((markClosureBoundary body marks charge).ports _) = _
  unfold markClosureBoundary
  rw [castMarkWord_port]
  have idx : Fin.cast (Nat.zero_add a) (Fin.natAdd 0 i) = i :=
      Fin.ext (by simp only [Fin.val_cast,Fin.val_natAdd,Nat.zero_add])
  change localSocketNumber ((rotatedRoot body marks).ports (Fin.castAdd 1
    (Fin.cast (Nat.zero_add a) (Fin.natAdd 0 i)))) = _
  rw [idx]
  change localSocketNumber ((rootMarks body marks).ports ((cycle (a := a)).symm (Fin.castAdd 1 i))) = _
  rw [old_output]
  exact body.gadget.appendPortWord_ports_numbered _ _ _

private theorem rotate_close_pins (pins : Fin a → Fin l ⊕ Fin r) :
    operatorContour (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) pins ∘ Fin.cast (Nat.zero_add a).symm = pins := by
  funext j
  change operatorContour Fin.elim0 pins (Fin.cast (Nat.zero_add a).symm j) = pins j
  have equal : Fin.cast (Nat.zero_add a).symm j = Fin.natAdd 0 j :=
    Fin.ext (by simp only [Fin.val_cast,Fin.val_natAdd,Nat.zero_add])
  rw [equal,operatorContour,Fin.append_right]

private theorem rotate_old_pins (pins : Fin a → Fin l ⊕ Fin r) (colour : Fin l ⊕ Fin r) :
    Fin.append pins (fun _ : Fin 1 => colour) ∘ cycle =
      operatorContour (fun _ : Fin 1 => colour) pins := by
  funext j
  refine Fin.addCases (fun x => ?_) (fun x => ?_) j <;>
    simp only [Function.comp_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,
      operatorContour,Fin.append_left,Fin.append_right]

private theorem readMark_cast {u v : Bool} (h : u = v) (word : List (ShoreMark P v))
    (colour : Fin l ⊕ Fin r) (typed : shoreSide colour = v) :
    shoreWordValue P u (h.symm ▸ word) ⟨colour,typed.trans h.symm⟩ =
      shoreWordValue P v word ⟨colour,typed⟩ := by
  subst v
  rfl

/-- The number-preserving mark closure has precisely the table of
the placed marked-point state followed by the original circuit. -/
theorem closeNumberedMarkedRoot_table (pins : Fin a → Fin l ⊕ Fin r) :
    (closeNumberedMarkedRoot body marks charge).table pins Fin.elim0 =
      (closeMarkedPoint R side marks incoming charge body).table pins Fin.elim0 := by
  have read : (closeNumberedMarkedRoot body marks charge).table pins Fin.elim0 =
    (markClosureBoundary body marks charge).tensor (operatorContour Fin.elim0 pins) := rfl
  rw [read,closeMarkedPoint_table]
  unfold markClosureBoundary forgetRoot
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.castMarkedBoundary_tensor,
    rotate_close_pins,ResidueBoundaryGadget.forgetLastMarkedPort_tensor]
  unfold rotatedRoot
  simp_rw [ResidueBoundaryGadget.rotateMarkedBoundary_tensor,rotate_old_pins]
  let term (colour : Fin l ⊕ Fin r) := if typed : shoreSide colour = side then
    body.table pins (fun _ => colour) * shoreWordValue P side marks ⟨colour,typed⟩ else 0
  let fits (c : Fin l ⊕ Fin r) := shoreSide c = side
  let _ : DecidablePred fits := Classical.decPred fits
  calc
    _ = ∑ c, if fits c then term c else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      let old_pins := operatorContour (fun _ : Fin 1 => c) pins
      have atRoot : old_pins (first a) = c := Fin.append_left _ _ _
      have tag : oldWord (side := side) (outside := outside) (first a) = side := first_shore
      by_cases typed : fits c
      · rw [ite_eq_left typed]
        have atSite : shoreSide (old_pins (first a)) = oldWord (side := side) (outside := outside) (first a) := by
          rw [atRoot,tag]
          exact typed
        change (rootMarks body marks).tensor old_pins = term c
        unfold rootMarks term
        rw [dite_eq_left typed,ResidueBoundaryGadget.appendPortWord_tensor _ _ _ _ atSite]
        have same : shoreWordValue P (oldWord (side := side) (outside := outside) (first a))
            (tag.symm ▸ marks) ⟨old_pins (first a),atSite⟩ =
            shoreWordValue P side marks ⟨c,typed⟩ := by
          exact (readMark_cast tag marks _ (atSite.trans tag)).trans
            (congrArg (shoreWordValue P side marks) (Subtype.ext atRoot))
        rw [same]
        rfl
      · rw [ite_eq_right typed]
        change (rootMarks body marks).tensor old_pins = 0
        unfold ResidueBoundaryGadget.tensor
        exact ite_eq_right (fun good => typed ((congrArg shoreSide atRoot).symm.trans ((good (first a)).trans tag)))
    _ = ∑ c : Colour l r side, term c.val := SymPlGH.Core.finite_predicate_sum fits term
    _ = _ := by
      refine Finset.sum_congr (Finset.ext (fun x => by simp only [Finset.mem_univ])) ?_
      rintro ⟨c,typed⟩ _
      exact dite_eq_left typed

end MarkedRectangularOperator
end SymPlGH.TwoSorted
