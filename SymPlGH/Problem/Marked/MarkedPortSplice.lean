module

public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue
public import SymPlGH.Problem.Marked.MarkedSeamCurrent

/-!
# Splice an actual marked patch at one boundary site

Only the selected site is identified and summed. The patch
occupies its interval between the original preceding and following
ports. The seam checks the two literal compensated currents.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
local notation "Colour" => Fin l ⊕ Fin r
local notation "pin" x => (fun _ : Fin 1 => x)

private theorem rotatedRead {X : Type} (u : Fin a → X) (v : Fin b → X) :
    Fin.append v u ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)) = Fin.append u v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,
      Fin.append_right,Fin.append_left]

theorem MarkedPortSplice.rotatedWord {X : Type} (u : Fin a → X) (v : Fin b → X) :
    Fin.append u v ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm = Fin.append v u := by
  rw [← rotatedRead u v]
  funext i
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
open MarkedPortSplice

/-- Move an entire final interval to the front of the contour. -/
def rotateMarkedBlocks {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u v)) :
    ResidueBoundaryGadget R (Fin.append v u) :=
  rotatedWord u v ▸ G.rotateMarkedBoundary

/-- Rotating the marked blocks swaps the tensor arguments. -/
theorem rotateMarkedBlocks_tensor {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u v)) (x : Fin a → Colour) (y : Fin b → Colour) :
    G.rotateMarkedBlocks.tensor (Fin.append y x) = G.tensor (Fin.append x y) := by
  rw [rotateMarkedBlocks,castMarkedWord_tensor,rotateMarkedBoundary_tensor,rotatedRead]

/-- Rotating the marked blocks swaps the currents. -/
theorem rotateMarkedBlocks_current {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u v)) (i : Fin (b+a)) :
    G.rotateMarkedBlocks.portCurrent i = G.portCurrent ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i) := by
  rw [rotateMarkedBlocks,castMarkedWord_current,rotateMarkedBoundary_current]

/-- The port currents of the rotated blocks are those of the second block followed by those of the
    first. -/
theorem rotateMarkedBlocks_portCurrent {u : Fin a → Bool} {v : Fin b → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u v)) :
    G.rotateMarkedBlocks.portCurrent =
      Fin.append (G.portCurrent ∘ Fin.natAdd a) (G.portCurrent ∘ Fin.castAdd b) := by
  funext i
  rw [G.rotateMarkedBlocks_current]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    congr 1
    exact (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd j a).symm
  · rw [Fin.append_right]
    congr 1
    exact (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j b).symm

def leftAssociate {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u (Fin.append v w))) :
    ResidueBoundaryGadget R (Fin.append (Fin.append u v) w) :=
  (Fin.append_assoc u v w).symm ▸ G.castMarkedBoundary (Nat.add_assoc a b c)

private theorem leftAssociate_tensor {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u (Fin.append v w)))
    (x : Fin a → Colour) (y : Fin b → Colour) (z : Fin c → Colour) :
    G.leftAssociate.tensor (Fin.append (Fin.append x y) z) = G.tensor (Fin.append x (Fin.append y z)) := by
  rw [leftAssociate,castMarkedWord_tensor,castMarkedBoundary_tensor,Fin.append_assoc x y z]
  congr 1

private theorem leftAssociate_current {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    (G : ResidueBoundaryGadget R (Fin.append u (Fin.append v w))) (i : Fin ((a+b)+c)) :
    G.leftAssociate.portCurrent i = G.portCurrent (Fin.cast (Nat.add_assoc a b c) i) := by
  rw [leftAssociate,castMarkedWord_current,castMarkedBoundary_current]

theorem associate_word {X : Type} (u : Fin a → X) (v : Fin b → X) (w : Fin c → X) :
    Fin.append (Fin.append u v) w ∘ Fin.cast (Nat.add_assoc a b c).symm =
      Fin.append u (Fin.append v w) := by
  rw [Fin.append_assoc]
  funext i
  simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]

def rightAssociate {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    (G : ResidueBoundaryGadget R (Fin.append (Fin.append u v) w)) :
    ResidueBoundaryGadget R (Fin.append u (Fin.append v w)) :=
  associate_word u v w ▸ G.castMarkedBoundary (Nat.add_assoc a b c).symm

private theorem rightAssociate_tensor {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    (G : ResidueBoundaryGadget R (Fin.append (Fin.append u v) w))
    (x : Fin a → Colour) (y : Fin b → Colour) (z : Fin c → Colour) :
    G.rightAssociate.tensor (Fin.append x (Fin.append y z)) = G.tensor (Fin.append (Fin.append x y) z) := by
  rw [rightAssociate,castMarkedWord_tensor,castMarkedBoundary_tensor]
  exact congrArg G.tensor (Fin.append_assoc x y z).symm

private theorem rightAssociate_current {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    (G : ResidueBoundaryGadget R (Fin.append (Fin.append u v) w)) (i : Fin (a+(b+c))) :
    G.rightAssociate.portCurrent i = G.portCurrent (Fin.cast (Nat.add_assoc a b c).symm i) := by
  rw [rightAssociate,castMarkedWord_current,castMarkedBoundary_current]

variable {left : Fin a → Bool} {right : Fin b → Bool} {between : Fin c → Bool} {side : Bool}
  (G : ResidueBoundaryGadget R (Fin.append left (Fin.append (pin side) right)))
  (H : ResidueBoundaryGadget R (Fin.append (between ∘ Fin.rev) (pin side)))

abbrev MarkedPortSplice.siteIndex (a b : ℕ) : Fin (a+(1+b)) := Fin.natAdd a (Fin.castAdd b (0 : Fin 1))

def cutAtSite : ResidueBoundaryGadget R (Fin.append (Fin.append right left) (pin side)) :=
  G.leftAssociate.rotateMarkedBlocks.leftAssociate

private theorem cutAtSite_current :
    G.cutAtSite.portCurrent (Fin.natAdd (b+a) (0 : Fin 1)) = G.portCurrent (siteIndex a b) := by
  rw [cutAtSite,leftAssociate_current,rotateMarkedBlocks_current,leftAssociate_current]
  congr 1
  have move : Fin.cast (Nat.add_assoc b a 1) (Fin.natAdd (b+a) (0 : Fin 1)) =
      Fin.natAdd b (Fin.natAdd a (0 : Fin 1)) := rfl
  rw [move]
  have flip : (finAddFlip : Fin ((a+1)+b) ≃ Fin (b+(a+1))).symm
      (Fin.natAdd b (Fin.natAdd a (0 : Fin 1))) = Fin.castAdd b (Fin.natAdd a (0 : Fin 1)) :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd _ _).symm
  rw [flip]
  rfl

private theorem cutAtSite_tensor (x : Fin a → Colour) (y : Fin b → Colour) (z : Colour) :
    G.cutAtSite.tensor (Fin.append (Fin.append y x) (pin z)) =
      G.tensor (Fin.append x (Fin.append (pin z) y)) := by
  rw [cutAtSite,leftAssociate_tensor,rotateMarkedBlocks_tensor,leftAssociate_tensor]

theorem splice_typed (j : Fin 1) :
    Fin.append (Fin.append right left) (pin side) (Fin.natAdd (b+a) j) =
      Fin.append (between ∘ Fin.rev) (pin side) (Fin.natAdd c j) := by
  simp only [Fin.append_right]

variable (balanced : R.CurrentNeutral side
  (G.portCurrent (siteIndex a b) + H.portCurrent (Fin.natAdd c (0 : Fin 1))))

include balanced in
theorem splice_legal : G.cutAtSite.MarkedSeamLaw H := by
  apply G.cutAtSite.markedSeamLaw_of_portCurrents H
  intro j
  have atZero : j = 0 := Subsingleton.elim _ _
  subst j
  simpa only [Fin.append_right, G.cutAtSite_current] using balanced

theorem spliced_word :
    boundarySeamWord (Fin.append (Fin.append right left) (pin side))
      (Fin.append (between ∘ Fin.rev) (pin side)) =
      Fin.append (Fin.append right left) between := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [boundarySeamWord,Fin.append_left,Fin.append_right,Function.comp_apply,Fin.rev_rev]

def cutSplice : ResidueBoundaryGadget R (Fin.append (Fin.append right left) between) :=
  spliced_word ▸ G.cutAtSite.joinMarkedSeam H splice_typed (G.splice_legal H balanced)

/-- Identify exactly the one site of the host with the last site
of the patch. The latter's other ports read in reverse contour order. -/
def spliceMarkedPort : ResidueBoundaryGadget R (Fin.append left (Fin.append between right)) :=
  (G.cutSplice H balanced).rightAssociate.rotateMarkedBlocks.rightAssociate

/-- The surviving pins have their original orders on both sides.
The single common site is summed with precisely the two old tables. -/
theorem spliceMarkedPort_tensor (x : Fin a → Colour) (y : Fin b → Colour) (z : Fin c → Colour) :
    (G.spliceMarkedPort H balanced).tensor (Fin.append x (Fin.append z y)) =
      ∑ k : Colour, G.tensor (Fin.append x (Fin.append (pin k) y)) *
        H.tensor (Fin.append (z ∘ Fin.rev) (pin k)) := by
  rw [spliceMarkedPort,rightAssociate_tensor,rotateMarkedBlocks_tensor,rightAssociate_tensor]
  rw [cutSplice,castMarkedWord_tensor,joinMarkedSeam_tensor,boundarySeamContraction]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Colour) _ _ ?_
  intro k
  have one : k = (pin (k 0)) := funext fun j => congrArg k (Subsingleton.elim j 0)
  have front : (fun i : Fin (b+a) => Fin.append (Fin.append y x) z (Fin.castAdd c i)) =
      Fin.append y x := funext (Fin.append_left _ _)
  have patch : (fun j : Fin c => Fin.append (Fin.append y x) z (Fin.natAdd (b+a) j.rev)) =
      z ∘ Fin.rev := funext fun j => Fin.append_right _ _ j.rev
  rw [front,patch,one,G.cutAtSite_tensor]
  rfl

/-- In particular the active port of any following patch reads
its original compensated current. -/
theorem spliceMarkedPort_patchCurrent (i : Fin c) :
    (G.spliceMarkedPort H balanced).portCurrent (Fin.natAdd a (Fin.castAdd b i)) =
      H.portCurrent (Fin.castAdd 1 i.rev) := by
  rw [spliceMarkedPort,rightAssociate_current,rotateMarkedBlocks_current,rightAssociate_current]
  have reorganize : Fin.cast (Nat.add_assoc a c b).symm (Fin.natAdd a (Fin.castAdd b i)) =
      Fin.castAdd b (Fin.natAdd a i) := rfl
  have cut : (finAddFlip : Fin (b+(a+c)) ≃ Fin ((a+c)+b)).symm (Fin.castAdd b (Fin.natAdd a i)) =
      Fin.natAdd b (Fin.natAdd a i) :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd _ _).symm
  have address : Fin.cast (Nat.add_assoc b a c).symm (Fin.natAdd b (Fin.natAdd a i)) =
      Fin.natAdd (b+a) i := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_assoc]
  rw [reorganize,cut,address,cutSplice,castMarkedWord_current,joinMarkedSeam_portCurrent,
    boundarySeamWord,Fin.append_right]

private theorem cutAtSite_rightCurrent (i : Fin b) :
    G.cutAtSite.portCurrent (Fin.castAdd 1 (Fin.castAdd a i)) =
      G.portCurrent (Fin.natAdd a (Fin.natAdd 1 i)) := by
  rw [cutAtSite,leftAssociate_current]
  have index : Fin.cast (Nat.add_assoc b a 1) (Fin.castAdd 1 (Fin.castAdd a i)) = Fin.castAdd (a+1) i := rfl
  rw [index,rotateMarkedBlocks_current]
  have moved : (finAddFlip : Fin ((a+1)+b) ≃ Fin (b+(a+1))).symm
      (Fin.castAdd (a+1) i) = Fin.natAdd (a+1) i :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i (a+1)).symm
  rw [moved,leftAssociate_current]
  congr 1
  apply Fin.ext
  simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_assoc]

/-- The host interval after the spliced site keeps its original
physical currents, independently of the selected patch. -/
theorem spliceMarkedPort_rightCurrent (i : Fin b) :
    (G.spliceMarkedPort H balanced).portCurrent (Fin.natAdd a (Fin.natAdd c i)) =
      G.portCurrent (Fin.natAdd a (Fin.natAdd 1 i)) := by
  rw [spliceMarkedPort,rightAssociate_current]
  have join : Fin.cast (Nat.add_assoc a c b).symm (Fin.natAdd a (Fin.natAdd c i)) = Fin.natAdd (a+c) i := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_assoc]
  rw [join,rotateMarkedBlocks_current]
  have move : (finAddFlip : Fin (b+(a+c)) ≃ Fin ((a+c)+b)).symm (Fin.natAdd (a+c) i) =
      Fin.castAdd (a+c) i := (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd i (a+c)).symm
  rw [move,rightAssociate_current]
  have index : Fin.cast (Nat.add_assoc b a c).symm (Fin.castAdd (a+c) i) = Fin.castAdd c (Fin.castAdd a i) := rfl
  rw [index,cutSplice,castMarkedWord_current,joinMarkedSeam_portCurrent,boundarySeamWord,Fin.append_left,
    cutAtSite_rightCurrent]


private theorem cutAtSite_leftCurrent (i : Fin a) :
    G.cutAtSite.portCurrent (Fin.castAdd 1 (Fin.natAdd b i)) =
      G.portCurrent (Fin.castAdd (1+b) i) := by
  rw [cutAtSite,leftAssociate_current]
  have index : Fin.cast (Nat.add_assoc b a 1) (Fin.castAdd 1 (Fin.natAdd b i)) =
      Fin.natAdd b (Fin.castAdd 1 i) := rfl
  rw [index,rotateMarkedBlocks_current]
  have moved : (finAddFlip : Fin ((a+1)+b) ≃ Fin (b+(a+1))).symm
      (Fin.natAdd b (Fin.castAdd 1 i)) = Fin.castAdd b (Fin.castAdd 1 i) :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd _ _).symm
  rw [moved,leftAssociate_current]
  rfl

/-- The host interval before the spliced site keeps the
current at each of its original ports. -/
theorem spliceMarkedPort_leftCurrent (i : Fin a) :
    (G.spliceMarkedPort H balanced).portCurrent (Fin.castAdd (c+b) i) =
      G.portCurrent (Fin.castAdd (1+b) i) := by
  rw [spliceMarkedPort,rightAssociate_current]
  have join : Fin.cast (Nat.add_assoc a c b).symm (Fin.castAdd (c+b) i) =
      Fin.castAdd b (Fin.castAdd c i) := rfl
  rw [join,rotateMarkedBlocks_current]
  have moved : (finAddFlip : Fin (b+(a+c)) ≃ Fin ((a+c)+b)).symm
      (Fin.castAdd b (Fin.castAdd c i)) = Fin.natAdd b (Fin.castAdd c i) :=
    (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd _ _).symm
  rw [moved,rightAssociate_current]
  have index : Fin.cast (Nat.add_assoc b a c).symm (Fin.natAdd b (Fin.castAdd c i)) =
      Fin.castAdd c (Fin.natAdd b i) := rfl
  rw [index,cutSplice,castMarkedWord_current,joinMarkedSeam_portCurrent,
    boundarySeamWord,Fin.append_left,cutAtSite_leftCurrent]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
