module

public import SymPlGH.Problem.Marked.MarkedOrderedSiteArms
public import SymPlGH.Problem.Marked.MarkedPortSplice

/-!
# Retain the charged centre of an ordered marked arc

The actual ordered incidence and reader arms are gathered at a
boundary vertex. The centre carries their total compensated
current and stays pinned for a passage. All exterior ports keep
their own charges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The gathered root keeps the sum of the port currents in its
shore modulus, whether or not that sum is neutral. -/
theorem gatherMarkedCopy_current_sum {word : Fin (a+(b+1)) → Bool}
    (G : ResidueBoundaryGadget R word) (side : Bool)
    (typedTail : ∀ j : Fin (b+1), word (Fin.natAdd a j) = side) :
    R.CurrentNeutral side
      ((G.gatherMarkedCopy side typedTail).portCurrent (Fin.last a) -
        ∑ j : Fin (b+1), G.portCurrent (Fin.natAdd a j)) := by
  let J := G.gatherMarkedCopy side typedTail
  have shore : shoreSide (J.ports (Fin.last a)) = side := by
    have reads := J.typed (Fin.last a)
    have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
    simpa only [copyGatherWord,last,Fin.append_right] using reads
  let curr (j : Fin (b+1)) := G.portCurrent (Fin.natAdd a j)
  cases side
  · rcases h : J.ports (Fin.last a) with i | i
    · have sum :
          (∑ j, curr j).1 = ∑ j, (curr j).1 :=
        map_sum (AddMonoidHom.fst (ZMod R.leftOrder) (ZMod R.rightOrder)) curr Finset.univ
      change (J.portCurrent (Fin.last a)).1 - (∑ j, curr j).1 = 0
      rw [sum,sub_eq_zero]
      unfold portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
      rw [h]
      have reads := G.gatherMarkedCopy_leftCurrent false typedTail i h
      simpa only [J,curr,portCurrent,ResiduePalette.vertexCurrent,ResiduePalette.currentAt,
        G.copy_gather_input_degree,copyGatherInputLeftRows,orderedPortVertexEquiv_inl,boundaryVertexDegree,Sum.elim_inl,Sum.elim_inr] using reads
    · rw [h] at shore
      cases shore
  · rcases h : J.ports (Fin.last a) with i | i
    · rw [h] at shore
      cases shore
    · have sum :
          (∑ j, curr j).2 = ∑ j, (curr j).2 :=
        map_sum (AddMonoidHom.snd (ZMod R.leftOrder) (ZMod R.rightOrder)) curr Finset.univ
      change (J.portCurrent (Fin.last a)).2 - (∑ j, curr j).2 = 0
      rw [sum,sub_eq_zero]
      unfold portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
      rw [h]
      have reads := G.gatherMarkedCopy_rightCurrent true typedTail i h
      simpa only [J,curr,portCurrent,ResiduePalette.vertexCurrent,ResiduePalette.currentAt,
        G.copy_gather_input_degree,copyGatherInputRightRows,orderedPortVertexEquiv_inl,boundaryVertexDegree,Sum.elim_inl,Sum.elim_inr] using reads

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
local notation "Colour" => Fin l ⊕ Fin r

variable {out : Fin a → Bool} {p : Fin (b+1) → R.PortCurrent} {q : Fin a → R.PortCurrent}
  (G : MarkedRectangularOperator R (fun _ : Fin (b+1) => side) out p q)

def gatherInputsUnrotated :
    ResidueBoundaryGadget R (Fin.append (fun _ : Fin (b+1) => side) out) :=
  G.gadget

def gatherInputsContour :
    ResidueBoundaryGadget R (Fin.append out (fun _ : Fin (b+1) => side)) :=
  G.gatherInputsUnrotated.rotateMarkedBlocks

theorem gathered_inputs_word :
    ResidueBoundaryGadget.copyGatherWord (Fin.append out (fun _ : Fin (b+1) => side)) side =
      Fin.append out (fun _ : Fin 1 => side) := by
  unfold ResidueBoundaryGadget.copyGatherWord
  congr 1
  exact funext (Fin.append_left _ _)

def gatheredInputsRaw :=
  G.gatherInputsContour.gatherMarkedCopy side (fun i => Fin.append_right _ _ i)

/-- Close the centre identification and leave its single shared
vertex on the marked boundary, adjacent to the last old arm. -/
def gatherInputs : ResidueBoundaryGadget R (Fin.append out (fun _ : Fin 1 => side)) :=
  gathered_inputs_word ▸ G.gatheredInputsRaw

/-- All the incidence and mark factors see one pinned site colour. -/
theorem gatherInputs_tensor (y : Fin a → Colour) (z : Colour) :
    G.gatherInputs.tensor (Fin.append y (fun _ : Fin 1 => z)) = G.table y (fun _ => z) := by
  rw [gatherInputs,ResidueBoundaryGadget.castMarkedWord_tensor,gatheredInputsRaw,
    ResidueBoundaryGadget.gatherMarkedCopy_tensor]
  have pins : copyGatherPins (b := b) (Fin.append y (fun _ : Fin 1 => z)) =
      Fin.append y (fun _ : Fin (b+1) => z) := by
    unfold copyGatherPins
    rw [show (Fin.append y (fun _ : Fin 1 => z) ∘ Fin.castAdd 1) = y from funext (Fin.append_left _ _)]
    congr 1
    funext i
    exact Fin.append_right _ _ (0 : Fin 1)
  rw [pins,gatherInputsContour,ResidueBoundaryGadget.rotateMarkedBlocks_tensor]
  rfl

/-- After gathering the inputs, the exit current at `i` is the gadget port current at the
    corresponding input. -/
theorem gatherInputs_exitCurrent (i : Fin a) :
    G.gatherInputs.portCurrent (Fin.castAdd 1 i) = G.gadget.portCurrent (Fin.natAdd (b+1) i) := by
  rw [gatherInputs,ResidueBoundaryGadget.castMarkedWord_current,gatheredInputsRaw,
    ResidueBoundaryGadget.gatherMarkedCopy_keptCurrent,gatherInputsContour,
    ResidueBoundaryGadget.rotateMarkedBlocks_current]
  rw [gatherInputsUnrotated]
  exact congrArg G.gadget.portCurrent ((Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd i (b+1)).symm)

/-- Its exposed centre carries the summed input current with the
sign of the physical input sites. -/
theorem gatherInputs_siteCurrent :
    R.CurrentNeutral side (G.gatherInputs.portCurrent (Fin.last a) + ∑ j, p j) := by
  let curr (j : Fin (b+1)) := G.gatherInputsContour.portCurrent (Fin.natAdd a j)
  have root := G.gatherInputsContour.gatherMarkedCopy_current_sum side (fun j => Fin.append_right _ _ j)
  have entry (j : Fin (b+1)) : R.CurrentNeutral side (curr j + p j.rev) := by
    have pos : (finAddFlip : Fin ((b+1)+a) ≃ Fin (a+(b+1))).symm (Fin.natAdd a j) = Fin.castAdd a j :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd j a).symm
    change R.CurrentNeutral side (G.gatherInputsContour.portCurrent (Fin.natAdd a j) + p j.rev)
    rw [gatherInputsContour,ResidueBoundaryGadget.rotateMarkedBlocks_current,pos,gatherInputsUnrotated]
    have read := G.entry j.rev
    rw [Fin.rev_rev] at read
    exact read
  have total := R.currentNeutral_sum side Finset.univ (fun j => curr j + p j.rev) (fun j _ => entry j)
  rw [Finset.sum_add_distrib] at total
  have reverseSum : (∑ j : Fin (b+1), p j.rev) = ∑ j, p j :=
    Fintype.sum_equiv Fin.revPerm _ p (fun _ => rfl)
  rw [reverseSum] at total
  rw [gatherInputs,ResidueBoundaryGadget.castMarkedWord_current]
  have sums := R.currentNeutral_add side root total
  have cancel :
      (G.gatheredInputsRaw.portCurrent (Fin.last a) - ∑ j, curr j) + ((∑ j, curr j) + ∑ j, p j) =
        G.gatheredInputsRaw.portCurrent (Fin.last a) + ∑ j, p j := by abel
  exact cancel ▸ sums

end SymPlGH.TwoSorted.MarkedRectangularOperator
