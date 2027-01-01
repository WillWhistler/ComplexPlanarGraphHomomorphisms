module

public import SymPlGH.Problem.Marked.MarkedOpenSiteArc

/-!
# Gather an input interval at one marked vertex

The output interval keeps its order and currents. The remaining input
has the summed current of the gathered sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {out : Fin a → Bool} {p : Fin (b + 1) → R.PortCurrent} {q : Fin a → R.PortCurrent}
  (G : MarkedRectangularOperator R (fun _ : Fin (b + 1) => side) out p q)

/-- Gather equal-shore inputs and expose the identified vertex as the sole input. -/
def gatherToSingleInput :
    MarkedRectangularOperator R (fun _ : Fin 1 => side) out (fun _ => ∑ j, p j) q where
  gadget := G.gatherInputs.rotateMarkedBlocks
  entry i := by
    have pos : (finAddFlip : Fin (a + 1) ≃ Fin (1 + a)).symm (Fin.castAdd a i.rev) = Fin.last a := by
      rw [Fin.eq_zero i.rev]
      exact (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_natAdd (0 : Fin 1) a).symm
    change R.CurrentNeutral side
      (G.gatherInputs.rotateMarkedBlocks.portCurrent (Fin.castAdd a i.rev) + ∑ j, p j)
    rw [rotateMarkedBlocks_current, pos]
    exact G.gatherInputs_siteCurrent
  exit i := by
    have pos : (finAddFlip : Fin (a + 1) ≃ Fin (1 + a)).symm (Fin.natAdd 1 i) = Fin.castAdd 1 i :=
      (Equiv.symm_apply_eq _).mpr (finAddFlip_apply_castAdd i 1).symm
    change R.CurrentNeutral (out i)
      (G.gatherInputs.rotateMarkedBlocks.portCurrent (Fin.natAdd 1 i) - q i)
    rw [rotateMarkedBlocks_current, pos, G.gatherInputs_exitCurrent]
    exact G.exit i

/-- Gathering to a single input evaluates the table with every input equal to the single input. -/
theorem gatherToSingleInput_table (y : Fin a → Fin l ⊕ Fin r) (x : Fin 1 → Fin l ⊕ Fin r) :
    G.gatherToSingleInput.table y x = G.table y (fun _ => x 0) := by
  change G.gatherInputs.rotateMarkedBlocks.tensor (Fin.append (x ∘ Fin.rev) y) = _
  rw [rotateMarkedBlocks_tensor]
  have uniform : x ∘ Fin.rev = fun _ : Fin 1 => x 0 := by
    funext i
    exact congrArg x (Fin.eq_zero i.rev)
  rw [uniform, G.gatherInputs_tensor]

end SymPlGH.TwoSorted.MarkedRectangularOperator
