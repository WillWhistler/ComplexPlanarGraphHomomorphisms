module

public import SymPlGH.Problem.Odd.OddDerivativeCubeResidue
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceReplication

/-!
# Exact tensor of the marked derivative cube

Each bundle contributes the stated entrywise power. At a fixed
corner assignment the six face colours sum independently. The
private marks are multiplied at their literal corner colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

namespace ResidueBoundaryGadget

/-- Pins at the ordered right ports give the graph value with each
left vertex free and each right vertex outside the port image free. -/
theorem tensor_inr_eq_of_rightPins {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    (G : ResidueBoundaryGadget R (fun _ : Fin n => true))
    (colour : Fin n → Fin r) (pins : Fin G.input.graph.val.rightVertices → Option (Fin r))
    (pin_at : ∀ i v, G.ports i = Sum.inr v → pins v = some (colour i))
    (pin_off : ∀ v, Sum.inr v ∉ Set.range G.ports → pins v = none) :
    G.tensor (fun i => Sum.inr (colour i)) = G.input.pinnedValue (fun _ => none) pins := by
  have typed : ∀ i : Fin n, shoreSide (Sum.inr (α := Fin l) (colour i)) = true := fun _ => rfl
  first | rw [tensor,ite_eq_left typed] | (rw [tensor]; dsimp only; rw [ite_eq_left typed])
  congr 1
  · funext v
    have miss : ¬ ∃ i, G.ports i = Sum.inl v := by
      rintro ⟨i,hit⟩
      have wrong := G.typed i
      rw [hit] at wrong
      cases wrong
    rw [portState,dite_eq_right miss]
    rfl
  · funext v
    by_cases hit : ∃ i, G.ports i = Sum.inr v
    · rw [portState,dite_eq_left hit,pin_at _ _ (Classical.choose_spec hit)]
      rfl
    · rw [portState,dite_eq_right hit,pin_off _ hit]
      rfl

end ResidueBoundaryGadget

namespace DerivativeCube

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace frameCode framePlane edgeNumber frameCode_get frameCode_valid)

variable {l r : ℕ} {P : Presentation l r}

/-- Both exposed positions in the numbered corner word. -/
def pinCorners (colour : Fin 2 → Fin r) (v : Corner) : Option (Fin r) :=
  if v = 0 then some (colour 0) else if v = 4 then some (colour 1) else none

/-- Sum a literal face colour with its incident powered entries. -/
def faceTable (P : Presentation l r) (period : ℕ) (mark : Axis → ℕ)
    (v : Face) (y : Corner → Fin r) : P.field.K :=
  ∑ x : Fin l, ∏ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
    P.block x (y e.1) ^ copiesAt period mark e.1 e.2

end DerivativeCube
end SymPlGH.TwoSorted
