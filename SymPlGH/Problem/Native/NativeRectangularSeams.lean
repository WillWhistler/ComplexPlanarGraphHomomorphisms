module

public import SymPlGH.Problem.Native.NativeDirectRailJoinRead
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Native.NativeRailTemplateExact

/-!
# Exact native interval join for a pair of rectangular maps

The cut of the second operator is turned before sewing.
The first input and second output retain their native port
addresses and all marks throughout this change of contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.NativeRailPiece PlanarHom.MultiGraph
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace ResidueBoundaryGadget

/-- Casting the marked word keeps the port numbers. -/
theorem castMarkedWord_portNumber
    {n : ℕ} {u v : Fin n → Bool} (same : u = v) (G : ResidueBoundaryGadget R u) (i : Fin n) :
    localSocketNumber ((same ▸ G : ResidueBoundaryGadget R v).ports i) =
      localSocketNumber (G.ports i) := by
  subst v
  rfl

variable {u : Fin a → Bool} {v : Fin b → Bool} (G : ResidueBoundaryGadget R (operatorContour u v))

/-- Turning an operator cut keeps its input. -/
@[simp] theorem turnOperatorCut_input : G.turnOperatorCut.input = G.input := by
  unfold turnOperatorCut
  rw [castMarkedWord_input]
  rfl

/-- The `i`-th port of the turned operator cut has the local socket number of the original port at
    the reversed position of `i`. -/
theorem turnOperatorCut_portNumber (i : Fin (b+a)) :
    localSocketNumber (G.turnOperatorCut.ports i) =
      localSocketNumber (G.ports (Fin.cast (Nat.add_comm b a) i).rev) := by
  unfold turnOperatorCut
  rw [castMarkedWord_portNumber]
  rfl

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)

theorem series_seam_matched (j : Fin b) :
    operatorContour u v (Fin.natAdd a j) = operatorContour w v (Fin.natAdd c j) := by
  simp only [operatorContour,Fin.append_right]

theorem series_seam_legal : G.gadget.MarkedSeamLaw H.gadget.turnOperatorCut :=
  G.gadget.markedSeamLaw_of_portCurrents H.gadget.turnOperatorCut (by
    intro j
    have tag : operatorContour u v (Fin.natAdd a j) = v j := Fin.append_right _ _ _
    rw [tag,H.gadget.turnOperatorCut_exitCurrent]
    have combined := R.currentNeutral_add (v j) (G.exit j) (H.entry j)
    convert combined using 1
    abel)

private theorem series_seam_word :
    boundarySeamWord (operatorContour u v) (operatorContour w v) = operatorContour u w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [boundarySeamWord,operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply,Fin.rev_rev]

/-- The placed series before the shore-word cast on its exterior. -/
def seriesMarkedJoin : ResidueBoundaryGadget R
    (boundarySeamWord (operatorContour u v) (operatorContour w v)) :=
  G.gadget.joinMarkedSeam H.gadget.turnOperatorCut (series_seam_matched (u := u) (w := w)) (series_seam_legal G H)

private theorem series_gadget :
    (G.series H).gadget = series_seam_word (u := u) (v := v) (w := w) ▸ G.seriesMarkedJoin H := rfl

/-- The marked series join has the input of the series composite. -/
theorem seriesMarkedJoin_input : (G.seriesMarkedJoin H).input = (G.series H).gadget.input := by
  rw [series_gadget,ResidueBoundaryGadget.castMarkedWord_input]

/-- The marked series join has the same port socket numbers as the series composition. -/
theorem seriesMarkedJoin_portNumber (i : Fin (a+c)) :
    localSocketNumber ((G.seriesMarkedJoin H).ports i) =
      localSocketNumber ((G.series H).gadget.ports i) := by
  rw [series_gadget,ResidueBoundaryGadget.castMarkedWord_portNumber]

end MarkedRectangularOperator
end SymPlGH.TwoSorted
