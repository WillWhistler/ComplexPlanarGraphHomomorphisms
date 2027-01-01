module

public import SymPlGH.Problem.Marked.MarkedOrdinaryContractions
public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement

/-!
# Ordered operations on a neutral shore

The ordinary contour operations act on actual marked tensors of a
fixed shore. Each operation keeps the field and the surviving currents.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "Colour" => Fin l ⊕ Fin r

/-- Tensors of neutral marked cuts on one shore, with zero entries
at colours off that shore. -/
def ResiduePalette.neutralOrderedLibrary (side : Bool) :
    OrderedTensorLibrary Colour P.field.K where
  values n := {f | ∃ G : ResidueBoundaryGadget R (fun _ : Fin n => side),
    G.HasNeutralPorts ∧ G.tensor = f}
  joinSeam := by
    intro a b c f g first second
    obtain ⟨G,neutralG,rfl⟩ := first
    obtain ⟨H,neutralH,rfl⟩ := second
    obtain ⟨J,neutralJ,read⟩ := G.exists_neutralMarkedSeam H (fun _ => rfl) neutralG neutralH
    have word : boundarySeamWord (fun _ : Fin (a+b) => side) (fun _ : Fin (c+b) => side) =
        (fun _ : Fin (a+c) => side) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [boundarySeamWord,Fin.append_left,Fin.append_right]
    refine ⟨word ▸ J,?_,?_⟩
    · intro i
      rw [ResidueBoundaryGadget.castMarkedWord_current]
      exact (congrArg (fun tag => R.CurrentNeutral tag (J.portCurrent i))
        (congrFun word i)).mp (neutralJ i)
    · exact (funext (ResidueBoundaryGadget.castMarkedWord_tensor word J)).trans read
  reflect := by
    intro n f actual
    obtain ⟨G,neutral,rfl⟩ := actual
    exact ⟨G.reverseOrderedMarked,fun i => neutral i.rev,funext G.reverseOrderedMarked_tensor⟩
  rotateBlocks := by
    intro a b f actual
    obtain ⟨G,neutral,rfl⟩ := actual
    exact ⟨G.rotateMarkedBoundary,fun i => neutral ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i),
      funext G.rotateMarkedBoundary_tensor⟩

private theorem uniformContour (side : Bool) (a b : ℕ) :
    operatorContour (fun _ : Fin a => side) (fun _ : Fin b => side) = fun _ => side := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply]

variable {R} {a b : ℕ} {side : Bool}

/-- A neutral marked rectangle has the ordinary ordered placement
of its same table, without a change of scale. -/
theorem MarkedRectangularOperator.neutralOrdered_actual
    (G : MarkedRectangularOperator R (fun _ : Fin a => side) (fun _ : Fin b => side) 0 0) :
    (R.neutralOrderedLibrary side).Rectangular G.table := by
  apply (R.neutralOrderedLibrary side).rectangular_of_boundary G.gadget.tensor
  refine ⟨uniformContour side a b ▸ G.gadget,?_,?_⟩
  · intro i
    rw [ResidueBoundaryGadget.castMarkedWord_current]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Pi.zero_apply,add_zero,Fin.rev_rev] using G.entry j.rev
    · simpa only [Pi.zero_apply,sub_zero] using G.exit j
  · exact funext (ResidueBoundaryGadget.castMarkedWord_tensor (uniformContour side a b) G.gadget)

/-- Recover a neutral marked rectangle with exactly the displayed
table from its ordered tensor witness. -/
theorem ResiduePalette.exists_neutralMarkedRectangular
    {T : Matrix (Fin b → Colour) (Fin a → Colour) P.field.K}
    (actual : (R.neutralOrderedLibrary side).Rectangular T) :
    ∃ G : MarkedRectangularOperator R (fun _ : Fin a => side) (fun _ : Fin b => side) 0 0,
      G.table = T := by
  obtain ⟨G,neutral,read⟩ := actual
  let H : ResidueBoundaryGadget R
      (operatorContour (fun _ : Fin a => side) (fun _ : Fin b => side)) :=
    (uniformContour side a b).symm ▸ G
  have current (i : Fin (a+b)) : H.portCurrent i = G.portCurrent i :=
    ResidueBoundaryGadget.castMarkedWord_current _ _ _
  have table : H.tensor = ordinaryRectangularTensor T :=
    (funext (ResidueBoundaryGadget.castMarkedWord_tensor (uniformContour side a b).symm G)).trans read
  let F : MarkedRectangularOperator R (fun _ : Fin a => side) (fun _ : Fin b => side) 0 0 :=
    ⟨H,fun i => by simpa only [Pi.zero_apply,add_zero,current] using neutral (Fin.castAdd b i.rev),
      fun i => by simpa only [Pi.zero_apply,sub_zero,current] using neutral (Fin.natAdd a i)⟩
  refine ⟨F,?_⟩
  ext y x
  change H.tensor (operatorContour x y) = T y x
  rw [table,ordinaryRectangularTensor_contour]

end SymPlGH.TwoSorted
