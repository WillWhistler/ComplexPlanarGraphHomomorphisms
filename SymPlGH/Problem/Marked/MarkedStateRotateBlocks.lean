module

public import SymPlGH.Problem.Marked.MarkedPortSplice
public import SymPlGH.Problem.Marked.MarkedFinalOutputSeam

/-!
# Move the base of a closed-input marked rectangle

A rotation of the two consecutive output intervals keeps the original
marked graph. Each physical output moves with its signed current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

theorem MarkedStateRotateBlocks.nullaryContour {n : ℕ} {S : Type} (word : Fin n → S) :
    operatorContour Fin.elim0 word ∘ Fin.cast (Nat.zero_add n).symm = word := by
  rw [operatorContour,show (Fin.elim0 : Fin 0 → S) ∘ Fin.rev = Fin.elim0 from funext fun i => i.elim0,
    Fin.elim0_append]
  rfl
open MarkedStateRotateBlocks

theorem from_nullary_contour {n : ℕ} {S : Type} (word : Fin n → S) :
    word ∘ Fin.cast (Nat.zero_add n) = operatorContour Fin.elim0 word := by
  funext i
  simpa only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self] using
    (congrFun (nullaryContour word) (Fin.cast (Nat.zero_add n) i)).symm

theorem appendFlip {S : Type} (u : Fin a → S) (v : Fin b → S) (i : Fin (b+a)) :
    Fin.append u v ((finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i) = Fin.append v u i := by
  have forward : Fin.append v u ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)) = Fin.append u v := by
    funext k
    refine Fin.addCases (fun t => ?_) (fun t => ?_) k <;>
      simp only [Function.comp_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]
  rw [← forward,Function.comp_apply,Equiv.apply_symm_apply]

variable (G : MarkedRectangularOperator R Fin.elim0 (Fin.append u v) 0 (Fin.append p q))

def orderedState :=
  G.gadget.retypeMarkedBoundary (Nat.zero_add (a+b)).symm (nullaryContour (Fin.append u v))

def rotateStateGadget :=
  G.orderedState.rotateMarkedBlocks.retypeMarkedBoundary (Nat.zero_add (b+a)) (from_nullary_contour (Fin.append v u))

/-- Restart the same output contour at the second interval. -/
def rotateStateBlocks : MarkedRectangularOperator R Fin.elim0 (Fin.append v u) 0 (Fin.append q p) where
  gadget := G.rotateStateGadget
  entry i := i.elim0
  exit i := by
    rw [rotateStateGadget,retypeMarkedBoundary_current,Function.comp_apply,rotateMarkedBlocks_current,
      orderedState,retypeMarkedBoundary_current,Function.comp_apply]
    have step : Fin.cast (Nat.zero_add (b+a)) (Fin.natAdd 0 i) = i := Fin.ext (Nat.zero_add _)
    rw [step]
    let j := (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i
    have index : Fin.cast (Nat.zero_add (a+b)).symm j = Fin.natAdd 0 j := Fin.ext (Nat.zero_add _).symm
    first | rw [show (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i = j from rfl,index] | (dsimp only; rw [show (finAddFlip : Fin (a+b) ≃ Fin (b+a)).symm i = j from rfl,index])
    rw [← appendFlip p q i,← appendFlip u v i]
    exact G.exit j

/-- The table after rotating the state blocks at `y ++ x` equals the original table at `x ++ y`. -/
theorem rotateStateBlocks_table (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r) :
    G.rotateStateBlocks.table (Fin.append y x) Fin.elim0 = G.table (Fin.append x y) Fin.elim0 := by
  change G.rotateStateGadget.tensor (operatorContour Fin.elim0 (Fin.append y x)) =
    G.gadget.tensor (operatorContour Fin.elim0 (Fin.append x y))
  calc
    _ = G.orderedState.rotateMarkedBlocks.tensor (Fin.append y x) := by
      rw [rotateStateGadget,← from_nullary_contour (Fin.append y x),retypeMarkedBoundary_tensor]
    _ = G.orderedState.tensor (Fin.append x y) := rotateMarkedBlocks_tensor _ _ _
    _ = _ := by
      unfold orderedState
      have atOutput := G.gadget.retypeMarkedBoundary_tensor (Nat.zero_add (a+b)).symm
        (nullaryContour (Fin.append u v)) (operatorContour Fin.elim0 (Fin.append x y))
      rwa [nullaryContour] at atOutput

end SymPlGH.TwoSorted.MarkedRectangularOperator
