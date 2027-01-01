module

public import SymPlGH.Problem.Marked.MarkedTwoSidedReturn

/-!
# Rectangular marked operators at ordered cuts

A marked operator has separately specified input and output words.
Its input interval is reversed in the contour, and its output
interval is forward. The two exposed current words determine
which operators can be sewn in series.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Read the two boundary intervals in the order of the oriented disc. -/
def operatorContour {S : Type} (u : Fin a → S) (v : Fin b → S) : Fin (a+b) → S :=
  Fin.append (u ∘ Fin.rev) v

/-- A marked operator between ordered cuts with given currents. -/
structure MarkedRectangularOperator (R : ResiduePalette P) (u : Fin a → Bool) (v : Fin b → Bool)
    (inputCurrent : Fin a → R.PortCurrent) (outputCurrent : Fin b → R.PortCurrent) where
  gadget : ResidueBoundaryGadget R (operatorContour u v)
  entry : ∀ i, R.CurrentNeutral (u i) (gadget.portCurrent (Fin.castAdd b i.rev) + inputCurrent i)
  exit : ∀ i, R.CurrentNeutral (v i) (gadget.portCurrent (Fin.natAdd a i) - outputCurrent i)

theorem rev_cast_front (i : Fin b) :
    (Fin.cast (Nat.add_comm b a) (Fin.castAdd a i)).rev = Fin.natAdd a i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd]
  omega

private theorem rev_cast_back (i : Fin a) :
    (Fin.cast (Nat.add_comm b a) (Fin.natAdd b i)).rev = Fin.castAdd b i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd]
  omega

theorem reverse_contour {S : Type} (u : Fin a → S) (v : Fin b → S) :
    ((operatorContour u v) ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm b a) = operatorContour v u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply,rev_cast_front,operatorContour,Fin.append_left,Fin.append_right]
  · simp only [Function.comp_apply,rev_cast_back,operatorContour,Fin.append_left,Fin.append_right,Fin.rev_rev]

namespace ResidueBoundaryGadget

variable {u : Fin a → Bool} {v : Fin b → Bool} (G : ResidueBoundaryGadget R (operatorContour u v))

/-- View the same placed map from its opposite interval in reverse
contour, with the underlying tensor labels unchanged. -/
def turnOperatorCut : ResidueBoundaryGadget R (operatorContour v u) :=
  reverse_contour u v ▸ G.reverseOrderedMarked.castMarkedBoundary (Nat.add_comm b a)

/-- The turned cut reads the port currents in reversed order. -/
theorem turnOperatorCut_current (i : Fin (b+a)) :
    G.turnOperatorCut.portCurrent i = G.portCurrent (Fin.cast (Nat.add_comm b a) i).rev := by
  unfold turnOperatorCut
  rw [castMarkedWord_current,castMarkedBoundary_current,reverseOrderedMarked_current]

/-- The entry currents of the turned operator are the reversed exit currents. -/
theorem turnOperatorCut_entryCurrent (i : Fin b) :
    G.turnOperatorCut.portCurrent (Fin.castAdd a i.rev) = G.portCurrent (Fin.natAdd a i) := by
  rw [G.turnOperatorCut_current,rev_cast_front,Fin.rev_rev]

/-- The exit currents of the turned operator are the entry currents. -/
theorem turnOperatorCut_exitCurrent (i : Fin a) :
    G.turnOperatorCut.portCurrent (Fin.natAdd b i) = G.portCurrent (Fin.castAdd b i.rev) := by
  rw [G.turnOperatorCut_current,rev_cast_back]

/-- The turned operator has tensor at the contour of `(y, x)` equal to the original tensor at the
    contour of `(x, y)`. -/
theorem turnOperatorCut_tensor (x : Fin a → Fin l ⊕ Fin r) (y : Fin b → Fin l ⊕ Fin r) :
    G.turnOperatorCut.tensor (operatorContour y x) = G.tensor (operatorContour x y) := by
  unfold turnOperatorCut
  rw [castMarkedWord_tensor,castMarkedBoundary_tensor,reverseOrderedMarked_tensor]
  congr 1
  have positions : Fin.cast (Nat.add_comm b a).symm ∘ (Fin.rev : Fin (a+b) → Fin (a+b)) =
      (Fin.rev : Fin (b+a) → Fin (b+a)) ∘ Fin.cast (Nat.add_comm a b) := by
    funext i
    apply Fin.ext
    simp only [Function.comp_apply,Fin.val_cast,Fin.val_rev,Nat.add_comm]
  calc
    _ = (operatorContour y x ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm a b) := by
      simp only [Function.comp_assoc,positions]
    _ = _ := reverse_contour y x

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)

/-- Rows are indexed by outputs and columns by inputs. -/
def table : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) P.field.K :=
  Matrix.of fun y x => G.gadget.tensor (operatorContour x y)

theorem MarkedMarkedRectangularOperator.seriesMatched : ∀ j : Fin b,
    operatorContour u v (Fin.natAdd a j) = operatorContour w v (Fin.natAdd c j) := by
  intro j
  simp only [operatorContour,Fin.append_right]
open MarkedMarkedRectangularOperator

theorem seriesLaw : G.gadget.MarkedSeamLaw H.gadget.turnOperatorCut :=
  G.gadget.markedSeamLaw_of_portCurrents H.gadget.turnOperatorCut (by
    intro j
    have side : operatorContour u v (Fin.natAdd a j) = v j := Fin.append_right _ _ _
    rw [side,H.gadget.turnOperatorCut_exitCurrent]
    have neutral := R.currentNeutral_add (v j) (G.exit j) (H.entry j)
    have cancel : (G.gadget.portCurrent (Fin.natAdd a j) - q j) +
        (H.gadget.portCurrent (Fin.castAdd c j.rev) + q j) =
      G.gadget.portCurrent (Fin.natAdd a j) + H.gadget.portCurrent (Fin.castAdd c j.rev) := by abel
    rwa [cancel] at neutral)

theorem series_contour : boundarySeamWord (operatorContour u v) (operatorContour w v) =
    operatorContour u w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [boundarySeamWord,operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply,Fin.rev_rev]

def seriesGadget : ResidueBoundaryGadget R (operatorContour u w) :=
  series_contour ▸ G.gadget.joinMarkedSeam H.gadget.turnOperatorCut seriesMatched (G.seriesLaw H)

theorem seriesGadget_current (i : Fin (a+c)) :
    (G.seriesGadget H).portCurrent i = boundarySeamWord G.gadget.portCurrent H.gadget.turnOperatorCut.portCurrent i := by
  unfold seriesGadget
  rw [ResidueBoundaryGadget.castMarkedWord_current,ResidueBoundaryGadget.joinMarkedSeam_portCurrent]

/-- Place the two maps consecutively on their common cut. Every
position of this shared word is sewn at its specified current. -/
def series : MarkedRectangularOperator R u w p s where
  gadget := G.seriesGadget H
  entry i := by
    rw [G.seriesGadget_current H]
    simpa only [boundarySeamWord,Fin.append_left] using G.entry i
  exit i := by
    rw [G.seriesGadget_current H]
    simpa only [boundarySeamWord,Fin.append_right,ResidueBoundaryGadget.turnOperatorCut_current,
      rev_cast_front,Fin.rev_rev] using H.exit i

/-- The exact graph tensor contracts the whole shared word once. -/
theorem table_series : (G.series H).table = H.table * G.table := by
  ext y x
  change (G.seriesGadget H).tensor (operatorContour x y) = _
  unfold seriesGadget
  rw [ResidueBoundaryGadget.castMarkedWord_tensor,ResidueBoundaryGadget.joinMarkedSeam_tensor,
    boundarySeamContraction,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  simp only [operatorContour,Fin.append_left,Fin.append_right,Function.comp_apply]
  change G.table z x * H.gadget.turnOperatorCut.tensor (operatorContour y z) = H.table y z * G.table z x
  rw [H.gadget.turnOperatorCut_tensor]
  change G.table z x * H.table y z = H.table y z * G.table z x
  exact mul_comm _ _

end MarkedRectangularOperator
end SymPlGH.TwoSorted
