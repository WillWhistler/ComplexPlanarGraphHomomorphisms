module

public import SymPlGH.Problem.Placed.PlacedChargedClassCorrelation
public import SymPlGH.Problem.Masked.MaskedHadamardChargedBlock
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Seat the charged kernel on the ordered input and output cuts

Reflect the contour and exchange the two intervals of the placed
four-port graph. These operations retain the graph and its labels.
The resulting rectangle takes a neutral code port followed by a
charged carrier port, and returns them in the opposite order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open Matrix SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {embed : P.field.K →+* ℂ} {S : Finset (Fin q)}
    (G : PlacedChargedClassCorrelation R embed S)

abbrev PlacedChargedClassPassage.wire : Fin 2 → Bool := fun _ => true
open PlacedChargedClassPassage

theorem word_cast :
    ((fun _ : Fin 4 => true) ∘ Fin.rev) ∘
        (finAddFlip : Fin (2+2) ≃ Fin (2+2)).symm = operatorContour wire wire := by
  funext p
  fin_cases p <;> rfl

def seated : ResidueBoundaryGadget R (operatorContour wire wire) :=
  word_cast ▸ G.gadget.reverseOrderedMarked.rotateMarkedBoundary

theorem seated_current (p : Fin 4) :
    (G.seated.portCurrent p).2 = ![1,0,-1,0] p := by
  unfold seated
  rw [castMarkedWord_current,rotateMarkedBoundary_current,reverseOrderedMarked_current,G.current]
  fin_cases p <;> rfl

/-- The actual rectangle has input currents `(0,-1)` and output
currents `(-1,0)` on its two right-shore ports. -/
def rectangular : MarkedRectangularOperator R wire wire
    ![(0,0),(0,-1)] ![(0,-1),(0,0)] where
  gadget := G.seated
  entry p := by
    change (G.seated.portCurrent (Fin.castAdd 2 p.rev) +
      (![ (0,0),(0,-1)] : Fin 2 → R.PortCurrent) p).2 = 0
    rw [Prod.snd_add,G.seated_current]
    fin_cases p <;> simp
  exit p := by
    change (G.seated.portCurrent (Fin.natAdd 2 p) -
      (![ (0,-1),(0,0)] : Fin 2 → R.PortCurrent) p).2 = 0
    rw [Prod.snd_sub,G.seated_current]
    fin_cases p <;> simp

/-- The same balanced kernel, read as an ordered rectangular map. -/
theorem rectangular_read (i j a b : Fin q) :
    embed (G.scalar * G.rectangular.table ![.inr a,.inr j] ![.inr i,.inr b]) =
      maskedCorrelation (Matrix.of fun x y => embed (P.block x y)) S a b i j := by
  change embed (G.scalar * G.seated.tensor (operatorContour ![.inr i,.inr b] ![.inr a,.inr j])) = _
  unfold seated
  rw [castMarkedWord_tensor,rotateMarkedBoundary_tensor,reverseOrderedMarked_tensor]
  have pins :
      (operatorContour ![.inr i,.inr b] ![.inr a,.inr j] ∘
        (finAddFlip : Fin (2+2) ≃ Fin (2+2))) ∘ Fin.rev =
      (![.inr i,.inr b,.inr j,.inr a] : Fin 4 → Fin q ⊕ Fin q) := by
    funext p
    fin_cases p <;> rfl
  rw [pins]
  exact G.read i j a b

open SymPlGH.CopyPartition

/-- The literal rectangle is constant on the two neutral class
fibres. Its charged block is the overlap computed from the two
Hadamard factors of the same original interaction. -/
theorem rectangular_read_eq_chargedBlock
    {C : MaskedHadamardClassNumbering (Matrix.of fun x y => embed (P.block x y)) S}
    (F : MaskedDoubleHadamardForm C)
    (hadamard : (Matrix.of fun x y => embed (P.block x y)).IsHadamard) (i j a b : Fin q) :
    embed (G.scalar * G.rectangular.table ![.inr a,.inr j] ![.inr i,.inr b]) =
      doubleHadamardChargedBlock F.rowFactor F.columnFactor
        (C.column i).1 (C.column j).1 (C.column a) (C.column b) :=
  (G.rectangular_read i j a b).trans (F.maskedCorrelation_eq_chargedBlock hadamard a b i j)

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
