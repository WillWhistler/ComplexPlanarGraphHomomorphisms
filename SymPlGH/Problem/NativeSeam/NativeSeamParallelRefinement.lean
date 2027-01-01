module

public import SymPlGH.Problem.NativeSeam.NativeSeamRectangularSeries
public import SymPlGH.Problem.NativeSeam.NativeSeamPrintedRim
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLocalReads
public import SymPlGH.Problem.Numbered.NumberedRectangularParallel

/-!
# Separate a paid parallel block on its own measured rim

The parallel operator prints a cyclic shift of two contiguous
components. The same room construction at a seam of width zero
retains the separate measured child rims.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.Record.CheckerboardSiteCoupon (localSocket_injective)
open SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical BigOperators Matrix

namespace ResidueBoundaryGadget

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin n → Bool} {v : Fin m → Bool}

/-- The same numbered fielded graph can be read under a literal
permutation of the pin row, with all internal marks unchanged. -/
theorem tensor_reorderedNumberedPorts (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)
    (e : Fin n ≃ Fin m) (input : G.input = H.input)
    (ports : ∀ i, localSocketNumber (G.ports i) = localSocketNumber (H.ports (e i)))
    (pins : Fin m → Fin l ⊕ Fin r) :
    G.tensor (pins ∘ e) = H.tensor pins := by
  cases G with
  | mk first left sideL orderedL lawL =>
    cases H with
    | mk second right sideR orderedR lawR =>
      cases input
      have same : left = e.toEmbedding.trans right := Function.Embedding.ext (fun i =>
        localSocket_injective (ports i))
      have shore : u = v ∘ e := by
        funext i
        have port := congrFun (congrArg (fun (p : Fin n ↪ ShoreVertices first.graph.val) => ⇑p) same) i
        exact (sideL i).symm.trans ((congrArg shoreSide port).trans (sideR (e i)))
      subst left
      subst u
      let rightGadget : ResidueBoundaryGadget R v := ⟨first,right,sideR,orderedR,lawR⟩
      have pinOrder : (pins ∘ e) ∘ e.symm = pins := by
        funext i
        simp only [Function.comp_apply,Equiv.apply_symm_apply]
      change (rightGadget.reindexMarkedPorts e orderedL).tensor (pins ∘ e) = rightGadget.tensor pins
      rw [reindexMarkedPorts_tensor,pinOrder]

variable (G : ResidueBoundaryGadget R u)

theorem openingWord {V : Type} (w : Fin n → V) :
    w ∘ Fin.cast (Nat.zero_add n) = operatorContour Fin.elim0 w := by
  funext i
  refine Fin.addCases (fun j => j.elim0) (fun j => ?_) i
  rw [operatorContour,Fin.append_right]
  exact congrArg w (Fin.ext (Nat.zero_add _))

/-- View all printed pins of one mark as the output of a scalar map. -/
def allOutput : MarkedRectangularOperator R Fin.elim0 u Fin.elim0 G.portCurrent where
  gadget := openingWord u ▸ G.castMarkedBoundary (Nat.zero_add n)
  entry i := i.elim0
  exit i := by
    rw [castMarkedWord_current,castMarkedBoundary_current]
    have rank : Fin.cast (Nat.zero_add n) (Fin.natAdd 0 i) = i := Fin.ext (Nat.zero_add _)
    rw [rank]
    cases u i <;> simp [ResiduePalette.CurrentNeutral]

end ResidueBoundaryGadget

namespace MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget

variable {l r a b c d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R w z s t)

private theorem ofFn_cast {n m : ℕ} {X : Type} (width : n = m) (row : Fin m → X) :
    List.ofFn (row ∘ Fin.cast width) = List.ofFn row := by
  subst m
  rfl

end MarkedRectangularOperator

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {q a b c d : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q₀ : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q₀) (T : MarkedRectangularOperator R w z s t)
  {Site Wire : Type} {Port : Site → Type} [Fintype Site] [Fintype Wire]
  (A : NativeSeamPlacement R Port Wire) (site : Site)

private abbrev chosen (site : Site) : Finset Site := {site}

end SymPlGH.TwoSorted.NativeSeamPlacement
