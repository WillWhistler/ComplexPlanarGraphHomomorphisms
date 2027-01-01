module

public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteCouponMenu

/-!
# Exchange the shores of an ordered checkerboard root

The input, class output and fine output retain their positions.
The exact field table and all mark words follow that same exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {grade : R.PortCurrent} {n : ℕ}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

theorem swapped_root_current (g : R.PortCurrent) (n : ℕ) :
    (checkerboardWorkCurrent (R := R.transpose) g.swap n).swap = checkerboardWorkCurrent g n := by
  exact (congrArg (fun c : R.transpose.PortCurrent => c.swap)
    (checkerboardWorkCurrent_eq (R := R.transpose) g.swap n)).trans
      (checkerboardWorkCurrent_eq (R := R) g n).symm

theorem swapped_tail_current (g : R.PortCurrent) (n : ℕ) (i : Fin 2) :
    (checkerboardTailCurrent (R := R.transpose) g.swap n i).swap = checkerboardTailCurrent g n i := by
  fin_cases i
  · exact swapped_root_current g n
  · rfl

theorem swapped_tail_shore (i : Fin 2) :
    (! (checkerboardTailShore false i)) = checkerboardTailShore true i := by
  fin_cases i <;> rfl

theorem swapped_root_contour :
    operatorContour (Bool.not ∘ one[false]) (Bool.not ∘ checkerboardTailShore false) =
      operatorContour one[true] (checkerboardTailShore true) :=
  congrArg (operatorContour one[true])
    (show Bool.not ∘ checkerboardTailShore false = checkerboardTailShore true from funext swapped_tail_shore)

variable (G : CheckerboardSiteRoot (R := R.transpose) false grade.swap n)

/-- Reinterpret the exchanged root with the original right work
current and the same class-then-fine output cut. -/
def swapLeftSiteRoot : CheckerboardSiteRoot (R := R) true grade n where
  gadget := swapped_root_contour ▸ G.swapShores.gadget
  entry i := by
    have ports := castMarkedWord_current (R := R) swapped_root_contour G.swapShores.gadget (Fin.castAdd 2 i.rev)
    have current := swapped_root_current (R := R) grade n
    exact (congrArg (R.CurrentNeutral true) (congrArg₂ (fun a b : R.PortCurrent => a+b) ports current.symm)).mpr (G.swapShores.entry i)
  exit i := by
    have ports := castMarkedWord_current (R := R) swapped_root_contour G.swapShores.gadget (Fin.natAdd 1 i)
    have current := swapped_tail_current (R := R) grade n i
    have read := G.swapShores.exit i
    have law := congrArg₂ R.CurrentNeutral (swapped_tail_shore i).symm (congrArg₂ (fun a b : R.PortCurrent => a-b) ports current.symm)
    exact law.mpr read

/-- The table of the swapped left site root at shore-swapped arguments is the original table. -/
theorem table_swapLeftSiteRoot (out : Fin 2 → Fin r ⊕ Fin l) (input : Fin 1 → Fin r ⊕ Fin l) :
    (swapLeftSiteRoot G).table (Sum.swap ∘ out) (Sum.swap ∘ input) = G.table out input := by
  change (swapped_root_contour ▸ G.swapShores.gadget : ResidueBoundaryGadget R
    (operatorContour one[true] (checkerboardTailShore true))).tensor
      (operatorContour (Sum.swap ∘ input) (Sum.swap ∘ out)) = _
  exact (castMarkedWord_tensor (R := R) swapped_root_contour G.swapShores.gadget _).trans
    (G.table_swapShores out input)

/-- The class vector and the retained point exchange shore
names independently, with the same adjacent port order. -/
theorem checkerboardWorkState_swap (v : PortState P.transpose 1) (x : Fin r ⊕ Fin l)
    (pins : Fin 2 → Fin l ⊕ Fin r) :
    checkerboardWorkState (P := P) (fun word => v (Sum.swap ∘ word)) x.swap pins =
      checkerboardWorkState (P := P.transpose) v x (Sum.swap ∘ pins) := by
  obtain ⟨⟨classPins,finePins⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  change checkerboardWorkState (P := P) (fun word => v (Sum.swap ∘ word)) x.swap (Fin.append classPins finePins) =
    checkerboardWorkState (P := P.transpose) v x (Sum.swap ∘ Fin.append classPins finePins)
  have exchanged : Sum.swap ∘ Fin.append classPins finePins =
      Fin.append (Sum.swap ∘ classPins) (Sum.swap ∘ finePins) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
  rw [exchanged]
  simp only [checkerboardWorkState,appendState_at]
  rw [appendState_at (P := P) (fun word => v (Sum.swap ∘ word)) (portDelta (P := P) one[x.swap]) classPins finePins]
  have matchPoint : (Sum.swap ∘ finePins) = one[x] ↔ finePins = one[x.swap] := by
    constructor
    · intro read
      funext i
      have eq := congrArg Sum.swap (congrFun read i)
      exact (Sum.swap_swap (finePins i)).symm.trans eq
    · rintro rfl
      funext i
      exact Sum.swap_swap x
  simp only [portDelta,matchPoint]
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator
