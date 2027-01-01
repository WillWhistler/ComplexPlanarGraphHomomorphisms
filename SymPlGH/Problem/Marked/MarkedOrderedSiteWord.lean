module

public import SymPlGH.Problem.Marked.MarkedOrderedSiteArms
public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.Marked.MarkedPassageSplitWord
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Close a placed site with its original mark word

Each incidence has its own exterior port and current. The original
mark word and the incident inputs meet at one private vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

local notation "Colour" => Fin l ⊕ Fin r

abbrev markCharge (marks : List (ShoreMark P side)) :=
  markWordCharge R side marks

private theorem appendConstant {X : Type} (a : X) :
    Fin.append (fun _ : Fin n => a) (fun _ : Fin 1 => a) = (fun _ : Fin (n+1) => a) :=
  funext (Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _))

variable (out : Fin n → Bool) (p q : Fin n → R.PortCurrent)
    (arms : ∀ i, MarkedRectangularOperator R (fun _ : Fin 1 => side)
      (fun _ : Fin 1 => out i) (fun _ => p i) (fun _ => q i))
    (marks : List (ShoreMark P side))

variable (balance : R.CurrentNeutral side ((∑ i, p i) + markCharge marks))

end SymPlGH.TwoSorted.MarkedRectangularOperator
