module

public import SymPlGH.Problem.Marked.MarkedAppendPortWord
public import SymPlGH.Problem.Marked.MarkedPassageSplice

/-!
# Place the two parts of a literal mark word at a split site

The original word is cut into two intervals. One is carried by
the crossed incidence and one by the complementary arc. The two
marked arcs and the supplied passage form an actual ordered graph.
Each seam uses the current after the relevant mark interval is added.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
local notation "FineColour" => Fin l ⊕ Fin r
local notation "pin" x => (fun _ : Fin 1 => x)

private def addSiteMarks {word : Fin n → Bool} (G : ResidueBoundaryGadget R word) (i : Fin n)
    {site : Bool} (fits : word i = site) (marks : List (ShoreMark P site)) : ResidueBoundaryGadget R word :=
  G.appendPortWord i (fits.symm ▸ marks)

variable {a b c : ℕ} {left : Fin a → Bool} {right : Fin b → Bool} {middle : Fin c → Bool}
  {site incoming outgoing : Bool}
  (T : ResidueBoundaryGadget R (Fin.append left (Fin.append (pin site) right)))
  (H : ResidueBoundaryGadget R (taggedPassageWord site incoming outgoing))
  (B : ResidueBoundaryGadget R (Fin.append (middle ∘ Fin.rev) (pin site)))

abbrev middleSite (a b : ℕ) : Fin (a+(1+b)) := Fin.natAdd a (Fin.castAdd b (0 : Fin 1))
abbrev lastSite (c : ℕ) : Fin (c+1) := Fin.natAdd c (0 : Fin 1)

private theorem middleSite_typed :
    Fin.append left (Fin.append (pin site) right) (middleSite a b) = site := by
  rw [Fin.append_right,Fin.append_left]

private def splitFirst (first : List (ShoreMark P site)) :=
  T.addSiteMarks (middleSite a b) middleSite_typed first

variable (first rest : List (ShoreMark P site))
  (before : R.CurrentNeutral site ((T.portCurrent (middleSite a b) - markWordCharge R site first) + H.portCurrent 3))
  (after : R.CurrentNeutral site (H.portCurrent 1 + (B.portCurrent (lastSite c) - markWordCharge R site rest)))

end SymPlGH.TwoSorted.ResidueBoundaryGadget
