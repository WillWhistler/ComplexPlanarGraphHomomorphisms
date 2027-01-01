module

public import SymPlGH.Problem.Marked.MarkedPortSplice

/-!
# Insert a passage at the continuing port of a marked site

The two new tag positions flank the continuing physical site.
The incoming tags accumulate on one side of the site and the
outgoing tags accumulate in reversed order on the other side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
local notation "Colour" => Fin l ⊕ Fin r
local notation "pin" x => (fun _ : Fin 1 => x)

/-- The passage's actual contour, starting at the outgoing tag
and ending at the physical site being replaced. -/
abbrev taggedPassageWord (site incoming outgoing : Bool) : Fin 4 → Bool :=
  ![outgoing,site,incoming,site]

variable {left : Fin a → Bool} {right : Fin b → Bool} {site incoming outgoing : Bool}
  (G : ResidueBoundaryGadget R (Fin.append left (Fin.append (pin site) right)))
  (H : ResidueBoundaryGadget R (taggedPassageWord site incoming outgoing))

/-- The charge condition joins the old site and the passage's
last port. The inner physical port is kept for the next passage. -/
abbrev PassageSeam : Prop :=
  R.CurrentNeutral site (G.portCurrent (Fin.natAdd a (Fin.castAdd b (0 : Fin 1))) + H.portCurrent 3)

variable (balanced : G.PassageSeam H)

end SymPlGH.TwoSorted.ResidueBoundaryGadget
