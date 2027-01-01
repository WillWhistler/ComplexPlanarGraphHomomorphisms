module

public import SymPlGH.Problem.Placed.PlacedChargedClassCable
public import SymPlGH.Problem.Marked.MarkedNeutralCarrierCable

/-!
# The neutral class cable in the original right numbering

Both cable rails meet at the right carrier site. The class code
continues through the neutral rectangle on its two original ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {S : Finset (Fin q)}

abbrev PlacedNeutralClassCable.site : Fin 1 → Bool := fun _ => true
open PlacedNeutralClassCable
abbrev PlacedNeutralClassCable.two : Fin 2 → Bool := fun _ => true

variable (G : PlacedChargedClassCorrelation R embed S)
  (minus : MarkedRectangularOperator R site site
    (fun _ => ((0,-1) : R.PortCurrent)) (fun _ => ((0,-1) : R.PortCurrent)))
  (plus : MarkedRectangularOperator R site site
    (fun _ => ((0,1) : R.PortCurrent)) (fun _ => ((0,1) : R.PortCurrent)))

/-- Identify both pairs of right carrier pins, keeping the code
and carrier in the order of the original cuts. -/
def neutralRectangle : MarkedRectangularOperator R two two 0 0 := by
  refine (G.rectangularPorts.neutralCarrierCable minus (oppositeWire plus)).castWordsAndCurrents ?_ ?_ rfl rfl
  all_goals funext i; fin_cases i <;> rfl

/-- Both rails have the same carrier colour at each cut. -/
theorem neutralRectangle_table (i b a j : Fin q ⊕ Fin q) :
    (G.neutralRectangle minus plus).table ![a,j] ![i,b] =
      (G.cable minus plus).table ![a,a,j] ![i,b,b] := by
  rw [neutralRectangle,table_castWordsAndCurrents,neutralCarrierCable_table,G.cable_table]

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
