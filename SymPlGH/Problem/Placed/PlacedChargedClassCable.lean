module

public import SymPlGH.Problem.Placed.PlacedChargedClassPassage
public import SymPlGH.Problem.Marked.MarkedChargedCarrierCable

/-!
# The charged class cable in the original right numbering

The general carrier cable uses the same original class rectangle
and two placed right equality wires. These reads keep the uniform
right-shore cut used for the masked class chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {S : Finset (Fin q)}

local notation "Colour" => Fin q ⊕ Fin q
abbrev PlacedChargedClassCable.site : Fin 1 → Bool := fun _ => true
open PlacedChargedClassCable
abbrev PlacedChargedClassCable.three : Fin 3 → Bool := fun _ => true

/-- Display both sites in the original charged rectangle as a code
site and a carrier site. The underlying read is unchanged. -/
def rectangularPorts (G : PlacedChargedClassCorrelation R embed S) :
    MarkedRectangularOperator R ![true,true] ![true,true]
      ![0,(0,-1)] ![(0,-1),0] := by
  refine G.rectangular.castWordsAndCurrents ?_ ?_ ?_ ?_
  all_goals funext i; fin_cases i <;> rfl

/-- Reading by rectangular ports keeps the table. -/
theorem rectangularPorts_table (G : PlacedChargedClassCorrelation R embed S) :
    G.rectangularPorts.table = G.rectangular.table := by
  rw [rectangularPorts,table_castWordsAndCurrents]

theorem opposite_grade :
    (fun _ : Fin 1 => ((0,1) : R.PortCurrent)) = fun _ => -((0,-1) : R.PortCurrent) := by
  funext i
  apply Prod.ext
  · exact neg_zero.symm
  · exact (neg_neg 1).symm

/-- Read the positive wire as the actual dual current of the
negative carrier. Its graph and marks are unchanged. -/
def oppositeWire (plus : MarkedRectangularOperator R site site
    (fun _ => ((0,1) : R.PortCurrent)) (fun _ => ((0,1) : R.PortCurrent))) :
    MarkedRectangularOperator R site site (fun _ => -((0,-1) : R.PortCurrent))
      (fun _ => -((0,-1) : R.PortCurrent)) :=
  plus.castWordsAndCurrents rfl rfl opposite_grade opposite_grade

/-- The opposite wire has the same table. -/
theorem oppositeWire_table (plus : MarkedRectangularOperator R site site
    (fun _ => ((0,1) : R.PortCurrent)) (fun _ => ((0,1) : R.PortCurrent))) :
    (oppositeWire plus).table = plus.table := by
  rw [oppositeWire,table_castWordsAndCurrents]

variable (G : PlacedChargedClassCorrelation R embed S)
  (minus : MarkedRectangularOperator R site site
    (fun _ => ((0,-1) : R.PortCurrent)) (fun _ => ((0,-1) : R.PortCurrent)))
  (plus : MarkedRectangularOperator R site site
    (fun _ => ((0,1) : R.PortCurrent)) (fun _ => ((0,1) : R.PortCurrent)))

/-- Both charged carrier rails are on the original right shore. -/
def cable : MarkedRectangularOperator R three three
    ![(0,0),(0,-1),(0,1)] ![(0,-1),(0,1),(0,0)] := by
  refine (G.rectangularPorts.carrierCable minus (oppositeWire plus)).castWordsAndCurrents ?_ ?_ ?_ ?_
  all_goals funext i; fin_cases i <;> first | rfl | exact congrFun opposite_grade.symm 0

/-- The cable of a charged class correlation has the table of the carrier cable of its rectangular
    ports. -/
theorem cable_table : (G.cable minus plus).table =
    (G.rectangularPorts.carrierCable minus (oppositeWire plus)).table := by
  rw [cable,table_castWordsAndCurrents]

/-- The ordered assignment of a single carrier site. -/
def onePins (x : Colour) : Fin 1 → Colour := fun _ => x

/-- With the physical equality wires, only the joined code pin
is summed. The carrier pins retain their original names. -/
theorem cable_table_of_equalities
    (minusScale plusScale : P.field.K)
    (minusRead : ∀ y x : Colour, minus.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide y = true then minusScale else 0)
    (plusRead : ∀ y x : Colour, plus.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide x = true then plusScale else 0)
    (i b c a f j : Fin q) :
    (G.cable minus plus).table ![.inr a,.inr f,.inr j] ![.inr i,.inr b,.inr c] =
      (minusScale * plusScale) * ∑ k : Colour,
        G.rectangular.table ![.inr a,k] ![.inr i,.inr b] *
          G.rectangular.table ![.inr c,k] ![.inr j,.inr f] := by
  have plusRead' (y x : Colour) : (oppositeWire plus).table (onePins y) (onePins x) =
      if y = x ∧ shoreSide x = true then plusScale else 0 := by
    rw [oppositeWire_table,plusRead]
  rw [cable_table,carrierCable_table_of_equalities _ _ _ minusScale plusScale minusRead plusRead'
    (.inr i) (.inr b) (.inr c) (.inr a) (.inr f) (.inr j) rfl rfl,rectangularPorts_table]

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
