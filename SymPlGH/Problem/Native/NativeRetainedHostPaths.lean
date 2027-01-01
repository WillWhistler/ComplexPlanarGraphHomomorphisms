module

public import SymPlGH.Problem.Projected.ProjectedHostPlacedCycle
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactorEnds
public import SymPlGH.Problem.NativeSeam.NativeSeamSharedExterior

/-!
# Preserve the full directed host path through measured refinements
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set SymPlGH.Record SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire Site' Wire' Site'' Wire'' : Type}
  {Port : Site → Type} {Port' : Site' → Type} {Port'' : Site'' → Type}
  {A : NativeSeamPlacement R Port Wire} {B : NativeSeamPlacement R Port' Wire'}
  {C : NativeSeamPlacement R Port'' Wire''} {chosen : Set Site} {next : Set Site'}

namespace HostSocketLink

/-- The path uses no tile in the region. Its connector ends may
still be among the sockets of that region. -/
def UsesTilesOutside (chosen : Set Site) : {first last : Wire × Bool} → A.HostSocketLink first last → Prop
  | _,_, .tile s _ _ => s ∉ chosen
  | _,_, .connector _ _ => True
  | _,_, .join first last => first.UsesTilesOutside chosen ∧ last.UsesTilesOutside chosen

/-- A connector carries one colour. A tile may pass a colour through
its two named ends when its retained tensor enforces that equality. -/
def ReadsSameColour : {first last : Wire × Bool} → A.HostSocketLink first last → Prop
  | _,_, .tile s p q => ∀ assignment : A.graph.SharedAssignment,
    entranceLocalTensor A.graph assignment s ≠ 0 →
    A.graph.sharedColour assignment (A.seam s p) = A.graph.sharedColour assignment (A.seam s q)
  | _,_, .connector _ _ => True
  | _,_, .join first last => first.ReadsSameColour ∧ last.ReadsSameColour

/-- A path on the exterior retains its tiles and connectors. A
connector meeting the cut at one end uses that exact cut socket. -/
def OnExterior (chosen : Set Site) : {first last : Wire × Bool} → A.HostSocketLink first last → Prop
  | _,_, .tile s _ _ => s ∉ chosen
  | _,_, .connector w _ => w ∉ A.internalWires chosen
  | _,_, .join first last => first.OnExterior chosen ∧ last.OnExterior chosen

/-- The directed tile and wire steps of a host join, in path order.
A tile step retains its site and both literal port names. -/
def directedSteps : {first last : Wire × Bool} → A.HostSocketLink first last →
    List (Option Site × (Wire × Bool) × (Wire × Bool))
  | _,_, .tile s p q => [(some s,A.ends ⟨s,p⟩,A.ends ⟨s,q⟩)]
  | _,_, .connector w b => [(none,(w,b),(w,!b))]
  | _,_, .join first last => first.directedSteps ++ last.directedSteps

/-- A portion of the same directed join lying on the retained side.
The list comparison allows splitting a join at any of its named ends. -/
structure ExteriorSegment (chosen : Set Site) {first last : Wire × Bool}
    (original : A.HostSocketLink first last) (entry exit : Wire × Bool) where
  path : A.HostSocketLink entry exit
  outside : path.OnExterior chosen
  steps : ∃ prior subsequent, original.directedSteps = prior ++ (path.directedSteps ++ subsequent)

/-- An entirely retained join supplies its own exterior segment. -/
def ExteriorSegment.whole {first last : Wire × Bool} {chosen : Set Site}
    (path : A.HostSocketLink first last) (outside : path.OnExterior chosen) :
    path.ExteriorSegment chosen first last :=
  ⟨path,outside,[],[],by simp⟩

end HostSocketLink

namespace RetainedFactors

/-- The actual directed socket of every port on a retained tile. -/
def ReadsPorts (read : RetainedFactors A B chosen) : Prop :=
  ∀ s : {s : Site // s ∉ chosen}, ∀ p : Port s.val,
    ∃ out : Port' (read.site s), B.ends ⟨read.site s,out⟩ = read.endName (A.ends ⟨s.val,p⟩)

variable (read : RetainedFactors A B chosen) (later : RetainedFactors B C next)

-- Both endpoints of each placed factor retain their names.

end RetainedFactors

namespace RegionReplacement

section ExteriorSeam

variable {Y E : Type} {NewPort : Y → Type} {clip : Option (A.ExteriorClip chosen)}
  (patch : RegionReplacement A chosen NewPort E clip)

end ExteriorSeam

variable {Y E : Type} {NewPort : Y → Type} {site : Site}
  (patch : RegionReplacement A (({site} : Finset Site) : Set Site) NewPort E)
  (outside : ∀ p : Port site, A.seam site p ∉ A.internalWires (({site} : Finset Site) : Set Site))

end RegionReplacement
end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.Record.PlacedHostFactorCycle

open SymPlGH.TwoSorted NativeSeamPlacement NativeSeamPlacement.RegionReplacement Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire Y E T Z : Type} {Port : Site → Type} {NewPort : Y → Type} {Ports : T → Type}
  {A : NativeSeamPlacement R Port Wire} {B : NativeSeamPlacement R Ports Z}
  {chosen : Set Site} {clip : Option (A.ExteriorClip chosen)}
  {front rear new : List ProjectedHostTree}
  (cycle : PlacedHostFactorCycle A (front ++ rear)) (mouth : Fin 2 → A.CutSocket chosen)

local notation "OldRim[" i "]" => ((mouth i).val.1.val,(mouth i).val.2)

/-- The retained interval is read from the full original cycle.
Its two seams approach the selected part on the printed sockets. -/
structure ExteriorArc : Prop where
  occupied : 0 < front.length
  first : ∀ i : Fin front.length, i.val = 0 → (cycle.frontRow.sockets i).1 = OldRim[0]
  last : ∀ i : Fin front.length, i.val+1 = front.length → (cycle.frontRow.sockets i).2 = OldRim[1]
  ports : ∀ (i : Fin rear.length) (bit : Bool),
    (A.ends.symm (if bit then (cycle.rearRow.sockets i).2 else (cycle.rearRow.sockets i).1)).1 ∉ chosen
  joins : ∀ i next, (cycle.rearRow.link i next).Avoids chosen
  leaving : ∀ i j last first, (cycle.frontToRear i j last first).OnExterior chosen
  entering : ∀ i j last first, (cycle.rearToFront i j last first).OnExterior chosen
  around : ∀ empty i j last first, (cycle.aroundFront empty i j last first).OnExterior chosen

/-- The preserved portion of each affected join meets the
actual enclosing cut socket. -/
structure ExteriorArcTails : Prop where
  occupied : 0 < front.length
  ports : ∀ (i : Fin rear.length) (bit : Bool),
    (A.ends.symm (if bit then (cycle.rearRow.sockets i).2 else (cycle.rearRow.sockets i).1)).1 ∉ chosen
  joins : ∀ i next, (cycle.rearRow.link i next).Avoids chosen
  leaving : ∀ i j atLast atFirst, Nonempty
    ((cycle.frontToRear i j atLast atFirst).ExteriorSegment chosen OldRim[1] (cycle.rearRow.sockets j).1)
  entering : ∀ i j atLast atFirst, Nonempty
    ((cycle.rearToFront i j atLast atFirst).ExteriorSegment chosen (cycle.rearRow.sockets i).2 OldRim[0])
  around : ∀ empty i j atLast atFirst, Nonempty
    ((cycle.aroundFront empty i j atLast atFirst).ExteriorSegment chosen OldRim[1] OldRim[0])

end SymPlGH.Record.PlacedHostFactorCycle
