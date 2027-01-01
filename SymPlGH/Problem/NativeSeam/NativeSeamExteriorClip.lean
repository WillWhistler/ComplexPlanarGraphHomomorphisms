module

public import SymPlGH.Problem.NativeSeam.NativeSeamRegionEnds
public import SymPlGH.Problem.Ordered.OrderedEdgeCuts

/-!
# Clip a directed exterior connector at its original measured endpoint
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom PlanarHom.MultiGraph Set unitInterval
open PlanarHom.MultiGraph.RibbonDrawing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type}
  (A : NativeSeamPlacement R Port Wire) (selected : Set C)

def endTime (b : Bool) : I := if b then 1 else 0

/-- Take the exterior part of each old connector in its original
direction. A retained endpoint keeps its original parameter. -/
structure ExteriorClip where
  parameter : A.ExteriorWire selected → C(I,I)
  strict : ∀ w, StrictMono (parameter w)
  retained : ∀ w b, (A.ends.symm (w.val,b)).1 ∉ selected →
    parameter w (endTime b) = endTime b
  unchanged : ∀ w, (∀ b, (A.ends.symm (w.val,b)).1 ∉ selected) →
    parameter w = ContinuousMap.id I

namespace ExteriorClip

variable {A selected}
/-- Reuse the directed pieces of the actual ordered edge cut,
indexed by their original connector names. -/
def ofCuts (cuts : OrderedEdgeCuts Wire)
    (piece : ∀ w : A.ExteriorWire selected, Fin (cuts.count w.val + 1))
    (retained : ∀ w b, (A.ends.symm (w.val,b)).1 ∉ selected →
      cuts.parameter ⟨w.val,piece w⟩ (endTime b) = endTime b) : A.ExteriorClip selected where
  parameter w := cuts.parameter ⟨w.val,piece w⟩
  strict w := cuts.parameter_strict ⟨w.val,piece w⟩
  retained := retained
  unchanged w both := by
    have first := retained w false (both false)
    have last := retained w true (both true)
    change cuts.parameter ⟨w.val,piece w⟩ 0 = 0 at first
    change cuts.parameter ⟨w.val,piece w⟩ 1 = 1 at last
    simp only [OrderedEdgeCuts.parameter,middleParameter_zero] at first
    simp only [OrderedEdgeCuts.parameter,middleParameter_one] at last
    ext t
    simp [OrderedEdgeCuts.parameter,middleParameter,first,last]


variable (clip : Option (A.ExteriorClip selected))

/-- The parameter of the retained part in the original measured
wire. The default cut uses the entire connector. -/
def originalTime (w : A.ExteriorWire selected) (t : I) : I :=
  clip.elim t (fun cut => cut.parameter w t)

/-- The original time reparametrization of a clipped exterior wire is strictly increasing. -/
theorem originalTime_strict (w : A.ExteriorWire selected) :
    StrictMono (originalTime clip w) := by
  cases clip with
  | none => exact strictMono_id
  | some c => exact c.strict w

/-- The original time reparametrization sends interior times to interior times. -/
theorem originalTime_inside (w : A.ExteriorWire selected) (t : I) (live : Inside t) :
    Inside (originalTime clip w t) := by
  change (0 : I) < originalTime clip w t ∧ originalTime clip w t < (1 : I)
  exact ⟨bot_le.trans_lt (originalTime_strict clip w (show (0 : I) < t from live.1)),
    (originalTime_strict clip w (show t < (1 : I) from live.2)).trans_le le_top⟩

/-- If the owner of the `b` end of an exterior wire lies outside the selected region, the original
    time of that end time is itself. -/
theorem originalTime_retained (w : A.ExteriorWire selected) (b : Bool)
    (outside : (A.ends.symm (w.val,b)).1 ∉ selected) :
    originalTime clip w (endTime b) = endTime b := by
  cases clip with
  | none => rfl
  | some c => exact c.retained w b outside

/-- The retained curve follows the original wire on its directed interval. -/
def connector (w : A.ExteriorWire selected) : C(I,Plane) :=
  clip.elim (A.placement.connector w.val)
    (fun cut => (A.placement.connector w.val).comp (cut.parameter w))

/-- The clipped connector at time `t` is the original connector at the original time of `t`. -/
theorem connector_at (w : A.ExteriorWire selected) (t : I) :
    connector clip w t = A.placement.connector w.val (originalTime clip w t) := by
  cases clip <;> rfl

/-- The selected port meets the endpoint of the retained connector. -/
def socketPoint (w : A.ExteriorWire selected) (b : Bool) : Plane :=
  clip.elim (A.drawing.point (.inl (w.val,b))) (fun _ => connector clip w (endTime b))

/-- The clipped connector ends at the socket points of the clip. -/
theorem connector_end (w : A.ExteriorWire selected) (b : Bool) :
    connector clip w (endTime b) = socketPoint clip w b := by
  cases clip with
  | none =>
    cases b
    · exact A.drawing.curve_zero (.inr w.val)
    · exact A.drawing.curve_one (.inr w.val)
  | some c => rfl

/-- A clip socket point whose owner lies outside the selected region is the original drawn end
    point. -/
theorem endpoint_retained (w : A.ExteriorWire selected) (b : Bool)
    (outside : (A.ends.symm (w.val,b)).1 ∉ selected) :
    socketPoint clip w b = A.drawing.point (.inl (w.val,b)) := by
  rw [← connector_end,connector_at,originalTime_retained clip w b outside]
  exact connector_end (none : Option (A.ExteriorClip selected)) w b

/-- Retain the same old piece separation after restricting the
connector to the exterior directed interval. -/
theorem avoid_pieces (w : A.ExteriorWire selected) (t : I) (live : Inside t) (c : C) :
    connector clip w t ∉ A.placement.region c := by
  rw [connector_at]
  exact A.placement.avoid_pieces w.val _ (originalTime_inside clip w t live) c

/-- Distinct exterior wires have disjoint interior connectors. -/
theorem separate_connectors (w z : A.ExteriorWire selected) (t u : I)
    (live : Inside t) (live' : Inside u) (eq : connector clip w t = connector clip z u) :
    w = z ∧ t = u := by
  rw [connector_at,connector_at] at eq
  obtain ⟨same,clock⟩ := A.placement.separate_connectors w.val z.val _ _
    (originalTime_inside clip w t live) (originalTime_inside clip z u live') eq
  have names : w = z := Subtype.ext same
  subst z
  exact ⟨rfl,(originalTime_strict clip w).injective clock⟩

end ExteriorClip

end SymPlGH.TwoSorted.NativeSeamPlacement
