module

public import SymPlGH.Problem.NativeSeam.NativeSeamExteriorClip
public import SymPlGH.Problem.Selected.SelectedForestRibbonDisk
public import SymPlGH.Problem.RoundRimRows

/-!
# Read the original exterior sockets of a selected physical tree
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing RibbonDrawing Set unitInterval Kasteleyn SymPlGH.Source
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire) (selected : Set C)

local notation "Socket" => A.CutSocket selected
local notation "Exterior" => A.ExteriorWire selected

private def socketTime (clock : Socket → I) (w : Exterior) (b : Bool) : I :=
  if h : (A.ends.symm (w.val,b)).1 ∈ selected then clock ⟨(w,b),h⟩
  else if b then 1 else 0

variable (clock : A.CutSocket selected → I) (live : ∀ b, Inside (clock b))

include live in
private theorem socketTime_lt (w : Exterior) :
    A.socketTime selected clock w false < A.socketTime selected clock w true := by
  by_cases first : (A.ends.symm (w.val,false)).1 ∈ selected
  · have last : (A.ends.symm (w.val,true)).1 ∉ selected :=
      fun last => w.property (fun b => Bool.rec first last b)
    have proper : clock ⟨(w,false),first⟩ < (1 : I) := (live ⟨(w,false),first⟩).2
    simpa only [socketTime,dite_eq_left first,dite_eq_right last,ite_true] using proper
  · by_cases last : (A.ends.symm (w.val,true)).1 ∈ selected
    · have proper : (0 : I) < clock ⟨(w,true),last⟩ := (live ⟨(w,true),last⟩).1
      simpa only [socketTime,dite_eq_right first,dite_eq_left last,ite_false,Bool.false_eq_true] using proper
    · simp only [socketTime,dite_eq_right first,dite_eq_right last,Bool.false_eq_true,ite_false,ite_true,zero_lt_one]

private def exteriorOfSocketTimes : A.ExteriorClip selected where
  parameter w := middleParameter (A.socketTime selected clock w false) (A.socketTime selected clock w true)
    (A.socketTime_lt selected clock live w).le
  strict w := middleParameter_strictMono _ _ (A.socketTime_lt selected clock live w)
  retained w b h := by
    cases b
    · change middleParameter _ _ _ 0 = 0
      simp only [middleParameter_zero,socketTime,dite_eq_right h,Bool.false_eq_true,ite_false]
    · change middleParameter _ _ _ 1 = 1
      simp only [middleParameter_one,socketTime,dite_eq_right h,ite_true]
  unchanged w h := by
    ext t
    simp [socketTime,h,middleParameter]

local notation "clip" => A.exteriorOfSocketTimes selected clock live

local notation "contact" => (fun b : A.CutSocket selected => A.placement.connector b.val.1.val (clock b))

variable {V E : Type} [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} {N : E → Set Plane}
  (plate : ∀ v, ExactDrawingVertexDisk D v (U v))
  (band : ∀ e, ExactDrawingEdgeStrip plate e (N e))
  (T : SelectedSubgraph G)

local notation "room" => selectedRibbon plate band T

end SymPlGH.TwoSorted.NativeSeamPlacement
