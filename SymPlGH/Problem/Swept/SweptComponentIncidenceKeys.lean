module

public import SymPlGH.Problem.Numbered.NumberedBodyIncidenceComponents
public import SymPlGH.Problem.Swept.SweptNumberedComponentSchedule

/-!
# Read swept component keys from the selected old half-edges

The cut flag retains its original direction. Its interior tail
determines the component key computed on the old selected body.
The exact printed key row feeds the measured insertion schedule.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing PlanarHom.Complexity Set Kasteleyn
open SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)

local notation "cutDrawing" => M.cuts.drawing D
local notation "cutGraph" => M.cuts.graph G
local notation "component" => PlaneDrawing.sweptCutComponent cutDrawing W
local notation "labels" => PlaneDrawing.SweptRegionLabel cutDrawing W
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

variable {n : ℕ} (site : ((V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) ≃ Fin n)
  (edges : List (M.cuts.Piece × Bool))

/-- The written support graph uses exactly the printed selected old
half-edge endpoints, including both ends of any loop. -/
def oldBodyIncidence : BodyIncidence :=
  (cutGraph).subdivide.selectedBodyIncidence site edges

/-- The computed representative key identifies the genuine
component among all original selected body vertices. -/
def oldBodyComponentNumber (selected : ∀ e, e ∈ edges ↔ e ∈ (oldBody).edges) : labels ↪ ℕ := by
  let code := numberedBodyIncidenceCode (M.oldBodyIncidence site edges)
  let key (v : (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) :=
    numberedBodyComponentKey (GraphComponentCode.parts code,(site v).val)
  have exactComponent (u v : (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece) :
      key u = key v ↔ NamedEdgeConnected (cutGraph).subdivide.src (cutGraph).subdivide.dst (oldBody).edges u v := by
    have reads := (cutGraph).subdivide.selectedBodyIncidence_keys_iff site edges u v
    rw [show {e | e ∈ edges} = (oldBody).edges from Set.ext selected] at reads
    exact reads
  refine ⟨Quotient.lift key (fun a b same => (exactComponent a b).2 same),?_⟩
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro u v same
  exact Quotient.sound ((exactComponent u v).1 same)

variable {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edgeOrder : Fin (Fintype.card E) ≃ E)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
