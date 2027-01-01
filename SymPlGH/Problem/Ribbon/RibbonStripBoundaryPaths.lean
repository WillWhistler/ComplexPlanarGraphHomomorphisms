module

public import SymPlGH.Problem.PairedOriginalEdgeStrips
public import SymPlGH.Problem.RimVertexHalfDisks

/-!
# The named boundary paths of an original edge strip

Each cap retains its actual outgoing dart, even for a loop.
The two longitudinal sides retain the direction of the original edge.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Kasteleyn Set unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v : V, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane} (S : ExactDrawingEdgeStrip C e R)

def capAxis (atSource : Bool) : ℝ := if atSource then 0 else 1

/-- The full two-sided cap of a strip, in its affine transverse parameter. -/
def capArc (atSource : Bool) : C(I,Plane) :=
  ⟨fun t => S.chart (capAxis atSource,S.width*(2*(t : ℝ)-1)),
    S.chart.continuous.comp (continuous_const.prodMk (by fun_prop))⟩

/-- Each cap arc of a ribbon strip is injective. -/
theorem capArc_injective (atSource : Bool) : Function.Injective (S.capArc atSource) := by
  intro t s same
  have height := congrArg Prod.snd (S.chart.injective (show
    S.chart (capAxis atSource,S.width*(2*(t : ℝ)-1)) =
      S.chart (capAxis atSource,S.width*(2*(s : ℝ)-1)) from same))
  apply Subtype.ext
  exact (by linarith [mul_left_cancel₀ S.width_pos.ne' height] : (t : ℝ) = s)

/-- Each cap arc lies on the frontier of its vertex disk. -/
theorem capArc_on_frontier (atSource : Bool) (t : I) :
    S.capArc atSource t ∈ frontier (C (G.dartPair (e,atSource)).1).disk := by
  have bound : |S.width*(2*(t : ℝ)-1)| ≤ S.width := by
    rw [abs_mul,abs_of_pos S.width_pos]
    have clipped : |2*(t : ℝ)-1| ≤ 1 := by
      simp only [abs_le]
      constructor <;> linarith [t.prop.1,t.prop.2]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left clipped S.width_pos.le
  cases atSource
  · exact (S.cap_frontier _ bound).2
  · exact (S.cap_frontier _ bound).1

/-- The middle of the cap is the literal old vertex cut of its
attached original dart. -/
theorem capArc_half (atSource : Bool) :
    S.capArc atSource half =
      D.dartPath (e,atSource) ((C (G.dartPair (e,atSource)).1).cut ⟨(e,atSource),rfl⟩) := by
  have height : S.width*(2*(half : ℝ)-1) = 0 := by
    change S.width*(2*(1/2 : ℝ)-1) = 0
    ring
  change S.chart (capAxis atSource,S.width*(2*(half : ℝ)-1)) = _
  rw [height]
  cases atSource
  · exact (S.axis 1).trans (edgeCorePath C e).target
  · exact (S.axis 0).trans (edgeCorePath C e).source

/-- One exposed longitudinal boundary of the entire strip.
Its clipped parameter keeps the direction of the original occurrence. -/
def sideArc (upper : Bool) : C(I,Plane) :=
  ⟨fun t => S.chart (t,if upper then S.width else -S.width),
    S.chart.continuous.comp (continuous_subtypeVal.prodMk continuous_const)⟩

/-- Each side arc of a strip is injective. -/
theorem sideArc_injective (upper : Bool) : Function.Injective (S.sideArc upper) := by
  intro t u same
  exact Subtype.ext (congrArg Prod.fst (S.chart.injective (show
    S.chart ((t : ℝ),if upper then S.width else -S.width) =
      S.chart ((u : ℝ),if upper then S.width else -S.width) from same)))

/-- The side arcs end at the ends of the cap arcs. -/
theorem sideArc_end (atSource upper : Bool) :
    S.sideArc upper (if atSource then 0 else 1) = S.capArc atSource (if upper then 1 else 0) := by
  cases atSource <;> cases upper <;>
    simp only [sideArc,capArc,capAxis,Bool.false_eq_true, ↓reduceIte,ContinuousMap.coe_mk,
      (show ((0 : I) : ℝ) = 0 from rfl),(show ((1 : I) : ℝ) = 1 from rfl)] <;> ring_nf

variable {D' : PlaneDrawing G} {U' : V → Set Plane} {C' : ∀ v, ExactDrawingVertexDisk D' v (U' v)}
variable {R' : Set Plane} (S' : ExactDrawingEdgeStrip C' e R')

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
