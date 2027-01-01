module

public import SymPlGH.Problem.Rational.RationalSweptSegmentRead
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Source.Numeric.NumericRationalProbeChooser
public import SymPlGH.Problem.Rational.RationalSweptCrossingRoster
public import SymPlGH.Problem.Swept.SweptOrderedCrossings

/-!
# Put a single computed probe in the original plane chart

The two endpoint names and the single segment name have fixed
encodings. The measured arc follows the exact affine parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval SymPlGH.Source

/-- The oriented probe has one edge between its two named sites. -/
def rationalProbeGraph : MultiGraph Bool Unit where
  src _ := false
  dst _ := true

namespace SweptLinearPiece

variable (p : SweptLinearPiece) (chart : Plane ≃ₜ Plane)

/-- Draw the one exact affine probe in the original common chart. -/
def probeDrawing : PlaneDrawing rationalProbeGraph where
  point b := if b then chart p.finish else chart p.start
  point_injective a b same := by
    cases a <;> cases b <;> simp at same ⊢
    · exact p.different same
    · exact p.different same.symm
  curve _ := ⟨fun t : I => chart (p.atTime t),by unfold atTime; fun_prop⟩
  curve_zero _ := by simp [atTime,rationalProbeGraph]
  curve_one _ := by simp [atTime_eq_lineMap,rationalProbeGraph]
  interior_injective a b s t _ _ same :=
    ⟨Subsingleton.elim a b,Subtype.ext (p.atTime_injective (chart.injective same))⟩
  interior_avoids _ t atT v hit := by
    have away := p.interior_ne_end (show (t : ℝ) ∈ Ioo 0 1 from atT)
    cases v
    · exact away.1 (chart.injective hit)
    · exact away.2 (chart.injective hit)

/-- The probe drawing follows the probe in the chart. -/
@[simp] theorem probeDrawing_apply (e : Unit) (t : I) :
    (p.probeDrawing chart).curve e t = chart (p.atTime t) := rfl

/-- The probe drawing starts at the probe start. -/
@[simp] theorem probeDrawing_start : (p.probeDrawing chart).point false = chart p.start := rfl
/-- The probe drawing finishes at the probe finish. -/
@[simp] theorem probeDrawing_finish : (p.probeDrawing chart).point true = chart p.finish := rfl

end SweptLinearPiece

end PlanarHom.MultiGraph
