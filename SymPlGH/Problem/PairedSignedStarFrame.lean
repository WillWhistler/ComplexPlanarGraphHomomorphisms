module

public import SymPlGH.Problem.Local.LocalPeriodRawType
public import PlanarHom.IntegerStraightDrawing

/-!
# The ordered plane frame of two signed stars

Two row centres share three right vertices. The middle one
is internal and the other two are exposed code ports.
The remaining leaves are the carrier ports. The integer
drawing puts the four exposed vertices in their passage
order along the boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PairedSignedStars

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom.MultiGraph PlanarHom.IntegerStraightDrawing unitInterval

/-- The original occurrence order gives each row four arms. -/
abbrev code : GraphCode :=
  ⟨2, 5, [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 4)]⟩

/-- The paired signed star code is valid. -/
theorem valid : code.Valid := by
  intro e
  fin_cases e <;> decide

def PairedSignedStarFrame.point : Fin 2 ⊕ Fin 5 → Point
  | .inl row => ![(2, 6), (2, 2)] row
  | .inr col => ![(0, 0), (2, 4), (4, 0), (6, 0), (2, 0)] col
open PairedSignedStarFrame

theorem PairedSignedStarFrame.certificate : Certificate (toPlanarHomGraph (code.toGraph valid)) point where
  injective := by
    change ∀ x y, point x = point y → x = y
    decide
  nondegenerate := by
    intro e
    fin_cases e <;> decide
  separated := by
    intro e f different
    revert different
    fin_cases e <;> fin_cases f <;> decide
  avoids := by
    intro e v
    fin_cases e <;> fin_cases v <;> decide

def drawing_pairedSignedStarFrame := PlanarHom.IntegerStraightDrawing.drawing certificate

/-- The fixed, unsubdivided pair of stars. -/
abbrev frame : PlaneInput := ⟨code, valid, fromPlanarHomGraph_isPlane ⟨drawing_pairedSignedStarFrame⟩⟩

/-- The four physical ports, in the order input code, input
carrier, output code, output carrier. -/
def framePorts : Fin 4 ↪ ShoreVertices frame.val :=
  ⟨fun i => .inr (![0, 4, 2, 3] i), by decide⟩

/-- The paired signed star frame has its ports in order on the boundary. -/
theorem frame_ordered : frame.HasOrderedBoundary framePorts := by
  refine ⟨drawing_pairedSignedStarFrame, ?_, ?_, ?_, ?_⟩
  · intro v
    change (0 : ℝ) ≤ ((point v).2 : ℝ)
    have h : 0 ≤ (point v).2 := by fin_cases v <;> decide
    exact_mod_cast h
  · intro e t ht
    change 0 < (1 - (t : ℝ)) *
        ((point ((toPlanarHomGraph (code.toGraph valid)).src e)).2 : ℝ) +
      (t : ℝ) * ((point ((toPlanarHomGraph (code.toGraph valid)).dst e)).2 : ℝ)
    have h : 0 < (point ((toPlanarHomGraph (code.toGraph valid)).src e)).2 := by
      fin_cases e <;> decide
    have h' : 0 ≤ (point ((toPlanarHomGraph (code.toGraph valid)).dst e)).2 := by
      fin_cases e <;> decide
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (by exact_mod_cast h))
      (mul_nonneg ht.1.le (by exact_mod_cast h'))
  · intro i
    change ((point (framePorts i)).2 : ℝ) = 0
    have zero : (point (framePorts i)).2 = 0 := by fin_cases i <;> decide
    exact_mod_cast zero
  · intro i j less
    change ((point (framePorts i)).1 : ℝ) < ((point (framePorts j)).1 : ℝ)
    have h : (point (framePorts i)).1 < (point (framePorts j)).1 := by
      revert less
      fin_cases i <;> fin_cases j <;> decide
    exact_mod_cast h

/-- Positive arms use one occurrence and negative arms use
period minus one occurrences. -/
def copies (period : ℕ) (e : Fin code.edges.length) : ℕ :=
  ![1, 1, period - 1, period - 1, period - 1, period - 1, 1, 1] e

/-- The signed pair with all bundles expanded and vertex names fixed. -/
def plane (period : ℕ) : PlaneInput := frame.replicateEdgeOccurrences (copies period)

/-- The four ordered ports of the plane frame of two signed stars. -/
def ports (period : ℕ) : Fin 4 ↪ ShoreVertices (plane period).val := framePorts

/-- The plane drawing of each period has its ports in order on the boundary. -/
theorem plane_ordered (period : ℕ) : (plane period).HasOrderedBoundary (ports period) :=
  frame_ordered.replicateEdgeOccurrences frame (copies period)

/-- Both internal row degrees close at the full period. -/
theorem leftDegree (period : ℕ) (positive : 0 < period) (v : Fin 2) :
    (plane period).val.leftDegree v = 2 * period := by
  change (code.replicateEdgeOccurrences (copies period)).leftDegree v = _
  rw [GraphCode.leftDegree_replicateEdgeOccurrences]
  fin_cases v <;> simp [Finset.sum_filter, Fin.sum_univ_succ, code, copies] <;> omega

/-- The middle degree and the four exposed degrees, in vertex order. -/
theorem rightDegree (period : ℕ) (positive : 0 < period) (v : Fin 5) :
    (plane period).val.rightDegree v = ![period, period, period, period - 1, 1] v := by
  change (code.replicateEdgeOccurrences (copies period)).rightDegree v = _
  rw [GraphCode.rightDegree_replicateEdgeOccurrences]
  fin_cases v <;> simp [Finset.sum_filter, Fin.sum_univ_succ, code, copies] <;> omega

end SymPlGH.TwoSorted.PairedSignedStars
