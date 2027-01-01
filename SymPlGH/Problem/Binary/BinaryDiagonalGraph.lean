module

public import PlanarHom.PlanarGadgetInsertion
public import PlanarHom.ColoredSeriesGadget

/-!
# Diagonal readout of an outer-cofacial binary

The two terminals are identified as one outer-face vertex. A strip
drawing can bring both endpoints to the same point while keeping
every interior curve segment and vertex distinct.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

open MultiGraph unitInterval
open scoped Classical

variable {V E : Type}

def mergeTerminals : Bool ⊕ V → Unit ⊕ V :=
  Sum.elim (fun _ => Sum.inl ()) Sum.inr

/-- The graph of a diagonal readout, with root `.inl ()`. -/
def diagonalGraph (G : TwoTerminal V E) : MultiGraph (Unit ⊕ V) E where
  src e := mergeTerminals (G.src e)
  dst e := mergeTerminals (G.dst e)

def mergeHeight (p : I × I) : ℝ :=
  (p.2 : ℝ) + (p.1 : ℝ) * (1 - (p.1 : ℝ))

private theorem mergeHeight_nonneg (p : I × I) : 0 ≤ mergeHeight p :=
  add_nonneg p.2.property.1 (mul_nonneg p.1.property.1 (sub_nonneg.mpr p.1.property.2))

private theorem mergeHeight_pos {p : I × I} (inside : Inside p.1) :
    0 < mergeHeight p :=
  add_pos_of_nonneg_of_pos p.2.property.1 (mul_pos inside.1 (sub_pos.mpr inside.2))

def mergePoint : C(I × I, Plane) where
  toFun p := (mergeHeight p * (p.1 : ℝ), mergeHeight p)
  continuous_toFun := by
    unfold mergeHeight
    fun_prop

theorem mergePoint_zero : mergePoint ((0,0) : I × I) = 0 := by
  ext <;> simp [mergePoint, mergeHeight]

theorem mergePoint_one : mergePoint ((1,0) : I × I) = 0 := by
  ext <;> simp [mergePoint, mergeHeight]

theorem mergePoint_ne_zero {p : I × I} (inside : Inside p.1) :
    mergePoint p ≠ 0 := by
  intro eq
  have h : mergeHeight p = 0 := congrArg Prod.snd eq
  exact (mergeHeight_pos inside).ne' h

theorem mergePoint_injective_of_inside {p q : I × I}
    (inside : Inside p.1) (eq : mergePoint p = mergePoint q) :
    p = q := by
  have y : mergeHeight p = mergeHeight q := congrArg Prod.snd eq
  have x : mergeHeight p * (p.1 : ℝ) = mergeHeight q * (q.1 : ℝ) :=
    congrArg Prod.fst eq
  rw [← y] at x
  have sameX := mul_left_cancel₀ (mergeHeight_pos inside).ne' x
  apply Prod.ext (Subtype.ext sameX) (Subtype.ext ?_)
  unfold mergeHeight at y
  rw [sameX] at y
  exact add_right_cancel y

/-- A concrete drawing of the merged graph, with the root at the
origin and all other vertices strictly above the horizontal axis. -/
def StripDrawing.diagonalDrawing {G : TwoTerminal V E} (D : StripDrawing G) :
    PlaneDrawing G.diagonalGraph where
  point := Sum.elim (fun _ => 0) (fun w => mergePoint (D.point (Sum.inr w)))
  point_injective := by
    rintro (⟨⟩ | v) (⟨⟩ | w) h
    · rfl
    · exact ((mergePoint_ne_zero (D.internal_inside w)) h.symm).elim
    · exact ((mergePoint_ne_zero (D.internal_inside v)) h).elim
    · exact congrArg Sum.inr (Sum.inr.inj (D.point_injective
        (mergePoint_injective_of_inside (D.internal_inside v) h)))
  curve e := mergePoint.comp (D.curve e)
  curve_zero e := by
    rw [ContinuousMap.comp_apply, D.curve_zero]
    change mergePoint (D.point (G.src e)) =
      Sum.elim (fun _ => 0) (fun w => mergePoint (D.point (Sum.inr w)))
        (mergeTerminals (G.src e))
    rcases G.src e with (b | v)
    · cases b
      · simp only [D.left, mergePoint_zero, mergeTerminals, Sum.elim_inl]
      · simp only [D.right, mergePoint_one, mergeTerminals, Sum.elim_inl]
    · rfl
  curve_one e := by
    rw [ContinuousMap.comp_apply, D.curve_one]
    change mergePoint (D.point (G.dst e)) =
      Sum.elim (fun _ => 0) (fun w => mergePoint (D.point (Sum.inr w)))
        (mergeTerminals (G.dst e))
    rcases G.dst e with (b | v)
    · cases b
      · simp only [D.left, mergePoint_zero, mergeTerminals, Sum.elim_inl]
      · simp only [D.right, mergePoint_one, mergeTerminals, Sum.elim_inl]
    · rfl
  interior_injective e f s t hs ht eq :=
    D.interior_injective e f s t hs ht
      (mergePoint_injective_of_inside (D.curve_inside e s hs) eq)
  interior_avoids e t ht vertex eq := by
    rcases vertex with (⟨⟩ | v)
    · exact mergePoint_ne_zero (D.curve_inside e t ht) eq
    · exact D.interior_avoids e t ht (Sum.inr v)
        (mergePoint_injective_of_inside (D.curve_inside e t ht) eq)

/-- The retained root is on the outer face of a drawing of the
diagonal graph. -/
theorem PlanarEdgeGadget.diagonalGraph_outer [Finite V] [Finite E]
    {G : TwoTerminal V E} (plane : PlanarEdgeGadget G) :
    ∃ D : PlaneDrawing G.diagonalGraph, D.OuterCofacial (.inl ()) (.inl ()) := by
  obtain ⟨strip⟩ := plane.exists_stripDrawing
  let D := strip.diagonalDrawing
  refine ⟨D, D.outerCofacial_of_upperHalfPlane ?_ (.inl ()) (.inl ()) rfl rfl⟩
  intro p hp
  rcases hp with hv | he
  · obtain ⟨v, rfl⟩ := hv
    rcases v with (⟨⟩ | v)
    · exact le_rfl
    · exact mergeHeight_nonneg (strip.point (Sum.inr v))
  · simp only [Set.mem_iUnion, Set.mem_range] at he
    obtain ⟨e,t,rfl⟩ := he
    exact mergeHeight_nonneg (strip.curve e t)

/-- The value of the graph with its merged vertex pinned is exactly
the diagonal binary. All original occurrence tables and private
vertex weights are retained. -/
theorem coloredSignature_diagonalGraph
    {C R : Type} [Fintype V] [Fintype E] [Fintype C] [CommSemiring R]
    (G : TwoTerminal V E) (W : E → Matrix C C R) (weights : C → R) (root : C) :
    coloredSignature G W weights root root =
      ∑ colour : V → C,
        (∏ i, weights (colour i)) * ∏ e,
          W e (Sum.elim (fun _ => root) colour (G.diagonalGraph.src e))
            (Sum.elim (fun _ => root) colour (G.diagonalGraph.dst e)) := by
  have same (colour : V → C) (v : Bool ⊕ V) :
      extend root root colour v = Sum.elim (fun _ => root) colour (mergeTerminals v) := by
    rcases v with (b | i)
    · cases b <;> rfl
    · rfl
  simp only [coloredSignature, diagonalGraph, same]

end PlanarHom.TwoTerminal
