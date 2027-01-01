module

public import SymPlGH.Problem.ChannelRectangleValue
public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations

/-!
# Paired readouts from a rectangular drawing

Collapsing each of two opposite sides identifies its two ports.
The fold is injective on every private vertex and edge interior.
After a coordinate exchange the same construction identifies the
pairs on the other two sides.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH unitInterval
open scoped Classical Matrix

variable {V E : Type}

def sidePair (rows : Bool) : Fin 4 ⊕ V → Bool ⊕ V
  | .inl i => .inl (if rows then decide (2 ≤ i.val) else decide (i.val = 1 ∨ i.val = 2))
  | .inr v => .inr v

/-- Rows select the top and bottom pairs, and columns select the
left and right pairs. Every edge and private vertex is retained. -/
def rectangleReadout (G : MultiGraph (Fin 4 ⊕ V) E) (rows : Bool) : TwoTerminal V E where
  src e := sidePair rows (G.src e)
  dst e := sidePair rows (G.dst e)

private def oriented (rows : Bool) : C(Plane,Plane) :=
  if rows then ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩ else ContinuousMap.id _

private theorem oriented_injective (rows : Bool) : Function.Injective (oriented rows) := by
  cases rows
  · exact fun _ _ h => h
  · intro p q h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

private theorem oriented_bounds (rows : Bool) {p : Plane}
    (h : p.1 ∈ Set.Ioo (0:ℝ) 1 ∧ p.2 ∈ Set.Ioo (0:ℝ) 1) :
    (oriented rows p).1 ∈ Set.Ioo (0:ℝ) 1 ∧ (oriented rows p).2 ∈ Set.Ioo (0:ℝ) 1 := by
  cases rows
  · exact h
  · exact h.symm

private def foldSides (rows : Bool) : C(Plane,Plane) :=
  (⟨fun p => (p.1, p.1 * (1-p.1) * (1 + p.2)), by fun_prop⟩ : C(Plane,Plane)).comp
    (oriented rows)

private theorem foldSides_pos (rows : Bool) {p : Plane}
    (h : p.1 ∈ Set.Ioo (0:ℝ) 1 ∧ p.2 ∈ Set.Ioo (0:ℝ) 1) :
    0 < (foldSides rows p).2 := by
  obtain ⟨hx,hy⟩ := oriented_bounds rows h
  exact mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by linarith [hy.1])

private theorem foldSides_inj (rows : Bool) {p q : Plane}
    (h : p.1 ∈ Set.Ioo (0:ℝ) 1 ∧ p.2 ∈ Set.Ioo (0:ℝ) 1)
    (eq : foldSides rows p = foldSides rows q) : p = q := by
  let x := oriented rows p
  let y := oriented rows q
  have xEq : (foldSides rows p).1 = (foldSides rows q).1 := congrArg Prod.fst eq
  have sameX : x.1 = y.1 := xEq
  have sameY : x.1 * (1-x.1) * (1+x.2) = y.1 * (1-y.1) * (1+y.2) :=
    congrArg Prod.snd eq
  have bounds := (oriented_bounds rows h).1
  have weight : 0 < x.1 * (1-x.1) := mul_pos bounds.1 (sub_pos.mpr bounds.2)
  rw [← sameX] at sameY
  exact oriented_injective rows (Prod.ext sameX (add_left_cancel (mul_left_cancel₀ weight.ne' sameY)))

private def sidePoint : Bool → Plane
  | false => 0
  | true => (1,0)

private theorem foldSides_corner (rows : Bool) (p : Fin 4) :
    foldSides rows (channelCorner p) =
      sidePoint (if rows then decide (2 ≤ p.val) else decide (p.val = 1 ∨ p.val = 2)) := by
  cases rows <;> fin_cases p <;> norm_num [foldSides, oriented, channelCorner, sidePoint]

namespace ChannelRectangle

variable {G : MultiGraph (Fin 4 ⊕ V) E} (D : ChannelRectangle G) (rows : Bool)

private def readoutPoint : Bool ⊕ V → Plane
  | .inl b => sidePoint b
  | .inr v => foldSides rows (D.drawing.point (.inr v))

private theorem readoutPoint_eq (v : Fin 4 ⊕ V) :
    readoutPoint D rows (sidePair rows v) = foldSides rows (D.drawing.point v) := by
  rcases v with p | v
  · rw [D.corners]
    exact (foldSides_corner rows p).symm
  · rfl

private def readoutDrawing : PlaneDrawing (rectangleReadout G rows) where
  point := readoutPoint D rows
  point_injective := by
    rintro (a | v) (b | w) eq
    · have horizontal := congrArg Prod.fst eq
      by_cases same : a = b
      · exact congrArg Sum.inl same
      · change (sidePoint a).1 = (sidePoint b).1 at horizontal
        cases a <;> cases b <;> norm_num [sidePoint] at *
    · have vertical := congrArg Prod.snd eq
      have positive := foldSides_pos rows (D.privateVertices w)
      exact (positive.ne' (by cases a <;> exact vertical.symm)).elim
    · have vertical := congrArg Prod.snd eq
      have positive := foldSides_pos rows (D.privateVertices v)
      exact (positive.ne' (by cases b <;> exact vertical)).elim
    · exact D.drawing.point_injective (foldSides_inj rows (D.privateVertices v) eq) |>
        Sum.inr.inj |> congrArg Sum.inr
  curve e := (foldSides rows).comp (D.drawing.curve e)
  curve_zero e := by
    rw [ContinuousMap.comp_apply, D.drawing.curve_zero]
    exact (readoutPoint_eq D rows (G.src e)).symm
  curve_one e := by
    rw [ContinuousMap.comp_apply, D.drawing.curve_one]
    exact (readoutPoint_eq D rows (G.dst e)).symm
  interior_injective e f s t hs ht eq :=
    D.drawing.interior_injective e f s t hs ht (foldSides_inj rows (D.privateCurves e s hs) eq)
  interior_avoids e t ht vertex eq := by
    rcases vertex with b | v
    · have vertical := congrArg Prod.snd eq
      cases b <;> exact (foldSides_pos rows (D.privateCurves e t ht)).ne' vertical
    · exact D.drawing.interior_avoids e t ht (.inr v)
        (foldSides_inj rows (D.privateCurves e t ht) eq)

/-- The two retained terminals in this fold are on a common outer face. -/
theorem rectangleReadout_planar (D : ChannelRectangle G) (rows : Bool) :
    PlanarEdgeGadget (rectangleReadout G rows) := by
  let P := readoutDrawing D rows
  have point (v : Bool ⊕ V) : 0 ≤ (P.point v).2 := by
    rcases v with b | v
    · cases b <;> exact le_rfl
    · exact (foldSides_pos rows (D.privateVertices v)).le
  refine ⟨P, P.outerCofacial_of_upperHalfPlane ?_ (.inl false) (.inl true) rfl rfl⟩
  intro p hp
  rcases hp with hv | he
  · obtain ⟨v,rfl⟩ := hv
    exact point v
  · simp only [Set.mem_iUnion, Set.mem_range] at he
    obtain ⟨e,t,rfl⟩ := he
    rcases eq_or_ne t 0 with rfl | h0
    · rw [P.curve_zero]
      exact point _
    rcases eq_or_ne t 1 with rfl | h1
    · rw [P.curve_one]
      exact point _
    have ht : Inside t :=
      ⟨lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm)),
        lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))⟩
    exact (foldSides_pos rows (D.privateCurves e t ht)).le

end ChannelRectangle

variable {C : Type} [Fintype V] [Fintype E] [Fintype C]

omit [Fintype V] [Fintype C] in
private theorem extend_sidePair (rows : Bool) (a b : C) (colour : V → C)
    (v : Fin 4 ⊕ V) :
    extend a b colour (sidePair rows v) =
      Sum.elim (if rows then ![a,a,b,b] else ![a,b,b,a]) colour v := by
  rcases v with p | v
  · cases rows <;> fin_cases p <;> rfl
  · rfl

/-- The folded graph has the two specified paired coefficients. -/
theorem coloredSignature_rectangleReadout (G : MultiGraph (Fin 4 ⊕ V) E)
    (W : E → Matrix C C ℂ) (rows : Bool) :
    coloredSignature (rectangleReadout G rows) W (fun _ => 1) =
      (if rows then channelTraceReadout else channelDiagonalReadout)
        (fourTerminalChoiOperator G W (fun _ => 1)) := by
  cases rows <;> ext a b <;> simp [coloredSignature,rectangleReadout,extend_sidePair,
    channelTraceReadout,channelDiagonalReadout,fourTerminalChoiOperator,
    adjacentChoiOperator,boundaryGraphValue]

end SymPlGH
