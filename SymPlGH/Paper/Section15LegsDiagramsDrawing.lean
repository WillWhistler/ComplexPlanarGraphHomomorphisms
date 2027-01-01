module

public import SymPlGH.Paper.Section15LegsDiagrams

/-!
# Drawings for the diagrams of Section 15

Three operations on drawings in the closed upper half-plane with ordered exposed vertices, and the
value of an ordered gadget as a sum over the colours of all its vertices.

* `OrderedPortDrawing.subdivideAll`: every edge receives a midpoint;
* `MultiGraph.addStubs`, `OrderedPortDrawing.addStubs`: every exposed vertex receives a new edge to
  a new exposed vertex, and the new vertices are exposed in the old order;
* `pendantDrawing`: the drawing of one edge hanging from an exposed vertex;
* `ResidueBoundaryGadget.tensor_eq_brackets`: the value of an ordered gadget is the sum over the
  colours of all vertices of the product of the entries of the edges, of the weights, and of the
  brackets that each terminal has the given colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval

variable {V E : Type} {n : ℕ}

/-- Every edge receives a midpoint; the exposed vertices are kept. -/
def OrderedPortDrawing.subdivideAll {G : MultiGraph V E} {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) :
    OrderedPortDrawing G.subdivide (ports.trans ⟨Sum.inl, Sum.inl_injective⟩) where
  drawing := D.drawing.subdivide
  nonnegative := by
    rintro (v | e)
    · exact D.nonnegative v
    · exact (D.curves e PlaneDrawing.half PlaneDrawing.half_inside).le
  curves := by
    rintro ⟨e, b⟩ t ht
    exact D.curves e _ (PlaneDrawing.halfParameter_inside b ht)
  axis i := D.axis i
  order := D.order

/-- The graph with a new edge from each of the given vertices to a new vertex. -/
def _root_.PlanarHom.MultiGraph.addStubs (G : MultiGraph V E) (ports : Fin n → V) :
    MultiGraph (Fin n ⊕ V) (E ⊕ Fin n) where
  src := Sum.elim (fun e => .inr (G.src e)) (fun i => .inr (ports i))
  dst := Sum.elim (fun e => .inr (G.dst e)) (fun i => .inl i)

/-- The translation of the plane by one unit upwards. -/
def raiseOne : C(Plane, Plane) := ⟨fun p => (p.1, p.2 + 1), by fun_prop⟩

theorem raiseOne_injective : Function.Injective raiseOne := by
  intro p q h
  have h1 : p.1 = q.1 := by have hh := congrArg Prod.fst h; exact hh
  have h2 : p.2 + 1 = q.2 + 1 := by have hh := congrArg Prod.snd h; exact hh
  exact Prod.ext h1 (add_right_cancel h2)

/-- The vertical segment from the point at height one above `x` down to the axis. -/
def stubCurve (x : ℝ) : C(I, Plane) := ⟨fun t => (x, 1 - (t : ℝ)), by fun_prop⟩

/-- Every exposed vertex receives a new edge to a new vertex, and the new vertices are exposed in
the old order: the drawing is moved up by one unit, and the new edges are vertical segments. -/
def OrderedPortDrawing.addStubs {G : MultiGraph V E} {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports) :
    OrderedPortDrawing (G.addStubs ports) ⟨Sum.inl, Sum.inl_injective⟩ where
  drawing :=
    { point := Sum.elim (fun i => ((D.drawing.point (ports i)).1, 0)) (fun v => raiseOne (D.drawing.point v))
      point_injective := by
        rintro (i | v) (j | w) h
        · have h1 : (D.drawing.point (ports i)).1 = (D.drawing.point (ports j)).1 := by
            have hh := congrArg Prod.fst h; exact hh
          exact congrArg Sum.inl (D.order.injective h1)
        · exfalso
          have h2 : (0 : ℝ) = (D.drawing.point w).2 + 1 := by have hh := congrArg Prod.snd h; exact hh
          linarith [D.nonnegative w]
        · exfalso
          have h2 : (D.drawing.point v).2 + 1 = (0 : ℝ) := by have hh := congrArg Prod.snd h; exact hh
          linarith [D.nonnegative v]
        · exact congrArg Sum.inr (D.drawing.point_injective (raiseOne_injective h))
      curve := Sum.elim (fun e => raiseOne.comp (D.drawing.curve e))
        (fun i => stubCurve (D.drawing.point (ports i)).1)
      curve_zero := by
        rintro (e | i)
        · change raiseOne (D.drawing.curve e 0) = raiseOne (D.drawing.point (G.src e))
          rw [D.drawing.curve_zero]
        · change ((D.drawing.point (ports i)).1, 1 - ((0 : I) : ℝ)) =
            ((D.drawing.point (ports i)).1, (D.drawing.point (ports i)).2 + 1)
          rw [D.axis i]
          simp
      curve_one := by
        rintro (e | i)
        · change raiseOne (D.drawing.curve e 1) = raiseOne (D.drawing.point (G.dst e))
          rw [D.drawing.curve_one]
        · change ((D.drawing.point (ports i)).1, 1 - ((1 : I) : ℝ)) = ((D.drawing.point (ports i)).1, 0)
          simp
      interior_injective := by
        rintro (e | i) (f | j) s t hs ht h
        · obtain ⟨rfl, rfl⟩ := D.drawing.interior_injective e f s t hs ht (raiseOne_injective h)
          exact ⟨rfl, rfl⟩
        · exfalso
          have h2 : (D.drawing.curve e s).2 + 1 = 1 - (t : ℝ) := by have hh := congrArg Prod.snd h; exact hh
          linarith [D.curves e s hs, ht.1]
        · exfalso
          have h2 : 1 - (s : ℝ) = (D.drawing.curve f t).2 + 1 := by have hh := congrArg Prod.snd h; exact hh
          linarith [D.curves f t ht, hs.1]
        · have h1 : (D.drawing.point (ports i)).1 = (D.drawing.point (ports j)).1 := by have hh := congrArg Prod.fst h; exact hh
          have h2 : 1 - (s : ℝ) = 1 - (t : ℝ) := by have hh := congrArg Prod.snd h; exact hh
          obtain rfl : i = j := D.order.injective h1
          exact ⟨rfl, Subtype.ext (by linarith)⟩
      interior_avoids := by
        rintro (e | i) t ht (j | v) h
        · have h2 : (D.drawing.curve e t).2 + 1 = (0 : ℝ) := by have hh := congrArg Prod.snd h; exact hh
          linarith [D.curves e t ht]
        · exact D.drawing.interior_avoids e t ht v (raiseOne_injective h)
        · have h2 : 1 - (t : ℝ) = (0 : ℝ) := by have hh := congrArg Prod.snd h; exact hh
          linarith [ht.2]
        · have h2 : 1 - (t : ℝ) = (D.drawing.point v).2 + 1 := by have hh := congrArg Prod.snd h; exact hh
          linarith [D.nonnegative v, ht.1] }
  nonnegative := by
    rintro (i | v)
    · exact le_refl (0 : ℝ)
    · change (0 : ℝ) ≤ (D.drawing.point v).2 + 1
      linarith [D.nonnegative v]
  curves := by
    rintro (e | i) t ht
    · change (0 : ℝ) < (D.drawing.curve e t).2 + 1
      linarith [D.curves e t ht]
    · change (0 : ℝ) < 1 - (t : ℝ)
      linarith [ht.2]
  axis _ := rfl
  order := D.order

/-- One edge hanging from a root. -/
def pendantGraph : RootedGraph Unit Unit where
  src _ := .inl PUnit.unit
  dst _ := .inr ()

/-- The drawing of one edge hanging from an exposed vertex. -/
def pendantDrawing : OrderedBoundaryDrawing (rootedPortGraph pendantGraph) where
  drawing :=
    { point := Sum.elim (fun _ => (0, 0)) (fun _ => (0, 1))
      point_injective := by
        rintro (i | v) (j | w) h
        · exact congrArg Sum.inl (Subsingleton.elim i j)
        · exact absurd (congrArg Prod.snd h) (by norm_num)
        · exact absurd (congrArg Prod.snd h) (by norm_num)
        · rfl
      curve _ := ⟨fun t => (0, (t : ℝ)), by fun_prop⟩
      curve_zero _ := by
        change ((0 : ℝ), ((0 : I) : ℝ)) = (0, 0)
        simp
      curve_one _ := by
        change ((0 : ℝ), ((1 : I) : ℝ)) = (0, 1)
        simp
      interior_injective := by
        intro e f s t _ _ h
        exact ⟨rfl, Subtype.ext (congrArg Prod.snd h)⟩
      interior_avoids := by
        rintro e t ht (j | w) h
        · have h2 : (t : ℝ) = 0 := by have hh := congrArg Prod.snd h; exact hh
          linarith [ht.1]
        · have h2 : (t : ℝ) = 1 := by have hh := congrArg Prod.snd h; exact hh
          linarith [ht.2] }
  boundaryAxis _ := rfl
  boundaryOrder := Subsingleton.strictMono _
  privateVertices _ := by
    change (0 : ℝ) < 1
    norm_num
  privateCurves _ t ht := ht.1

end SymPlGH

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- The colour of a vertex in a colouring of the two sides. -/
def vertexColour {a b : ℕ} (la : Fin a → Fin l) (ra : Fin b → Fin r) : Fin a ⊕ Fin b → Fin l ⊕ Fin r :=
  Sum.elim (fun v => Sum.inl (la v)) (fun v => Sum.inr (ra v))

/-- **The value of an ordered gadget** is the sum, over the colours of all its vertices, of the
product of the entries of the edges, of the weights at the vertices, and of the brackets that
each terminal has the given colour. -/
theorem tensor_eq_brackets (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r) :
    G.tensor colour =
      ∑ la : Fin G.input.graph.val.leftVertices → Fin l, ∑ ra : Fin G.input.graph.val.rightVertices → Fin r,
        (∏ e, P.block (la (G.input.graph.val.leftEnd (Classical.choose G.input.graph.property) e))
          (ra (G.input.graph.val.rightEnd (Classical.choose G.input.graph.property) e))) *
        (∏ v, gradedProductTable P.leftFields (G.input.leftMarks v) (la v)) *
        (∏ v, gradedProductTable P.rightFields (G.input.rightMarks v) (ra v)) *
        ∏ i, if colour i = vertexColour la ra (G.ports i) then 1 else 0 := by
  rw [tensor_eq_weightedRead]
  unfold weightedRead
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · rw [ite_eq_left typed]
    unfold GraphCode.weightedBaseValue
    refine Finset.sum_congr rfl fun la _ => Finset.sum_congr rfl fun ra _ => ?_
    have key : (∏ i, if colour i = vertexColour la ra (G.ports i) then (1 : P.field.K) else 0) =
        (∏ v, pinIndicator (boundaryLeftPin G.ports colour v) (la v)) *
          ∏ v, pinIndicator (boundaryRightPin G.ports colour v) (ra v) := by
      have split := Fintype.prod_sum_type (fun v : Fin G.input.graph.val.leftVertices ⊕ Fin G.input.graph.val.rightVertices =>
        Sum.elim (fun v => pinIndicator (F := P.field.K) (boundaryLeftPin G.ports colour v) (la v))
          (fun v => pinIndicator (F := P.field.K) (boundaryRightPin G.ports colour v) (ra v)) v)
      simp only [Sum.elim_inl, Sum.elim_inr] at split
      rw [← split]
      refine Fintype.prod_of_injective G.ports G.ports.injective _ _ ?_ ?_
      · intro v hv
        have none : portState G.ports colour v = none := by
          have h : ¬ ∃ i, G.ports i = v := hv
          simp [portState, h]
        rcases v with v | v
        · simp [boundaryLeftPin, none, pinIndicator]
        · simp [boundaryRightPin, none, pinIndicator]
      · intro i
        have hit : ∃ j, G.ports j = G.ports i := ⟨i, rfl⟩
        have same : Classical.choose hit = i := G.ports.injective (Classical.choose_spec hit)
        have state : portState G.ports colour (G.ports i) = some (colour i) := by
          simp only [portState, dite_eq_left hit, same]
        have sideColour := typed i
        have sidePort := G.typed i
        rcases hp : G.ports i with v | v
        · rw [hp] at state sidePort
          rcases hc : colour i with x | y
          · simp only [vertexColour, Sum.elim_inl, boundaryLeftPin, state, hc, Option.bind_some, leftState,
              pinIndicator, Sum.inl.injEq]
            exact if_congr eq_comm rfl rfl
          · rw [hc] at sideColour
            rw [← sidePort] at sideColour
            exact absurd sideColour (by simp [shoreSide])
        · rw [hp] at state sidePort
          rcases hc : colour i with x | y
          · rw [hc] at sideColour
            rw [← sidePort] at sideColour
            exact absurd sideColour (by simp [shoreSide])
          · simp only [vertexColour, Sum.elim_inr, boundaryRightPin, state, hc, Option.bind_some, rightState,
              pinIndicator, Sum.inr.injEq]
            exact if_congr eq_comm rfl rfl
    rw [key, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  · rw [ite_eq_right typed]
    obtain ⟨i, wrong⟩ := not_forall.mp typed
    symm
    refine Finset.sum_eq_zero fun la _ => Finset.sum_eq_zero fun ra _ => ?_
    have zero : (∏ i, if colour i = vertexColour la ra (G.ports i) then (1 : P.field.K) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun same => wrong ?_)
      rw [same, ← G.typed i]
      rcases G.ports i with v | v <;> rfl
    rw [zero, mul_zero]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
