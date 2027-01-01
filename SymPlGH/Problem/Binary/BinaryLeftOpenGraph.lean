module

public import SymPlGH.Problem.Local.LocalPeriodRawType
public import PlanarHom.GraphDegreeSemantics
public import PlanarHom.PlaneDrawingMap
public import PlanarHom.TwoTerminalParallelDegree
public import PlanarHom.TwoTerminalParallelStrip

/-!
# Numbered plane graphs with two open left vertices

The two left ports have a common order and are disjoint from the
private vertices. Parallel composition identifies the ports in that
order and keeps both the private vertices and the occurrences apart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

/-- The incidences of an unmarked binary gadget on the left shore. -/
structure LeftOpenGraph (L R E : Type) where
  left : E → Fin 2 ⊕ L
  right : E → R

namespace LeftOpenGraph

variable {L R E L' R' E' : Type}

/-- The same vertices in the two-terminal convention. -/
def vertexOrder (L R : Type) : ((Fin 2 ⊕ L) ⊕ R) ≃ Bool ⊕ (L ⊕ R) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr finTwoEquiv (Equiv.refl _))

/-- The two-terminal graph of a left-open graph. -/
def twoTerminal (G : LeftOpenGraph L R E) : TwoTerminal (L ⊕ R) E where
  src e := vertexOrder L R (.inl (G.left e))
  dst e := Sum.inr (Sum.inr (G.right e))

/-- The parallel composition of two left-open graphs. -/
def parallel (G : LeftOpenGraph L R E) (H : LeftOpenGraph L' R' E') :
    LeftOpenGraph (L ⊕ L') (R ⊕ R') (E ⊕ E') where
  left := Sum.elim (fun e => Sum.map id Sum.inl (G.left e)) (fun e => Sum.map id Sum.inr (H.left e))
  right := Sum.elim (fun e => Sum.inl (G.right e)) (fun e => Sum.inr (H.right e))

/-- The incidence equivalence of a parallel composition. -/
def parallelIncidence (G : LeftOpenGraph L R E) (H : LeftOpenGraph L' R' E') :
    IncidenceEquiv (G.twoTerminal.parallel H.twoTerminal) (G.parallel H).twoTerminal where
  vertex := Equiv.sumCongr (Equiv.refl _) (Equiv.sumSumSumComm L R L' R')
  edge := Equiv.refl _
  src_eq := by
    rintro (e | e)
    · change vertexOrder _ _ (.inl (Sum.map id Sum.inl (G.left e))) =
        (Equiv.sumCongr (Equiv.refl _) (Equiv.sumSumSumComm L R L' R'))
          (TwoTerminal.parallelLeft (vertexOrder L R (.inl (G.left e))))
      rcases G.left e with (p | v) <;> rfl
    · change vertexOrder _ _ (.inl (Sum.map id Sum.inr (H.left e))) =
        (Equiv.sumCongr (Equiv.refl _) (Equiv.sumSumSumComm L R L' R'))
          (TwoTerminal.parallelRight (vertexOrder L' R' (.inl (H.left e))))
      rcases H.left e with (p | v) <;> rfl
  dst_eq := by rintro (e | e) <;> rfl

variable [Fintype L] [Fintype R] [Fintype E]

/-- A numbering of the left vertices with the two open ones first. -/
def leftNumber (L : Type) [Fintype L] : Fin 2 ⊕ L ≃ Fin (2 + Fintype.card L) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin L)).trans finSumFinEquiv

/-- The numbered endpoints of an edge. -/
def endNumbers (G : LeftOpenGraph L R E) (e : E) :
    Fin (2 + Fintype.card L) × Fin (Fintype.card R) :=
  (leftNumber L (G.left e), Fintype.equivFin R (G.right e))

/-- The official code numbers the ordered ports before the private
left vertices. Every original occurrence has its own position. -/
def code (G : LeftOpenGraph L R E) : GraphCode where
  leftVertices := 2 + Fintype.card L
  rightVertices := Fintype.card R
  edges := List.ofFn fun i : Fin (Fintype.card E) =>
    let ends := G.endNumbers ((Fintype.equivFin E).symm i)
    (ends.1.val, ends.2.val)

/-- A numbering of the edges. -/
def edgeNumber (G : LeftOpenGraph L R E) : E ≃ Fin G.code.edges.length :=
  (Fintype.equivFin E).trans (finCongr (by unfold code; rw [List.length_ofFn]))

/-- The edge of the graph code at the number of `e` has the numbered endpoints of `e`. -/
theorem code_get (G : LeftOpenGraph L R E) (e : E) :
    G.code.edges.get (G.edgeNumber e) = ((G.endNumbers e).1.val, (G.endNumbers e).2.val) := by
  let ends (t : E) := ((G.endNumbers t).1.val, (G.endNumbers t).2.val)
  let read (i : Fin (Fintype.card E)) := ends ((Fintype.equivFin E).symm i)
  let i : Fin (List.ofFn read).length := G.edgeNumber e
  change (List.ofFn read).get i = _
  calc
    _ = read (Fin.cast List.length_ofFn i) := List.get_ofFn read i
    _ = read (Fintype.equivFin E e) := congrArg read (Fin.ext rfl)
    _ = _ := congrArg ends (Equiv.symm_apply_apply (Fintype.equivFin E) e)

/-- The graph code of a left-open graph is valid. -/
theorem code_valid (G : LeftOpenGraph L R E) : G.code.Valid := by
  intro n
  obtain ⟨e, rfl⟩ := G.edgeNumber.surjective n
  rw [code_get]
  exact ⟨(G.endNumbers e).1.isLt, (G.endNumbers e).2.isLt⟩

/-- In the graph code of a left-open graph, the left endpoint of the edge numbered by `e` is the
    left endpoint number of `e`. -/
theorem code_left_at (G : LeftOpenGraph L R E) (e : E) :
    (⟨(G.code.edges.get (G.edgeNumber e)).1, (G.code_valid (G.edgeNumber e)).1⟩ :
      Fin G.code.leftVertices) = (G.endNumbers e).1 :=
  Fin.ext (congrArg Prod.fst (G.code_get e))

/-- In the graph code of a left-open graph, the right endpoint of the edge numbered by `e` is the
    right endpoint number of `e`. -/
theorem code_right_at (G : LeftOpenGraph L R E) (e : E) :
    (⟨(G.code.edges.get (G.edgeNumber e)).2, (G.code_valid (G.edgeNumber e)).2⟩ :
      Fin G.code.rightVertices) = (G.endNumbers e).2 :=
  Fin.ext (congrArg Prod.snd (G.code_get e))

/-- A numbering of all vertices. -/
def vertexNumber (L R : Type) [Fintype L] [Fintype R] :
    Bool ⊕ (L ⊕ R) ≃ Fin (2 + Fintype.card L) ⊕ Fin (Fintype.card R) :=
  (vertexOrder L R).symm.trans (Equiv.sumCongr (leftNumber L) (Fintype.equivFin R))

/-- The incidence equivalence with the graph of the code. -/
def codeIncidence (G : LeftOpenGraph L R E) :
    IncidenceEquiv G.twoTerminal (toPlanarHomGraph (G.code.toGraph G.code_valid)) where
  vertex := vertexNumber L R
  edge := G.edgeNumber
  src_eq e := by
    have matchVertex : vertexNumber L R (G.twoTerminal.src e) = Sum.inl (G.endNumbers e).1 := by
      unfold vertexNumber twoTerminal endNumbers
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
    exact (congrArg Sum.inl (G.code_left_at e)).trans matchVertex.symm
  dst_eq e := congrArg Sum.inr (G.code_right_at e)

/-- Finite numbering keeps the drawing and every edge occurrence. -/
def planeInput (G : LeftOpenGraph L R E) (drawing : TwoTerminal.StripDrawing G.twoTerminal) :
    PlaneInput :=
  ⟨G.code, G.code_valid, fromPlanarHomGraph_isPlane
    ⟨drawing.toPlaneDrawing.transport G.codeIncidence⟩⟩

/-- The two open ports. -/
def ports (G : LeftOpenGraph L R E) : Fin 2 ↪ Fin G.code.leftVertices ⊕ Fin G.code.rightVertices :=
  ⟨fun i => Sum.inl (leftNumber L (.inl i)),
    fun _ _ h => Sum.inl.inj ((leftNumber L).injective (Sum.inl.inj h))⟩

private def rise : C(Plane, Plane) where
  toFun p := (p.1, p.2 + p.1 * (1 - p.1))
  continuous_toFun := by fun_prop

private theorem rise_injective : Function.Injective rise := by
  intro p q eq
  have fst := congrArg Prod.fst eq
  have snd := congrArg Prod.snd eq
  change p.1 = q.1 at fst
  change p.2 + p.1 * (1 - p.1) = q.2 + q.1 * (1 - q.1) at snd
  rw [fst] at snd
  exact Prod.ext fst (add_right_cancel snd)

/-- The plane input of a left-open graph with a strip drawing has its boundary in order. -/
theorem planeInput_ordered (G : LeftOpenGraph L R E) (drawing : TwoTerminal.StripDrawing G.twoTerminal) :
    (G.planeInput drawing).HasOrderedBoundary G.ports := by
  let d := HardcoreLogicGadgets.mapPlaneDrawing drawing.toPlaneDrawing rise rise_injective
  let numbered := d.transport G.codeIncidence
  have point_at (i : Fin 2) : numbered.point (G.ports i) = d.point (.inl (finTwoEquiv i)) := by
    have same : G.codeIncidence.vertex (.inl (finTwoEquiv i)) = G.ports i := by
      change vertexNumber L R (vertexOrder L R (.inl (.inl i))) = _
      simp only [vertexNumber, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    change d.point (G.codeIncidence.vertex.symm (G.ports i)) = _
    rw [← same, Equiv.symm_apply_apply]
  have left : numbered.point (G.ports 0) = (0, 0) := by
    rw [point_at]
    change rise (TwoTerminal.StripDrawing.squareInPlane (drawing.point (.inl false))) = _
    rw [drawing.left]
    norm_num [rise, TwoTerminal.StripDrawing.squareInPlane]
  have right : numbered.point (G.ports 1) = (1, 0) := by
    rw [point_at]
    change rise (TwoTerminal.StripDrawing.squareInPlane (drawing.point (.inl true))) = _
    rw [drawing.right]
    norm_num [rise, TwoTerminal.StripDrawing.squareInPlane]
  refine ⟨numbered, ?_, ?_, ?_, ?_⟩
  · intro v
    let u := G.codeIncidence.vertex.symm v
    change 0 ≤ ((drawing.point u).2 : ℝ) +
      ((drawing.point u).1 : ℝ) * (1 - ((drawing.point u).1 : ℝ))
    exact add_nonneg (drawing.point u).2.property.1
      (mul_nonneg (drawing.point u).1.property.1 (sub_nonneg.mpr (drawing.point u).1.property.2))
  · intro e t ht
    let f := G.codeIncidence.edge.symm e
    change 0 < ((drawing.curve f t).2 : ℝ) +
      ((drawing.curve f t).1 : ℝ) * (1 - ((drawing.curve f t).1 : ℝ))
    have inside := drawing.curve_inside f t ht
    exact add_pos_of_nonneg_of_pos (drawing.curve f t).2.property.1
      (mul_pos inside.1 (sub_pos.mpr inside.2))
  · intro i
    fin_cases i
    · exact congrArg Prod.snd left
    · exact congrArg Prod.snd right
  · intro i k h
    have eq : i = 0 ∧ k = 1 := by fin_cases i <;> fin_cases k <;> simp_all
    obtain ⟨rfl, rfl⟩ := eq
    change (numbered.point (G.ports 0)).1 < (numbered.point (G.ports 1)).1
    rw [left, right]
    norm_num

end LeftOpenGraph

end SymPlGH.TwoSorted
