module

public import SymPlGH.Problem.TriangleZigzagFrame
public import SymPlGH.Problem.TriangleZigzagCharges
public import PlanarHom.PlanarGadgetInsertion
public import PlanarHom.RootedPlanarity

/-!
# Ordered sorted plane input for the triangle zigzag

The prism's marked face supplies an ordered pair of boundary vertices.
Each arm retains its own physical occurrence count after thickening.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom PlanarHom.MultiGraph unitInterval

/-- The numbered sorted source before opening any parallel bundles. -/
def frameCode (j : ℕ) : GraphCode where
  leftVertices := 6 * j + 6
  rightVertices := 6 * j + 6
  edges := List.ofFn fun e : Fin ((6 * j + 6) * 3) =>
    let p := (finProdFinEquiv : Site j × Fin 3 ≃ _).symm e
    ((armRow p.1 p.2).val, p.1.val)

/-- Numbered edge locations retain the column and the arm. -/
def edgeNumber (j : ℕ) : Site j × Fin 3 ≃ Fin (frameCode j).edges.length :=
  finProdFinEquiv.trans (finCongr (by unfold frameCode; rw [List.length_ofFn]))

/-- The edge of the frame code at an arm joins its row and site. -/
theorem frameCode_get (j : ℕ) (p : Site j × Fin 3) :
    (frameCode j).edges.get (edgeNumber j p) = ((armRow p.1 p.2).val, p.1.val) := by
  let ends (e : Fin ((6 * j + 6) * 3)) : ℕ × ℕ :=
    let q := (finProdFinEquiv : Site j × Fin 3 ≃ _).symm e
    ((armRow q.1 q.2).val, q.1.val)
  let i : Fin (List.ofFn ends).length := edgeNumber j p
  change (List.ofFn ends).get i = _
  calc
    _ = ends (Fin.cast List.length_ofFn i) := List.get_ofFn ends i
    _ = ends (finProdFinEquiv p) := congrArg ends (Fin.ext rfl)
    _ = _ := congrArg (fun q : Site j × Fin 3 => ((armRow q.1 q.2).val, q.1.val))
      (Equiv.symm_apply_apply finProdFinEquiv p)

/-- The triangle zigzag frame code is valid. -/
theorem frameCode_valid (j : ℕ) : (frameCode j).Valid := by
  intro e
  obtain ⟨p, rfl⟩ := (edgeNumber j).surjective e
  rw [frameCode_get]
  exact ⟨(armRow p.1 p.2).isLt, p.1.isLt⟩

private def frameCodeIncidence (j : ℕ) : IncidenceEquiv
    ((frame j).withEdge (.inl 0) (.inl 1))
    ((toPlanarHomGraph ((frameCode j).toGraph (frameCode_valid j))).withEdge
      (.inl (0 : Site j)) (.inl (1 : Site j))) where
  vertex := Equiv.refl _
  edge := Equiv.sumCongr (edgeNumber j) (Equiv.refl Unit)
  src_eq := by
    rintro (p | ⟨⟩)
    · exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst (frameCode_get j p)))
    · rfl
  dst_eq := by
    rintro (p | ⟨⟩)
    · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd (frameCode_get j p)))
    · rfl

private theorem orderedDrawing_of_augmented_planar {V E : Type*} [Finite V] [Finite E]
    (G : MultiGraph V E) (u v : V) (ne : u ≠ v) (planar : (G.withEdge u v).Planar) :
    ∃ d : PlaneDrawing G, (∀ x, 0 ≤ (d.point x).2) ∧
      (∀ e t, Inside t → 0 < (d.curve e t).2) ∧ d.point u = (0, 0) ∧ d.point v = (1, 0) := by
  obtain ⟨augmented⟩ := planar
  obtain ⟨straight, contact⟩ := augmented.withoutAddedEdge_cofacial.exists_straightTerminalDrawing ne
  obtain ⟨d, noSlit, left, right⟩ := straight.exists_normalizedSlitDrawing ne contact
  refine ⟨d.openSlit noSlit, ?_, ?_, d.openSlit_root noSlit left, ?_⟩
  · exact fun _ => SlitOpening.height_nonneg _
  · intro e t ht
    have l : d.curve e t ≠ (0, 0) := fun eq => d.interior_avoids e t ht u (eq.trans left.symm)
    have r : d.curve e t ≠ (1, 0) := fun eq => d.interior_avoids e t ht v (eq.trans right.symm)
    change 0 < SlitOpening.height (d.curve e t)
    unfold SlitOpening.height
    refine mul_pos (mul_pos (SlitOpening.horizontal_pos l) (sub_pos.mpr (SlitOpening.horizontal_lt_one r))) ?_
    let x := SlitOpening.stereographic (d.curve e t)
    have positive : 0 < (1 : ℝ) + |x| := by positivity
    have strict : -1 < SlitOpening.squash x := by
      rw [SlitOpening.squash, lt_div_iff₀ positive]
      linarith only [neg_abs_le x]
    change 0 < 1 + SlitOpening.squash x
    linarith only [strict]
  · have h : d.slitPoint noSlit v = ⟨(1, 0), by simp⟩ := Subtype.ext right
    change TwoTerminal.StripDrawing.squareInPlane (SlitOpening.toSquare (d.slitPoint noSlit v)) = _
    rw [h, SlitOpening.toSquare_right]
    rfl

theorem TriangleZigzagPlane.codeDrawing (j : ℕ) :
    ∃ d : PlaneDrawing (toPlanarHomGraph ((frameCode j).toGraph (frameCode_valid j))),
      (∀ v, 0 ≤ (d.point v).2) ∧ (∀ e t, Inside t → 0 < (d.curve e t).2) ∧
      d.point (.inl (0 : Site j)) = (0, 0) ∧ d.point (.inl (1 : Site j)) = (1, 0) := by
  apply orderedDrawing_of_augmented_planar _ _ _ (by
    intro h
    have hval := congrArg (fun i : Site j => i.val) (Sum.inl.inj h)
    exact (show (0 : ℕ) ≠ 1 by decide) hval)
  exact (frameCodeIncidence j).planar_iff.mp (frame_augmented_planar j)
open TriangleZigzagPlane

/-- The actual sorted plane frame. -/
def framePlane (j : ℕ) : PlaneInput :=
  ⟨frameCode j, frameCode_valid j, fromPlanarHomGraph_isPlane ⟨(codeDrawing j).choose⟩⟩

/-- The two ports of the triangle zigzag, the first two left sites. -/
def ports (j : ℕ) : Fin 2 ↪ Site j ⊕ Site j :=
  ⟨fun i => Sum.inl ⟨i.val, by have h := i.isLt; omega⟩,
    fun _ _ eq => Fin.ext (congrArg (fun i : Site j => i.val) (Sum.inl.inj eq))⟩

/-- The triangle zigzag frame has its ports in order on the boundary. -/
theorem framePlane_ordered (j : ℕ) : (framePlane j).HasOrderedBoundary (ports j) := by
  obtain ⟨d, point, curve, left, right⟩ := codeDrawing j
  refine ⟨d, point, curve, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact congrArg Prod.snd left
    · exact congrArg Prod.snd right
  · intro i k less
    have h : i = 0 ∧ k = 1 := by fin_cases i <;> fin_cases k <;> simp_all
    obtain ⟨rfl, rfl⟩ := h
    change (d.point (.inl (0 : Site j))).1 < (d.point (.inl (1 : Site j))).1
    rw [left, right]
    norm_num

end SymPlGH.TwoSorted.TriangleZigzag
