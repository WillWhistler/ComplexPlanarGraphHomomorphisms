module

public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.Problem.ExposedTernaryAdjacentDressing

/-!
# Adding a loop at an exposed vertex

A vertical shear, positive only on a short interval to the left of the
exposed vertex and zero at every exposed point, lifts the old drawing
and frees a region `0 < y < rise x` above that interval. The new loop
`t ↦ (x_j - (δ/2) sin πt, (δ²/16) sin πt (2 - cos πt))` lies in this
region, is injective on its interior, and returns to the vertex. All old
edge and vertex names are retained.

* `OrderedBoundaryDrawing.addBoundaryLoop`: the drawing with one loop added
  at a boundary vertex;
* `orderedBoundaryTensor_mul_loop_actual`: multiplying an ordered boundary
  tensor by the diagonal of an allowed table at one mark stays in the
  ordered boundary values (the loop is an edge occurrence at that mark).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedBoundaryDrawing

open PlanarHom PlanarHom.MultiGraph Set unitInterval
open scoped Classical

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}

/-- A positive gap to the left of an exposed vertex that contains no
earlier exposed vertex. -/
theorem exists_left_gap (D : OrderedBoundaryDrawing G) (j : Fin n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j' : Fin n, j' < j →
      (D.drawing.point (.inl j')).1 ≤ (D.drawing.point (.inl j)).1 - δ := by
  let x : Fin n → ℝ := fun k => (D.drawing.point (.inl k)).1
  let gaps : Finset ℝ := insert 1 ((Finset.univ.filter (· < j)).image (fun j' => x j - x j'))
  have hne : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨gaps.min' hne, ?_, fun j' hj' => ?_⟩
  · have hg := Finset.min'_mem gaps hne
    rcases Finset.mem_insert.mp hg with h | h
    · rw [h]; exact one_pos
    · obtain ⟨k, hk, hkg⟩ := Finset.mem_image.mp h
      rw [← hkg]
      have := D.boundaryOrder (Finset.mem_filter.mp hk).2
      simp only [x]
      linarith
  · have hmem : x j - x j' ∈ gaps :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j', by simp [hj'], rfl⟩)
    have := gaps.min'_le _ hmem
    simp only [x] at this ⊢
    linarith

/-- **A loop at an exposed vertex.** -/
theorem exists_addBoundaryLoop (D : OrderedBoundaryDrawing G) (j : Fin n) :
    Nonempty (OrderedBoundaryDrawing (G.withEdge (.inl j) (.inl j))) := by
  obtain ⟨δ, hδ, gap⟩ := exists_left_gap D j
  set xj := (D.drawing.point (.inl j)).1 with hxj
  let rise : ℝ → ℝ := fun x => max (x - (xj - δ)) 0 * max (xj - x) 0
  have rise_nonneg : ∀ x, 0 ≤ rise x := fun x => mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have rise_port : ∀ k : Fin n, rise (D.drawing.point (.inl k)).1 = 0 := by
    intro k
    rcases lt_trichotomy k j with hk | rfl | hk
    · have := gap k hk
      have h0 : (D.drawing.point (.inl k)).1 - (xj - δ) ≤ 0 := by linarith
      simp only [rise, max_eq_right h0, zero_mul]
    · simp only [rise, ← hxj, sub_self, max_self, mul_zero]
    · have := D.boundaryOrder hk
      have h0 : xj - (D.drawing.point (.inl k)).1 ≤ 0 := by simp only [hxj]; linarith
      simp only [rise, max_eq_right h0, mul_zero]
  let lift : C(Plane, Plane) :=
    { toFun := fun p => (p.1, p.2 + rise p.1)
      continuous_toFun := by unfold rise; fun_prop }
  have injectiveLift : Function.Injective lift := by
    intro p q same
    have x := congrArg Prod.fst same
    have y := congrArg Prod.snd same
    change p.1 = q.1 at x
    change p.2 + rise p.1 = q.2 + rise q.1 at y
    rw [x] at y
    exact Prod.ext x (add_right_cancel y)
  let old := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D.drawing lift injectiveLift
  -- the loop
  let sθ : I → ℝ := fun t => Real.sin (Real.pi * t)
  let cθ : I → ℝ := fun t => Real.cos (Real.pi * t)
  let loopFun : I → Plane := fun t =>
    (xj - δ / 2 * sθ t, δ ^ 2 / 16 * sθ t * (2 - cθ t))
  have loopCont : Continuous loopFun := by
    simp only [loopFun, sθ, cθ]; fun_prop
  let loop : C(I, Plane) := ⟨loopFun, loopCont⟩
  have port_j : D.drawing.point (.inl j) = (xj, 0) := by
    ext
    · rfl
    · exact D.boundaryAxis j
  have hr : rise xj = 0 := rise_port j
  have loop_zero : loop 0 = old.point (.inl j) := by
    change loopFun 0 = lift (D.drawing.point (.inl j))
    rw [port_j]
    refine Prod.ext ?_ ?_
    · simp [loopFun, sθ, lift]
    · simp [loopFun, sθ, cθ, lift, hr]
  have loop_one : loop 1 = old.point (.inl j) := by
    change loopFun 1 = lift (D.drawing.point (.inl j))
    rw [port_j]
    refine Prod.ext ?_ ?_
    · simp [loopFun, sθ, lift]
    · simp [loopFun, sθ, cθ, lift, hr]
  -- facts about the loop interior
  have sin_pos : ∀ t, Inside t → 0 < sθ t := by
    intro t ht
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) ?_
    have := ht.2
    nlinarith [Real.pi_pos]
  have sin_le : ∀ t, sθ t ≤ 1 := fun t => Real.sin_le_one _
  have cos_le : ∀ t, cθ t ≤ 1 := fun t => Real.cos_le_one _
  have neg_one_le_cos : ∀ t, -1 ≤ cθ t := fun t => Real.neg_one_le_cos _
  have loop_y_pos : ∀ t, Inside t → 0 < (loop t).2 := by
    intro t ht
    change 0 < δ ^ 2 / 16 * sθ t * (2 - cθ t)
    have := sin_pos t ht; have := cos_le t
    have : 0 < δ ^ 2 / 16 := by positivity
    have h2 : 0 < 2 - cθ t := by linarith
    positivity
  have loop_below : ∀ t, Inside t → (loop t).2 < rise (loop t).1 := by
    intro t ht
    have hs := sin_pos t ht
    have hs1 := sin_le t
    have hc := neg_one_le_cos t
    change δ ^ 2 / 16 * sθ t * (2 - cθ t) < rise (xj - δ / 2 * sθ t)
    have e1 : xj - δ / 2 * sθ t - (xj - δ) = δ * (1 - sθ t / 2) := by ring
    have e2 : xj - (xj - δ / 2 * sθ t) = δ / 2 * sθ t := by ring
    have p1 : 0 ≤ δ * (1 - sθ t / 2) := mul_nonneg hδ.le (by linarith)
    have p2 : 0 ≤ δ / 2 * sθ t := by positivity
    simp only [rise, e1, e2, max_eq_left p1, max_eq_left p2]
    have hd : 0 < δ ^ 2 * sθ t := by positivity
    have h1 := mul_le_mul_of_nonneg_left (show 2 - cθ t ≤ 3 by linarith)
      (le_of_lt (show 0 < δ ^ 2 / 16 * sθ t by positivity))
    have h2 : δ * (1 - sθ t / 2) * (δ / 2 * sθ t) - 1 / 4 * (δ ^ 2 * sθ t) =
        (δ ^ 2 * sθ t) * (1 - sθ t) / 4 := by ring
    have h3 := mul_nonneg hd.le (sub_nonneg.mpr hs1)
    nlinarith
  have loop_inj : ∀ s t, Inside s → Inside t → loop s = loop t → s = t := by
    intro s t hs ht same
    have hx := congrArg Prod.fst same
    have hy := congrArg Prod.snd same
    change xj - δ / 2 * sθ s = xj - δ / 2 * sθ t at hx
    change δ ^ 2 / 16 * sθ s * (2 - cθ s) = δ ^ 2 / 16 * sθ t * (2 - cθ t) at hy
    have hsin : sθ s = sθ t := by
      have : δ / 2 ≠ 0 := by positivity
      have := mul_left_cancel₀ this (by linarith : δ / 2 * sθ s = δ / 2 * sθ t)
      exact this
    have hcos : cθ s = cθ t := by
      rw [hsin] at hy
      have hk : δ ^ 2 / 16 * sθ t ≠ 0 := by have := sin_pos t ht; positivity
      have := mul_left_cancel₀ hk hy
      linarith
    have hmem : ∀ u : I, Real.pi * (u : ℝ) ∈ Set.Icc 0 Real.pi := fun u =>
      ⟨mul_nonneg Real.pi_pos.le u.2.1, by nlinarith [u.2.2, Real.pi_pos]⟩
    have := Real.injOn_cos (hmem s) (hmem t) hcos
    exact Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' this)
  -- old lifted points lie above the rise curve
  have old_curve_above : ∀ e t, Inside t → rise (old.curve e t).1 < (old.curve e t).2 := by
    intro e t ht
    change rise (D.drawing.curve e t).1 < (D.drawing.curve e t).2 + rise (D.drawing.curve e t).1
    linarith [D.privateCurves e t ht]
  have old_point : ∀ v : Fin n ⊕ V, (old.point v).2 = 0 ∨ rise (old.point v).1 < (old.point v).2 := by
    rintro (k | v)
    · left
      change (D.drawing.point (.inl k)).2 + rise (D.drawing.point (.inl k)).1 = 0
      rw [rise_port, D.boundaryAxis, add_zero]
    · right
      change rise (D.drawing.point (.inr v)).1 < (D.drawing.point (.inr v)).2 + rise (D.drawing.point (.inr v)).1
      linarith [D.privateVertices v]
  let drawing : PlaneDrawing (G.withEdge (.inl j) (.inl j)) :=
    { point := old.point
      point_injective := old.point_injective
      curve := Sum.elim old.curve (fun _ => loop)
      curve_zero := by
        rintro (e | e)
        · exact old.curve_zero e
        · exact loop_zero
      curve_one := by
        rintro (e | e)
        · exact old.curve_one e
        · exact loop_one
      interior_injective := by
        rintro (e | e) (f | f) s t hs ht heq
        · obtain ⟨h1, h2⟩ := old.interior_injective e f s t hs ht heq
          exact ⟨congrArg Sum.inl h1, h2⟩
        · exfalso
          change old.curve e s = loop t at heq
          have a := old_curve_above e s hs
          have b := loop_below t ht
          rw [heq] at a
          linarith
        · exfalso
          change loop s = old.curve f t at heq
          have a := old_curve_above f t ht
          have b := loop_below s hs
          rw [← heq] at a
          linarith
        · exact ⟨rfl, loop_inj s t hs ht heq⟩
      interior_avoids := by
        rintro (e | e) t ht v heq
        · exact old.interior_avoids e t ht v heq
        · change loop t = old.point v at heq
          have a := loop_y_pos t ht
          have b := loop_below t ht
          rcases old_point v with h | h
          · rw [heq] at a; linarith
          · rw [heq] at b; linarith }
  refine ⟨⟨drawing, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    change (D.drawing.point (.inl k)).2 + rise (D.drawing.point (.inl k)).1 = 0
    rw [rise_port, D.boundaryAxis, add_zero]
  · intro a b hab
    change (D.drawing.point (.inl a)).1 < (D.drawing.point (.inl b)).1
    exact D.boundaryOrder hab
  · intro v
    change 0 < (D.drawing.point (.inr v)).2 + rise (D.drawing.point (.inr v)).1
    exact add_pos_of_pos_of_nonneg (D.privateVertices v) (rise_nonneg _)
  · rintro (e | e) t ht
    · change 0 < (D.drawing.curve e t).2 + rise (D.drawing.curve e t).1
      exact add_pos_of_pos_of_nonneg (D.privateCurves e t ht) (rise_nonneg _)
    · exact loop_y_pos t ht

end SymPlGH.OrderedBoundaryDrawing

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {n : ℕ} {C K : Type} [Fintype C] [Field K]

/-- Adding a loop at boundary vertex `j` multiplies the boundary graph value by the diagonal edge
    entry at the pin colour of `j`. -/
theorem boundaryGraphValue_addLoop {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (A : E → Matrix C C K) (edge : Matrix C C K)
    (j : Fin n) (w : C → K) (pins : Fin n → C) :
    boundaryGraphValue (G.withEdge (.inl j) (.inl j)) (Sum.elim A (fun _ => edge)) w pins =
      boundaryGraphValue G A w pins * edge (pins j) (pins j) := by
  simp only [boundaryGraphValue, Fintype.prod_sum_type, Fintype.prod_unique, withEdge,
    Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_mul]
  simp only [mul_assoc]

/-- **A loop at one mark**: multiplying an ordered boundary tensor by the
diagonal entry of an allowed table at one mark is an ordered boundary
tensor. -/
theorem orderedBoundaryTensor_mul_loop_actual
    (tables : Set (Matrix C C K)) (f : (Fin n → C) → K) (actual : f ∈ orderedBoundaryGraphValues tables n)
    (j : Fin n) (edge : Matrix C C K) (allowed : edge ∈ tables) :
    (fun pins => f pins * edge (pins j) (pins j)) ∈ orderedBoundaryGraphValues tables n := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, A, labels, rfl⟩ := actual
  obtain ⟨D'⟩ := OrderedBoundaryDrawing.exists_addBoundaryLoop D j
  exact ⟨V, E ⊕ Unit, inferInstance, inferInstance, G.withEdge (.inl j) (.inl j), ⟨D'⟩,
    Sum.elim A (fun _ => edge), Sum.rec labels (fun _ => allowed),
    (funext (boundaryGraphValue_addLoop G A edge j (fun _ => 1))).symm⟩

end SymPlGH
