module

public import SymPlGH.Problem.TrianglePrismDrawing
public import PlanarHom.PlaneDrawingSelectiveReverse
public import PlanarHom.PlanarTransport

/-!
# The sorted triangle-zigzag frame

Even and odd sites exchange the upper and lower rails. In these
coordinates the ordinary prism gives the three arms incident to each
column, and its added diagonal joins the exposed rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open PlanarHom PlanarHom.MultiGraph

/-- A positive multiple of six, with `j + 1` repetitions. -/
abbrev Site (j : ℕ) := Fin (6 * j + 6)

/-- Number the neighbour at each predecessor, current, or successor arm. -/
def armRow {j : ℕ} (i : Site j) (arm : Fin 3) : Site j := ![i - 1, i, i + 1] arm

/-- Arm 0 at site `i` is in row `i - 1`. -/
theorem armRow_zero {j : ℕ} (i : Site j) : armRow i 0 = i - 1 := rfl
/-- Arm 1 at site `i` is in row `i`. -/
theorem armRow_one {j : ℕ} (i : Site j) : armRow i 1 = i := rfl
/-- Arm 2 at site `i` is in row `i + 1`. -/
theorem armRow_two {j : ℕ} (i : Site j) : armRow i 2 = i + 1 := rfl

/-- Each column has one occurrence on each of its three arms. -/
def frame (j : ℕ) : MultiGraph (Site j ⊕ Site j) (Site j × Fin 3) where
  src e := Sum.inl (armRow e.1 e.2)
  dst e := Sum.inr e.1

private def rowRail {j : ℕ} (i : Site j) : Bool := decide (i.val % 2 = 0)

private theorem rowRail_succ {j : ℕ} (i : Site j) : rowRail (i + 1) = !rowRail i := by
  have next := trianglePrism_next_val (m := 6 * j + 4) i
  unfold rowRail
  split at next
  · rw [next]
    have odd : i.val % 2 ≠ 0 := by omega
    simp [odd]
  · rw [next]
    by_cases even : i.val % 2 = 0
    · have odd : (i.val + 1) % 2 ≠ 0 := by omega
      simp [even, odd]
    · have odd : (i.val + 1) % 2 = 0 := by omega
      simp [even, odd]

private theorem rowRail_pred {j : ℕ} (i : Site j) : rowRail (i - 1) = !rowRail i := by
  have h := rowRail_succ (i - 1)
  rw [sub_add_cancel] at h
  rw [h, Bool.not_not]

private def prismVertex (j : ℕ) : Site j ⊕ Site j ≃ Bool × Site j where
  toFun := Sum.elim (fun i => (rowRail i, i)) (fun i => (!rowRail i, i))
  invFun := fun p => if p.1 = rowRail p.2 then .inl p.2 else .inr p.2
  left_inv := by
    rintro (i | i)
    · simp
    · have different : (!rowRail i) ≠ rowRail i := by cases rowRail i <;> decide
      simp [different]
  right_inv := by
    rintro ⟨b, i⟩
    cases b <;> cases h : rowRail i <;> simp [h]

private def prismEdge (j : ℕ) : Site j × Fin 3 ≃ PrismEdge (6 * j + 4) where
  toFun := fun p => ![Sum.inl (!rowRail p.1, p.1 - 1), Sum.inr p.1, Sum.inl (!rowRail p.1, p.1)] p.2
  invFun
    | .inr i => (i, 1)
    | .inl (b, i) => if b = rowRail i then (i + 1, 0) else (i, 2)
  left_inv := by
    rintro ⟨i, a⟩
    have different : (!rowRail i) ≠ rowRail i := by cases rowRail i <;> decide
    fin_cases a <;> simp [rowRail_pred, different]
  right_inv := by
    rintro (⟨b, i⟩ | i)
    · cases b <;> cases h : rowRail i <;> simp [h, rowRail_succ]
    · rfl

private def prismFlip {j : ℕ} : PrismEdge (6 * j + 4) → Bool
  | .inl (b, i) => decide (b ≠ rowRail i)
  | .inr i => rowRail i

private def prismRelabel (j : ℕ) : IncidenceEquiv ((frame j).withEdge (.inl 0) (.inl 1))
    (((trianglePrism (6 * j + 4)).withEdge (true, 0) (false, 1)).reverseWhere
      (Sum.elim prismFlip (fun _ => false))) where
  vertex := prismVertex j
  edge := Equiv.sumCongr (prismEdge j) (Equiv.refl Unit)
  src_eq := by
    rintro (⟨i, a⟩ | ⟨⟩)
    · fin_cases a <;> cases h : rowRail i <;>
        simp [MultiGraph.withEdge, MultiGraph.reverseWhere, frame, armRow, prismVertex, prismEdge,
          trianglePrism, prismFlip, h, rowRail_succ, rowRail_pred]
    · rfl
  dst_eq := by
    rintro (⟨i, a⟩ | ⟨⟩)
    · fin_cases a <;> cases h : rowRail i <;>
        simp [MultiGraph.withEdge, MultiGraph.reverseWhere, frame, armRow, prismVertex, prismEdge,
          trianglePrism, prismFlip, h, rowRail_pred]
    · rfl

/-- The frame with the auxiliary edge between its two exposed rows
has an actual plane drawing. -/
theorem frame_augmented_planar (j : ℕ) : ((frame j).withEdge (.inl 0) (.inl 1)).Planar :=
  ⟨((trianglePrismAugmentedDrawing (6 * j + 4)).reverseWhere
    (Sum.elim prismFlip (fun _ => false))).transport (prismRelabel j).symm⟩

end SymPlGH.TwoSorted.TriangleZigzag
