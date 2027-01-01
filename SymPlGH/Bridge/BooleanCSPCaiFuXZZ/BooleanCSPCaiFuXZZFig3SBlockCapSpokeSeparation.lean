module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockStripFarSeparation

/-! Cap-spoke separation from the recursive XZZ main strip. -/

@[expose] public section

namespace SymPlGH.Bridge
open PlanarHom.IntegerStraightDrawing


private theorem vertical_left (a b c d : Point)
    (hx : a.1 = b.1) (hy : b.2 < a.2)
    (hc : a.1 ≤ c.1) (hd : a.1 ≤ d.1)
    (hstrict : a.1 < c.1 ∨ a.1 < d.1) :
    sameSide a b c d := by
  have hx0 : b.1 - a.1 = 0 := by omega
  have hc0 : 0 ≤ orient a b c := by
    dsimp [orient]
    rw [hx0]
    have hy0 : 0 < a.2 - b.2 := by omega
    have hcx : 0 ≤ c.1 - a.1 := by omega
    nlinarith [mul_nonneg hy0.le hcx]
  have hd0 : 0 ≤ orient a b d := by
    dsimp [orient]
    rw [hx0]
    have hy0 : 0 < a.2 - b.2 := by omega
    have hdx : 0 ≤ d.1 - a.1 := by omega
    nlinarith [mul_nonneg hy0.le hdx]
  rcases hstrict with h | h
  · have hpos : 0 < orient a b c := by
      dsimp [orient]
      rw [hx0]
      have hy0 : 0 < a.2 - b.2 := by omega
      have hcx : 0 < c.1 - a.1 := by omega
      nlinarith [mul_pos hy0 hcx]
    exact ⟨hc0, hd0, Or.inl hpos⟩
  · have hpos : 0 < orient a b d := by
      dsimp [orient]
      rw [hx0]
      have hy0 : 0 < a.2 - b.2 := by omega
      have hdx : 0 < d.1 - a.1 := by omega
      nlinarith [mul_pos hy0 hdx]
    exact ⟨hc0, hd0, Or.inr hpos⟩

/-- Segments meeting only on a vertical line in the allowed way are separated. -/
theorem separated_of_touching_x (a b c d : Point)
    (hab : a ≠ b) (hcdx : c.1 ≠ d.1)
    (h : max a.1 b.1 ≤ min c.1 d.1) :
    Separated a b c d := by
  by_cases habx : a.1 = b.1
  · have hcy : a.1 ≤ c.1 := by omega
    have hdy : a.1 ≤ d.1 := by omega
    have hstrict : a.1 < c.1 ∨ a.1 < d.1 := by omega
    have haby : a.2 ≠ b.2 := by
      intro hy
      exact hab (Prod.ext habx hy)
    rcases lt_or_gt_of_ne haby with hy | hy
    · exact Or.inr (Or.inl
        (vertical_left b a c d habx.symm hy (by omega) (by omega) (by omega)))
    · exact Or.inl (vertical_left a b c d habx hy hcy hdy hstrict)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨habx, hcdx, Or.inl h⟩))))

private theorem vertical_right (c d a b : Point)
    (hx : c.1 = d.1) (hy : c.2 < d.2)
    (ha : a.1 ≤ c.1) (hb : b.1 ≤ c.1)
    (hstrict : a.1 < c.1 ∨ b.1 < c.1) :
    sameSide c d a b := by
  have hx0 : d.1 - c.1 = 0 := by omega
  have ha0 : 0 ≤ orient c d a := by
    dsimp [orient]
    rw [hx0]
    have hy0 : 0 < d.2 - c.2 := by omega
    have hax : 0 ≤ c.1 - a.1 := by omega
    nlinarith [mul_nonneg hy0.le hax]
  have hb0 : 0 ≤ orient c d b := by
    dsimp [orient]
    rw [hx0]
    have hy0 : 0 < d.2 - c.2 := by omega
    have hbx : 0 ≤ c.1 - b.1 := by omega
    nlinarith [mul_nonneg hy0.le hbx]
  rcases hstrict with h | h
  · have hpos : 0 < orient c d a := by
      dsimp [orient]
      rw [hx0]
      have hy0 : 0 < d.2 - c.2 := by omega
      have hax : 0 < c.1 - a.1 := by omega
      nlinarith [mul_pos hy0 hax]
    exact ⟨ha0, hb0, Or.inl hpos⟩
  · have hpos : 0 < orient c d b := by
      dsimp [orient]
      rw [hx0]
      have hy0 : 0 < d.2 - c.2 := by omega
      have hbx : 0 < c.1 - b.1 := by omega
      nlinarith [mul_pos hy0 hbx]
    exact ⟨ha0, hb0, Or.inr hpos⟩

/-- Segments meeting only on a vertical line, with variable left endpoint, are separated. -/
theorem separated_of_touching_x_left_variable (a b c d : Point)
    (habx : a.1 ≠ b.1) (hcd : c ≠ d)
    (h : max a.1 b.1 ≤ min c.1 d.1) :
    Separated a b c d := by
  by_cases hcdx : c.1 = d.1
  · have hca : a.1 ≤ c.1 := by omega
    have hcb : b.1 ≤ c.1 := by omega
    have hstrict : a.1 < c.1 ∨ b.1 < c.1 := by omega
    have hcdy : c.2 ≠ d.2 := by
      intro hy
      exact hcd (Prod.ext hcdx hy)
    rcases lt_or_gt_of_ne hcdy with hy | hy
    · exact Or.inr (Or.inr (Or.inl
        (vertical_right c d a b hcdx hy hca hcb hstrict)))
    · exact Or.inr (Or.inr (Or.inr
        (Or.inl (vertical_right d c a b hcdx.symm hy (by omega) (by omega) (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨habx, hcdx, Or.inl h⟩))))

/-- Separation of two segments is symmetric. -/
theorem separated_swap (a b c d : Point)
    (h : Separated a b c d) : Separated c d a b := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases h with ⟨hab,hcd,hsep⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hcd, hab, hsep.elim Or.inr Or.inl⟩))))
  · rcases h with ⟨hab,hcd,hsep⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hcd, hab, hsep.elim Or.inr Or.inl⟩))))

/-- A cap spoke of the `S` block starts at horizontal coordinate `3` or `-3` and ends at `5` or
    `-5`, according to its port. -/
theorem xzzFig3SBlock_capSpoke_x (n : ℕ) (pair : Bool × Fin 2) :
    (xzzFig3SBlockStripPoint n
      ((xzzFig3SBlock n).src (.inr (.inl pair)))).1 =
        (if pair.2 = 0 then 3 else -3) ∧
    (xzzFig3SBlockStripPoint n
      ((xzzFig3SBlock n).dst (.inr (.inl pair)))).1 =
        (if pair.2 = 0 then 5 else -5) := by
  rcases pair with ⟨side, port⟩
  fin_cases port <;> cases side <;>
    simp [xzzFig3SBlock, xzzFourCap, xzzFig3SBlockStripPoint,
      (xzzFig3MainStripPoint_corners n 0).1,
      (xzzFig3MainStripPoint_corners n 0).2,
      (xzzFig3MainStripPoint_corners n 1).1,
      (xzzFig3MainStripPoint_corners n 1).2]

/-- Every main-chain edge has separated interior from every cap spoke,
including a vertical main edge on the boundary x=±3. -/
theorem xzzFig3SBlock_main_spoke_separated (n : ℕ)
    (main : XZZFig3MainEdges n) (pair : Bool × Fin 2) :
    Separated
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr (.inl pair))))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr (.inl pair)))) := by
  let a := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main))
  let b := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main))
  let c := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr (.inl pair)))
  let d := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr (.inl pair)))
  have hmain : a ≠ b := xzzFig3SBlockStripPoint_nondegenerate n (.inl main)
  have ha := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).src main)
  have hb := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).dst main)
  have hax : -3 ≤ a.1 ∧ a.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n
      ((xzzFig3MainPart n).src main)).1 ∧
      (xzzFig3MainStripPoint n
        ((xzzFig3MainPart n).src main)).1 ≤ 3
    exact ⟨ha.1, ha.2.1⟩
  have hbx : -3 ≤ b.1 ∧ b.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n
      ((xzzFig3MainPart n).dst main)).1 ∧
      (xzzFig3MainStripPoint n
        ((xzzFig3MainPart n).dst main)).1 ≤ 3
    exact ⟨hb.1, hb.2.1⟩
  obtain ⟨hc, hd⟩ := xzzFig3SBlock_capSpoke_x n pair
  change c.1 = (if pair.2 = 0 then 3 else -3) at hc
  change d.1 = (if pair.2 = 0 then 5 else -5) at hd
  rcases pair with ⟨side, port⟩
  fin_cases port
  · simp at hc hd
    have hcdx : c.1 ≠ d.1 := by rw [hc, hd]; decide
    have hsep : max a.1 b.1 ≤ min c.1 d.1 := by rw [hc,hd]; omega
    exact separated_of_touching_x a b c d hmain hcdx hsep
  · simp at hc hd
    have hcdx : c.1 ≠ d.1 := by rw [hc, hd]; decide
    have hsep : max c.1 d.1 ≤ min a.1 b.1 := by rw [hc,hd]; omega
    have hcd : c ≠ d := by intro h; exact hcdx (congrArg Prod.fst h)
    exact separated_swap c d a b
      (separated_of_touching_x_left_variable c d a b hcdx hmain hsep)

/-- Main-chain edges are also separated from the two terminal-to-hub cap edges. -/
theorem xzzFig3SBlock_main_terminalEdge_separated (n : ℕ)
    (main : XZZFig3MainEdges n) (side : Bool) :
    Separated
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr (.inr side))))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr (.inr side)))) := by
  let a := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main))
  let b := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main))
  let c := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr (.inr side)))
  let d := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr (.inr side)))
  have hmain : a ≠ b := xzzFig3SBlockStripPoint_nondegenerate n (.inl main)
  have ha := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).src main)
  have hb := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).dst main)
  have hax : -3 ≤ a.1 ∧ a.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n
      ((xzzFig3MainPart n).src main)).1 ∧
      (xzzFig3MainStripPoint n
        ((xzzFig3MainPart n).src main)).1 ≤ 3
    exact ⟨ha.1, ha.2.1⟩
  have hbx : -3 ≤ b.1 ∧ b.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n
      ((xzzFig3MainPart n).dst main)).1 ∧
      (xzzFig3MainStripPoint n
        ((xzzFig3MainPart n).dst main)).1 ≤ 3
    exact ⟨hb.1, hb.2.1⟩
  cases side
  · have hc : c.1 = 6 := rfl
    have hd : d.1 = 5 := rfl
    have hcdx : c.1 ≠ d.1 := by rw [hc,hd]; decide
    have hsep : max a.1 b.1 ≤ min c.1 d.1 := by rw [hc,hd]; omega
    exact separated_of_touching_x a b c d hmain hcdx hsep
  · have hc : c.1 = -6 := rfl
    have hd : d.1 = -5 := rfl
    have hcdx : c.1 ≠ d.1 := by rw [hc,hd]; decide
    have hsep : max c.1 d.1 ≤ min a.1 b.1 := by rw [hc,hd]; omega
    have hcd : c ≠ d := by intro h; exact hcdx (congrArg Prod.fst h)
    exact separated_swap c d a b
      (separated_of_touching_x_left_variable c d a b hcdx hmain hsep)

/-- The main recursive strip is separated from every edge of either cap. -/
theorem xzzFig3SBlock_main_cap_separated (n : ℕ)
    (main : XZZFig3MainEdges n) (cap : (Bool × Fin 2) ⊕ Bool) :
    Separated
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr cap)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr cap))) := by
  cases cap with
  | inl pair => exact xzzFig3SBlock_main_spoke_separated n main pair
  | inr side => exact xzzFig3SBlock_main_terminalEdge_separated n main side

end SymPlGH.Bridge
