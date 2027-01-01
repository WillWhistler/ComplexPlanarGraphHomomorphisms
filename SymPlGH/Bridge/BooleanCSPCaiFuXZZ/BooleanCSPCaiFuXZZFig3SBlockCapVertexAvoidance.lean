module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockCapPairSeparation

/-! Every cap-related edge and vertex avoids unintended open-segment incidence
in the all-length XZZ capped block. -/

@[expose] public section

namespace SymPlGH.Bridge
open PlanarHom.IntegerStraightDrawing

/-- A segment avoids a point whose first coordinate lies outside its range. -/
theorem xzz_avoids_of_x_outside (a b p : Point)
    (hab : a ≠ b) (houtside : p.1 ≤ min a.1 b.1 ∨ max a.1 b.1 ≤ p.1)
    (hstrict : p.1 ≠ a.1) : Avoids a b p := by
  by_cases hx : a.1 = b.1
  · left
    have hy : b.2 - a.2 ≠ 0 := by
      intro hy0
      have heq : a.2 = b.2 := by omega
      exact hab (Prod.ext hx heq)
    have hpx : p.1 - a.1 ≠ 0 := sub_ne_zero.mpr hstrict
    dsimp [orient]
    rw [show b.1 - a.1 = 0 by omega, zero_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hy hpx)
  · exact Or.inr (Or.inl ⟨hx, houtside⟩)

/-- Main edges of the `S` block avoid the cap vertices. -/
theorem xzzFig3SBlock_main_avoids_capVertex (n : ℕ)
    (main : XZZFig3MainEdges n) (cap : Bool ⊕ Bool) :
    Avoids
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main)))
      (xzzFig3SBlockStripPoint n (cap.elim Sum.inl (fun side => .inr (.inr side)))) := by
  let a := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inl main))
  let b := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inl main))
  let p := xzzFig3SBlockStripPoint n (cap.elim Sum.inl (fun side => .inr (.inr side)))
  have hmain : a ≠ b := xzzFig3SBlockStripPoint_nondegenerate n (.inl main)
  have ha := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).src main)
  have hb := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).dst main)
  have hax : -3 ≤ a.1 ∧ a.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n ((xzzFig3MainPart n).src main)).1 ∧
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).src main)).1 ≤ 3
    exact ⟨ha.1, ha.2.1⟩
  have hbx : -3 ≤ b.1 ∧ b.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst main)).1 ∧
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst main)).1 ≤ 3
    exact ⟨hb.1, hb.2.1⟩
  cases cap with
  | inl side =>
      cases side
      · have hp : p.1 = 6 := rfl
        apply xzz_avoids_of_x_outside a b p hmain
        · right; rw [hp]; omega
        · rw [hp]; omega
      · have hp : p.1 = -6 := rfl
        apply xzz_avoids_of_x_outside a b p hmain
        · left; rw [hp]; omega
        · rw [hp]; omega
  | inr side =>
      cases side
      · have hp : p.1 = 5 := rfl
        apply xzz_avoids_of_x_outside a b p hmain
        · right; rw [hp]; omega
        · rw [hp]; omega
      · have hp : p.1 = -5 := rfl
        apply xzz_avoids_of_x_outside a b p hmain
        · left; rw [hp]; omega
        · rw [hp]; omega
/-- Cap edges of the `S` block avoid the main vertices they do not end at. -/
theorem xzzFig3SBlock_cap_avoids_mainVertex (n : ℕ)
    (cap : (Bool × Fin 2) ⊕ Bool)
    (main : (Bool × Fin 2) ⊕ XZZFig3MainInternal n) :
    Avoids
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr cap)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr cap)))
      (xzzFig3SBlockStripPoint n (.inr (.inl main))) := by
  let a := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr cap))
  let b := xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr cap))
  let p := xzzFig3SBlockStripPoint n (.inr (.inl main))
  change Avoids a b p
  have hp := xzzFig3MainStripPoint_bounds n main
  have hpx : -3 ≤ p.1 ∧ p.1 ≤ 3 := by
    change -3 ≤ (xzzFig3MainStripPoint n main).1 ∧
      (xzzFig3MainStripPoint n main).1 ≤ 3
    exact ⟨hp.1, hp.2.1⟩
  change -3 ≤ p.1 ∧ p.1 ≤ 3 at hpx
  cases cap with
  | inl pair =>
      obtain ⟨ha, hb⟩ := xzzFig3SBlock_capSpoke_x n pair
      change a.1 = (if pair.2 = 0 then 3 else -3) at ha
      change b.1 = (if pair.2 = 0 then 5 else -5) at hb
      rcases pair with ⟨side, port⟩
      fin_cases port
      · simp at ha hb
        exact Or.inr (Or.inl ⟨by rw [ha,hb]; decide,
          Or.inl (by rw [ha,hb]; omega)⟩)
      · simp at ha hb
        exact Or.inr (Or.inl ⟨by rw [ha,hb]; decide,
          Or.inr (by rw [ha,hb]; omega)⟩)
  | inr side =>
      cases side
      · have ha : a.1 = 6 := rfl
        have hb : b.1 = 5 := rfl
        exact Or.inr (Or.inl ⟨by rw [ha,hb]; decide,
          Or.inl (by rw [ha,hb]; omega)⟩)
      · have ha : a.1 = -6 := rfl
        have hb : b.1 = -5 := rfl
        exact Or.inr (Or.inl ⟨by rw [ha,hb]; decide,
          Or.inr (by rw [ha,hb]; omega)⟩)

/-- Cap edges of the `S` block avoid the cap vertices they do not end at. -/
theorem xzzFig3SBlock_cap_avoids_capVertex (n : ℕ)
    (cap : (Bool × Fin 2) ⊕ Bool) (vertex : Bool ⊕ Bool) :
    Avoids
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src (.inr cap)))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst (.inr cap)))
      (xzzFig3SBlockStripPoint n
        (vertex.elim Sum.inl (fun side => .inr (.inr side)))) := by
  fin_cases cap <;> fin_cases vertex <;>
    simp [xzzFig3SBlock, xzzFourCap, xzzFig3SBlockStripPoint,
      (xzzFig3MainStripPoint_corners n 0).1,
      (xzzFig3MainStripPoint_corners n 0).2,
      (xzzFig3MainStripPoint_corners n 1).1,
      (xzzFig3MainStripPoint_corners n 1).2,
      Avoids, coordinateAvoid, orient]

end SymPlGH.Bridge
