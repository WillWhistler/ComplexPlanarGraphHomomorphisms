module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockAllEdgeSeparation

/-! All-length avoidance and the unconditional straight-line plane
certificate for the literal capped XZZ Fig. 3 block. -/

@[expose] public section

namespace SymPlGH.Bridge
open PlanarHom.IntegerStraightDrawing

private theorem avoids_of_y_below (a b p : Point) (hab : a ≠ b)
    (hp : p.2 < min a.2 b.2) : Avoids a b p := by
  by_cases hy : a.2 = b.2
  · left
    have hx : b.1 - a.1 ≠ 0 := by
      intro hx0
      have heq : a.1 = b.1 := by omega
      exact hab (Prod.ext heq hy)
    have hpy : p.2 - a.2 ≠ 0 := by omega
    dsimp [orient]
    rw [show b.2 - a.2 = 0 by omega, zero_mul, sub_zero]
    exact mul_ne_zero hx hpy
  · exact Or.inr (Or.inr ⟨hy, Or.inl (by omega)⟩)

private theorem avoids_of_y_above (a b p : Point) (hab : a ≠ b)
    (hp : max a.2 b.2 < p.2) : Avoids a b p := by
  by_cases hy : a.2 = b.2
  · left
    have hx : b.1 - a.1 ≠ 0 := by
      intro hx0
      have heq : a.1 = b.1 := by omega
      exact hab (Prod.ext heq hy)
    have hpy : p.2 - a.2 ≠ 0 := by omega
    dsimp [orient]
    rw [show b.2 - a.2 = 0 by omega, zero_mul, sub_zero]
    exact mul_ne_zero hx hpy
  · exact Or.inr (Or.inr ⟨hy, Or.inr (by omega)⟩)

/-- Shifting up preserves and reflects that a segment avoids a point. -/
theorem xzzShiftUp_avoids_iff (height : ℤ) (a b p : Point) :
    Avoids (xzzFig3ShiftUp height a) (xzzFig3ShiftUp height b)
      (xzzFig3ShiftUp height p) ↔ Avoids a b p := by
  simp [Avoids, coordinateAvoid, orient, xzzFig3ShiftUp,
    max_add_add_right, min_add_add_right]

/-- The old edges of the main part avoid the new high vertices. -/
theorem xzzFig3MainPart_oldEdge_avoids_newHigh (n : ℕ)
    (old : XZZFig3MainEdges n)
    (newVertex : (Bool × Fin 2) ⊕ Fin 10)
    (hhigh : 2 < (xzzFig3SwappedStripPoint newVertex).2) :
    Avoids
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourRightEmbed newVertex)) := by
  rw [xzzFig3MainStripPoint_leftEmbed,
    xzzFig3MainStripPoint_leftEmbed,
    xzzFig3MainStripPoint_rightEmbed]
  have ha := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).src old)
  have hb := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).dst old)
  have hn := xzzFig3SBlockStripPoint_nondegenerate n (.inl old)
  change xzzFig3MainStripPoint n ((xzzFig3MainPart n).src old) ≠
    xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst old) at hn
  apply avoids_of_y_above _ _ _ hn
  dsimp only [xzzFig3ShiftUp]
  omega

/-- The new edges of the main part avoid the old low vertices. -/
theorem xzzFig3MainPart_newEdge_avoids_oldLow (n : ℕ)
    (new : Fin 18)
    (oldVertex : (Bool × Fin 2) ⊕ XZZFig3MainInternal n)
    (hlow : (xzzFig3MainStripPoint n oldVertex).2 < 8 + 6 * (n : ℤ)) :
    Avoids
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourLeftEmbed oldVertex)) := by
  rw [xzzFig3MainStripPoint_rightEmbed,
    xzzFig3MainStripPoint_rightEmbed,
    xzzFig3MainStripPoint_leftEmbed]
  have ha := xzzFig3MainStripPoint_bounds 0
    ((xzzFourSwapDevice xzzFig3Device).src new)
  have hb := xzzFig3MainStripPoint_bounds 0
    ((xzzFourSwapDevice xzzFig3Device).dst new)
  change -3 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).1 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).1 ≤ 3 ∧
    2 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).2 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).2 ≤ 8 at ha
  change -3 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).1 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).1 ≤ 3 ∧
    2 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).2 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).2 ≤ 8 at hb
  have hn := xzzFig3SBlockStripPoint_nondegenerate (n + 1) (.inl (.inr new))
  change xzzFig3MainStripPoint (n + 1)
      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)) ≠
    xzzFig3MainStripPoint (n + 1)
      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)) at hn
  rw [xzzFig3MainStripPoint_rightEmbed,
    xzzFig3MainStripPoint_rightEmbed] at hn
  apply avoids_of_y_below _ _ _ hn
  dsimp only [xzzFig3ShiftUp]
  omega

private theorem xzzFig3MainPart_newEdge_avoids_newVertex (n : ℕ)
    (new : Fin 18) (vertex : (Bool × Fin 2) ⊕ Fin 10) :
    Avoids
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
      (xzzFig3MainStripPoint (n + 1) (xzzFourRightEmbed vertex)) := by
  have h := xzz_fig3_s_block_zero_straight_certificate.avoids
    (.inl (.inr new)) (.inr (.inl vertex))
  change Avoids
    (xzzFig3SwappedStripPoint ((xzzFourSwapDevice xzzFig3Device).src new))
    (xzzFig3SwappedStripPoint ((xzzFourSwapDevice xzzFig3Device).dst new))
    (xzzFig3SwappedStripPoint vertex) at h
  rw [xzzFig3MainStripPoint_rightEmbed,
    xzzFig3MainStripPoint_rightEmbed,
    xzzFig3MainStripPoint_rightEmbed]
  exact (xzzShiftUp_avoids_iff (6 * (n + 1)) _ _ _).mpr h

private theorem xzzFig3MainPart_oldEdge_avoids_oldVertex (n : ℕ)
    (old : XZZFig3MainEdges n)
    (vertex : (Bool × Fin 2) ⊕ XZZFig3MainInternal n)
    (h : Avoids
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).src old))
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst old))
      (xzzFig3MainStripPoint n vertex)) :
    Avoids
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
      (xzzFig3MainStripPoint (n + 1)
        (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
      (xzzFig3MainStripPoint (n + 1) (xzzFourLeftEmbed vertex)) := by
  simpa only [xzzFig3MainStripPoint_leftEmbed] using h

/-- Every main-chain edge avoids every main-chain vertex in its open
interior, including vertices on the recursive seam. -/
theorem xzzFig3MainPart_all_avoids (n : ℕ)
    (edge : XZZFig3MainEdges n)
    (vertex : (Bool × Fin 2) ⊕ XZZFig3MainInternal n) :
    Avoids
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).src edge))
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst edge))
      (xzzFig3MainStripPoint n vertex) := by
  induction n with
  | zero =>
      have h := xzz_fig3_s_block_zero_straight_certificate.avoids
        (.inl edge) (.inr (.inl vertex))
      change Avoids
        (xzzFig3MainStripPoint 0 ((xzzFig3MainPart 0).src edge))
        (xzzFig3MainStripPoint 0 ((xzzFig3MainPart 0).dst edge))
        (xzzFig3MainStripPoint 0 vertex) at h
      exact h
  | succ n ih =>
      cases edge with
      | inl old =>
          cases vertex with
          | inl pair =>
              rcases pair with ⟨side, port⟩
              cases side with
              | false =>
                  change Avoids
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed (.inl (false, port))))
                  exact xzzFig3MainPart_oldEdge_avoids_oldVertex n old _
                    (ih old (.inl (false, port)))
              | true =>
                  change Avoids
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed (.inl (true, port))))
                  apply xzzFig3MainPart_oldEdge_avoids_newHigh
                  change 2 < (xzzFig3MainStripPoint 0 (.inl (true, port))).2
                  rw [(xzzFig3MainStripPoint_corners 0 port).2]
                  omega
          | inr inner =>
              cases inner with
              | inl port =>
                  change Avoids
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed (.inl (true, port))))
                  exact xzzFig3MainPart_oldEdge_avoids_oldVertex n old _
                    (ih old (.inl (true, port)))
              | inr part =>
                  cases part with
                  | inl oldInternal =>
                      change Avoids
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourLeftEmbed (.inr oldInternal)))
                      exact xzzFig3MainPart_oldEdge_avoids_oldVertex n old _
                        (ih old (.inr oldInternal))
                  | inr newInternal =>
                      change Avoids
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourRightEmbed (.inr newInternal)))
                      apply xzzFig3MainPart_oldEdge_avoids_newHigh
                      have h := (xzzFig3MainStripPoint_internal_height 0 newInternal).1
                      exact h
      | inr new =>
          cases vertex with
          | inl pair =>
              rcases pair with ⟨side, port⟩
              cases side with
              | false =>
                  change Avoids
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourLeftEmbed (.inl (false, port))))
                  apply xzzFig3MainPart_newEdge_avoids_oldLow
                  rw [(xzzFig3MainStripPoint_corners n port).1]
                  omega
              | true =>
                  change Avoids
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed (.inl (true, port))))
                  exact xzzFig3MainPart_newEdge_avoids_newVertex n new _
          | inr inner =>
              cases inner with
              | inl port =>
                  change Avoids
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
                    (xzzFig3MainStripPoint (n+1)
                      (xzzFourRightEmbed (.inl (false, port))))
                  exact xzzFig3MainPart_newEdge_avoids_newVertex n new _
              | inr part =>
                  cases part with
                  | inl oldInternal =>
                      change Avoids
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourLeftEmbed (.inr oldInternal)))
                      apply xzzFig3MainPart_newEdge_avoids_oldLow
                      exact (xzzFig3MainStripPoint_internal_height n oldInternal).2
                  | inr newInternal =>
                      change Avoids
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
                        (xzzFig3MainStripPoint (n+1)
                          (xzzFourRightEmbed (.inr newInternal)))
                      exact xzzFig3MainPart_newEdge_avoids_newVertex n new _

/-- Full all-length open-segment vertex avoidance for the capped block. -/
theorem xzzFig3SBlock_all_avoids (n : ℕ)
    (edge : XZZCapEdges (XZZFig3MainEdges n))
    (vertex : Bool ⊕ XZZCapInternal (XZZFig3MainInternal n)) :
    Avoids
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src edge))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst edge))
      (xzzFig3SBlockStripPoint n vertex) := by
  cases edge with
  | inl mainEdge =>
      cases vertex with
      | inl side =>
          exact xzzFig3SBlock_main_avoids_capVertex n mainEdge (.inl side)
      | inr inner =>
          cases inner with
          | inl mainVertex =>
              exact xzzFig3MainPart_all_avoids n mainEdge mainVertex
          | inr side =>
              exact xzzFig3SBlock_main_avoids_capVertex n mainEdge (.inr side)
  | inr capEdge =>
      cases vertex with
      | inl side =>
          exact xzzFig3SBlock_cap_avoids_capVertex n capEdge (.inl side)
      | inr inner =>
          cases inner with
          | inl mainVertex =>
              exact xzzFig3SBlock_cap_avoids_mainVertex n capEdge mainVertex
          | inr side =>
              exact xzzFig3SBlock_cap_avoids_capVertex n capEdge (.inr side)

/-- The literal drawing has a certificate at every block length. -/
theorem xzz_fig3_s_block_strip_certificate (n : ℕ) :
    Certificate (xzzFig3SBlock n) (xzzFig3SBlockStripPoint n) where
  injective := xzzFig3SBlockStripPoint_injective n
  nondegenerate := xzzFig3SBlockStripPoint_nondegenerate n
  separated := xzzFig3SBlock_all_separated n
  avoids := xzzFig3SBlock_all_avoids n

/-- The `S` block is a planar edge gadget. -/
theorem xzzFig3SBlock_planarEdgeGadget (n : ℕ) :
    PlanarHom.TwoTerminal.PlanarEdgeGadget (xzzFig3SBlock n) :=
  xzzFig3SBlock_planarEdgeGadget_of_straightCertificate n
    (xzz_fig3_s_block_strip_certificate n)

end SymPlGH.Bridge
