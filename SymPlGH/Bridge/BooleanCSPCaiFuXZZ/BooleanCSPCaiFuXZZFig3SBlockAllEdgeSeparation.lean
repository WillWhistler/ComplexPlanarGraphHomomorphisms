module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockCapVertexAvoidance

/-! Uniform open-interior separation for every pair of edges in the literal
XZZ capped block. The recursive main strip meets each appended device at a
single height line; the finite cap cases are supplied by the preceding modules. -/

@[expose] public section

namespace SymPlGH.Bridge
open PlanarHom.IntegerStraightDrawing

private theorem sameSide_horizontal_below_touching
    (a b c d : Point) (hcy : a.2 = b.2) (hcx : a.1 < b.1)
    (hc : a.2 ≤ c.2) (hd : a.2 ≤ d.2)
    (hstrict : a.2 < c.2 ∨ a.2 < d.2) :
    sameSide a b c d := by
  have hy0 : b.2 - a.2 = 0 := by omega
  have hx0 : 0 < b.1 - a.1 := by omega
  have hcy0 : 0 ≤ c.2 - a.2 := by omega
  have hdy0 : 0 ≤ d.2 - a.2 := by omega
  have hc0 : 0 ≤ orient a b c := by
    dsimp [orient]
    rw [hy0]
    nlinarith [mul_nonneg hx0.le hcy0]
  have hd0 : 0 ≤ orient a b d := by
    dsimp [orient]
    rw [hy0]
    nlinarith [mul_nonneg hx0.le hdy0]
  rcases hstrict with hs | hs
  · have hcy' : 0 < c.2 - a.2 := by omega
    have hp : 0 < orient a b c := by
      dsimp [orient]
      rw [hy0]
      nlinarith [mul_pos hx0 hcy']
    exact ⟨hc0, hd0, Or.inl hp⟩
  · have hdy' : 0 < d.2 - a.2 := by omega
    have hp : 0 < orient a b d := by
      dsimp [orient]
      rw [hy0]
      nlinarith [mul_pos hx0 hdy']
    exact ⟨hc0, hd0, Or.inr hp⟩

/-- Segments meeting only on a horizontal line, with strict right inequality, are separated. -/
theorem separated_of_touching_y_rightStrict (a b c d : Point) (T : ℤ)
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a.2 ≤ T) (hb : b.2 ≤ T)
    (hc : T ≤ c.2) (hd : T ≤ d.2)
    (hstrict : T < c.2 ∨ T < d.2) : Separated a b c d := by
  by_cases holdy : a.2 = b.2
  · have holdx : a.1 ≠ b.1 := by
      intro hx
      exact hab (Prod.ext hx holdy)
    have hac : a.2 ≤ c.2 := by omega
    have had : a.2 ≤ d.2 := by omega
    have hs : a.2 < c.2 ∨ a.2 < d.2 := by omega
    rcases lt_or_gt_of_ne holdx with h | h
    · exact Or.inl (sameSide_horizontal_below_touching a b c d holdy h hac had hs)
    · exact Or.inr (Or.inl
        (sameSide_horizontal_below_touching b a c d holdy.symm h (by omega) (by omega) (by omega)))
  · by_cases hnewy : c.2 = d.2
    · have hgap : max a.2 b.2 < min c.2 d.2 := by omega
      exact separated_of_strict_y a b c d hab hcd hgap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨holdy, hnewy, Or.inl (by omega)⟩))))
/-- Shifting up preserves and reflects separation of segments. -/
theorem xzzShiftUp_separated_iff (height : ℤ) (a b c d : Point) :
    Separated (xzzFig3ShiftUp height a) (xzzFig3ShiftUp height b)
      (xzzFig3ShiftUp height c) (xzzFig3ShiftUp height d) ↔
    Separated a b c d := by
  simp [Separated, sameSide, orient, coordinateSeparate, xzzFig3ShiftUp,
    max_add_add_right, min_add_add_right]
private theorem xzzFig3SwappedDevice_bottomStrict (edge : Fin 18) :
    2 < (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src edge)).2 ∨
    2 < (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst edge)).2 := by
  fin_cases edge <;> decide +kernel

/-- Each newly appended Fig. 3 copy meets the old chain only on the
seam line. Its edges have one endpoint strictly above that line. -/
theorem xzzFig3MainPart_old_new_separated (n : ℕ)
    (old : XZZFig3MainEdges n) (new : Fin 18) :
    Separated
      (xzzFig3MainStripPoint (n + 1)
        ((xzzFig3MainPart (n + 1)).src (.inl old)))
      (xzzFig3MainStripPoint (n + 1)
        ((xzzFig3MainPart (n + 1)).dst (.inl old)))
      (xzzFig3MainStripPoint (n + 1)
        ((xzzFig3MainPart (n + 1)).src (.inr new)))
      (xzzFig3MainStripPoint (n + 1)
        ((xzzFig3MainPart (n + 1)).dst (.inr new))) := by
  have hs := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).src old)
  have hd := xzzFig3MainStripPoint_bounds n ((xzzFig3MainPart n).dst old)
  have hns := xzzFig3MainStripPoint_bounds 0
    ((xzzFourSwapDevice xzzFig3Device).src new)
  have hnd := xzzFig3MainStripPoint_bounds 0
    ((xzzFourSwapDevice xzzFig3Device).dst new)
  have hstrict := xzzFig3SwappedDevice_bottomStrict new
  have hold :
      xzzFig3MainStripPoint n ((xzzFig3MainPart n).src old) ≠
        xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst old) := by
    simpa only [xzzFig3SBlock, xzzFourCap, xzzFig3SBlockStripPoint] using
      xzzFig3SBlockStripPoint_nondegenerate n (.inl old)
  have hnew := xzzFig3SBlockStripPoint_nondegenerate (n + 1) (.inl (.inr new))
  change xzzFig3MainStripPoint (n + 1)
      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)) ≠
    xzzFig3MainStripPoint (n + 1)
      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)) at hnew
  rw [xzzFig3MainStripPoint_rightEmbed,
      xzzFig3MainStripPoint_rightEmbed] at hnew
  change -3 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).1 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).1 ≤ 3 ∧
    2 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).2 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).src new)).2 ≤ 8 at hns
  change -3 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).1 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).1 ≤ 3 ∧
    2 ≤ (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).2 ∧
    (xzzFig3SwappedStripPoint
      ((xzzFourSwapDevice xzzFig3Device).dst new)).2 ≤ 8 at hnd
  change Separated
    (xzzFig3MainStripPoint (n+1)
      (xzzFourLeftEmbed ((xzzFig3MainPart n).src old)))
    (xzzFig3MainStripPoint (n+1)
      (xzzFourLeftEmbed ((xzzFig3MainPart n).dst old)))
    (xzzFig3MainStripPoint (n+1)
      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src new)))
    (xzzFig3MainStripPoint (n+1)
      (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst new)))
  rw [xzzFig3MainStripPoint_leftEmbed,
      xzzFig3MainStripPoint_leftEmbed,
      xzzFig3MainStripPoint_rightEmbed,
      xzzFig3MainStripPoint_rightEmbed]
  apply separated_of_touching_y_rightStrict _ _ _ _ (8 + 6 * (n : ℤ))
  · exact hold
  · exact hnew
  · exact hs.2.2.2
  · exact hd.2.2.2
  · dsimp only [xzzFig3ShiftUp]
    omega
  · dsimp only [xzzFig3ShiftUp]
    omega
  · dsimp only [xzzFig3ShiftUp]
    omega

/-- All edges of the recursive main chain have pairwise separated open
interiors, including the seam between adjacent copied devices. -/
theorem xzzFig3MainPart_all_separated (n : ℕ)
    (first second : XZZFig3MainEdges n) (hne : first ≠ second) :
    Separated
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).src first))
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst first))
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).src second))
      (xzzFig3MainStripPoint n ((xzzFig3MainPart n).dst second)) := by
  induction n with
  | zero =>
      have h := xzz_fig3_s_block_zero_straight_certificate.separated
        (.inl first) (.inl second) (by simpa using hne)
      change Separated
        (xzzFig3MainStripPoint 0 ((xzzFig3MainPart 0).src first))
        (xzzFig3MainStripPoint 0 ((xzzFig3MainPart 0).dst first))
        (xzzFig3MainStripPoint 0 ((xzzFig3MainPart 0).src second))
        (xzzFig3MainStripPoint 0 ((xzzFig3MainPart 0).dst second)) at h
      exact h
  | succ n ih =>
      cases first with
      | inl oldFirst =>
          cases second with
          | inl oldSecond =>
              have hne' : oldFirst ≠ oldSecond := by
                intro h
                exact hne (congrArg Sum.inl h)
              have h := ih oldFirst oldSecond hne'
              change Separated
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourLeftEmbed ((xzzFig3MainPart n).src oldFirst)))
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourLeftEmbed ((xzzFig3MainPart n).dst oldFirst)))
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourLeftEmbed ((xzzFig3MainPart n).src oldSecond)))
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourLeftEmbed ((xzzFig3MainPart n).dst oldSecond)))
              simpa only [xzzFig3MainStripPoint_leftEmbed] using h
          | inr newSecond =>
              exact xzzFig3MainPart_old_new_separated n oldFirst newSecond
      | inr newFirst =>
          cases second with
          | inl oldSecond =>
              exact separated_swap _ _ _ _
                (xzzFig3MainPart_old_new_separated n oldSecond newFirst)
          | inr newSecond =>
              have hne' : newFirst ≠ newSecond := by
                intro h
                exact hne (congrArg Sum.inr h)
              have h := xzz_fig3_s_block_zero_straight_certificate.separated
                (.inl (.inr newFirst)) (.inl (.inr newSecond))
                (by intro he; exact hne' (Sum.inr.inj (Sum.inl.inj he)))
              change Separated
                (xzzFig3SwappedStripPoint
                  ((xzzFourSwapDevice xzzFig3Device).src newFirst))
                (xzzFig3SwappedStripPoint
                  ((xzzFourSwapDevice xzzFig3Device).dst newFirst))
                (xzzFig3SwappedStripPoint
                  ((xzzFourSwapDevice xzzFig3Device).src newSecond))
                (xzzFig3SwappedStripPoint
                  ((xzzFourSwapDevice xzzFig3Device).dst newSecond)) at h
              change Separated
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src newFirst)))
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst newFirst)))
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).src newSecond)))
                (xzzFig3MainStripPoint (n+1)
                  (xzzFourRightEmbed ((xzzFourSwapDevice xzzFig3Device).dst newSecond)))
              rw [xzzFig3MainStripPoint_rightEmbed,
                xzzFig3MainStripPoint_rightEmbed,
                xzzFig3MainStripPoint_rightEmbed,
                xzzFig3MainStripPoint_rightEmbed]
              exact (xzzShiftUp_separated_iff (6 * (n + 1)) _ _ _ _).mpr h

/-- Every distinct pair of edges of the capped block has separated
open interiors for an arbitrary number of Fig. 3 devices. -/
theorem xzzFig3SBlock_all_separated (n : ℕ)
    (first second : XZZCapEdges (XZZFig3MainEdges n))
    (hne : first ≠ second) :
    Separated
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src first))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst first))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).src second))
      (xzzFig3SBlockStripPoint n ((xzzFig3SBlock n).dst second)) := by
  cases first with
  | inl mainFirst =>
      cases second with
      | inl mainSecond =>
          have hne' : mainFirst ≠ mainSecond := by
            intro h
            exact hne (congrArg Sum.inl h)
          exact xzzFig3MainPart_all_separated n mainFirst mainSecond hne'
      | inr capSecond =>
          exact xzzFig3SBlock_main_cap_separated n mainFirst capSecond
  | inr capFirst =>
      cases second with
      | inl mainSecond =>
          exact separated_swap _ _ _ _
            (xzzFig3SBlock_main_cap_separated n mainSecond capFirst)
      | inr capSecond =>
          have hne' : capFirst ≠ capSecond := by
            intro h
            exact hne (congrArg Sum.inr h)
          exact xzzFig3SBlock_cap_cap_separated n capFirst capSecond hne'

end SymPlGH.Bridge
