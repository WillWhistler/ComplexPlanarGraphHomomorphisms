module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockStripEdgeBands

/-!
Far separation in the strip of the XZZ figure-3 gadget of Cai and Fu: segments with strictly
separated `y`-ranges are disjoint, so main-chain edges in bands at least one complete copy apart
are separated.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.IntegerStraightDrawing

private theorem horiz_below (a b c d : Point)
    (hy : a.2 = b.2) (hx : a.1 < b.1)
    (hc : a.2 < c.2) (hd : a.2 < d.2) :
    sameSide a b c d := by
  have hy0 : b.2 - a.2 = 0 := by omega
  have hc0 : 0 < orient a b c := by
    dsimp [orient]
    rw [hy0]
    have hx0 : 0 < b.1 - a.1 := by omega
    have hcy : 0 < c.2 - a.2 := by omega
    nlinarith [mul_pos hx0 hcy]
  have hd0 : 0 < orient a b d := by
    dsimp [orient]
    rw [hy0]
    have hx0 : 0 < b.1 - a.1 := by omega
    have hdy : 0 < d.2 - a.2 := by omega
    nlinarith [mul_pos hx0 hdy]
  exact ⟨hc0.le, hd0.le, Or.inl hc0⟩

private theorem horiz_above (a b c d : Point)
    (hy : a.2 = b.2) (hx : b.1 < a.1)
    (hc : c.2 < a.2) (hd : d.2 < a.2) :
    sameSide a b c d := by
  have hy0 : b.2 - a.2 = 0 := by omega
  have hc0 : 0 < orient a b c := by
    dsimp [orient]
    rw [hy0]
    have hx0 : b.1 - a.1 < 0 := by omega
    have hcy : c.2 - a.2 < 0 := by omega
    nlinarith [mul_pos (neg_pos.mpr hx0) (neg_pos.mpr hcy)]
  have hd0 : 0 < orient a b d := by
    dsimp [orient]
    rw [hy0]
    have hx0 : b.1 - a.1 < 0 := by omega
    have hdy : d.2 - a.2 < 0 := by omega
    nlinarith [mul_pos (neg_pos.mpr hx0) (neg_pos.mpr hdy)]
  exact ⟨hc0.le, hd0.le, Or.inl hc0⟩

/-- Two segments with a vertical gap between them are separated. -/
theorem separated_of_strict_y (a b c d : Point)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hgap : max a.2 b.2 < min c.2 d.2) :
    Separated a b c d := by
  by_cases haby : a.2 = b.2
  · have hcx : a.1 ≠ b.1 := by
      intro h
      exact hab (Prod.ext h haby)
    have hac : a.2 < c.2 := by omega
    have had : a.2 < d.2 := by omega
    rcases lt_or_gt_of_ne hcx with h | h
    · exact Or.inl (horiz_below a b c d haby h hac had)
    · exact Or.inr (Or.inl (horiz_below b a c d haby.symm h (by omega) (by omega)))
  · by_cases hcdy : c.2 = d.2
    · have hcx : c.1 ≠ d.1 := by
        intro h
        exact hcd (Prod.ext h hcdy)
      have hca : a.2 < c.2 := by omega
      have hcb : b.2 < c.2 := by omega
      rcases lt_or_gt_of_ne hcx with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl (horiz_above d c a b hcdy.symm h (by omega) (by omega)))))
      · exact Or.inr (Or.inr (Or.inl (horiz_above c d a b hcdy h hca hcb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨haby, hcdy, Or.inl (le_of_lt hgap)⟩))))

end SymPlGH.Bridge
