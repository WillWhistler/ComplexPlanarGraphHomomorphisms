module

public import SymPlGH.Problem.Planar.PlanarThreeColouringHuntMarkedCellColour
public import SymPlGH.Problem.Planar.PlanarThreeColouringHuntWeakCrossoverPhysicalFibre
public import Mathlib.Tactic

/-!
# The marked cell has the same fixed-boundary multiplicity

The added edge is uniquely determined by the unmarked crossover's
west and north colours. This file transfers fixed-boundary counts to
the unmarked box, subject exactly to the source-edge inequality.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- The colouring of the marking edge determined by a crossover colouring. -/
def huntMarkedEdgeExtend (colour : Fin 64 → Fin 3) :
    Fin 2 → Fin 3 := ![colour 0, colour 10]

open scoped Classical

set_option maxRecDepth 8192

/-- The four listed darts are on the certified exterior face of the
marked planar cell, in west, north, east, south cyclic order. -/
def HuntMarkedPhysicalBoundaryFibre (x y xp yp : Fin 3) :=
  {colour : Fin 66 → Fin 3 //
    ProperThreeColouring huntMarkedCellCode colour ∧
      colour 64 = x ∧ colour 10 = y ∧
      colour 18 = xp ∧ colour 22 = yp}

noncomputable instance (x y xp yp : Fin 3) :
    Fintype (HuntMarkedPhysicalBoundaryFibre x y xp yp) := by
  classical exact Subtype.fintype _

theorem huntMarked_split_west (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).2 0 = colour 64 := by rfl

theorem huntMarked_split_north (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).1 10 = colour 10 := by rfl

theorem huntMarked_split_east (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).1 18 = colour 18 := by rfl

theorem huntMarked_split_south (colour : Fin 66 → Fin 3) :
    (huntMarkedCellSplitColour colour).1 22 = colour 22 := by rfl

def huntMarkedEdgeColour (x y : Fin 3) : Fin 2 → Fin 3 := ![x,y]

/-- For distinct input colours, restriction to the old 64 darts is a
bijection of fixed-boundary proper colourings. -/
def huntMarkedPhysicalBoundaryFibreEquiv (x y xp yp : Fin 3)
    (hxy : x ≠ y) :
    HuntMarkedPhysicalBoundaryFibre x y xp yp ≃
      HuntWeakPhysicalBoundaryFibre x y xp yp where
  toFun c := by
    obtain ⟨colour, hproper, hx, hy, hxp, hyp⟩ := c
    let pair := huntMarkedCellSplitColour colour
    have h := (huntMarkedCell_colour_iff colour).mp hproper
    have hfirst : pair.1 0 = x := by
      calc
        pair.1 0 = pair.2 0 := h.2.2.1.symm
        _ = colour 64 := huntMarked_split_west colour
        _ = x := hx
    exact ⟨pair.1, h.1, hfirst,
      (huntMarked_split_north colour).trans hy,
      (huntMarked_split_east colour).trans hxp,
      (huntMarked_split_south colour).trans hyp⟩
  invFun c := by
    obtain ⟨old, hproper, hx, hy, hxp, hyp⟩ := c
    let colour := (disjointSumColourEquiv huntWeakCrossoverCode
      huntMarkedEdgeCode (Fin 3)).symm
        (old, huntMarkedEdgeColour x y)
    have hsplit : huntMarkedCellSplitColour colour =
        (old, huntMarkedEdgeColour x y) := by
      exact (disjointSumColourEquiv huntWeakCrossoverCode
        huntMarkedEdgeCode (Fin 3)).apply_symm_apply _
    have hmarked : ProperThreeColouring huntMarkedCellCode colour := by
      apply (huntMarkedCell_colour_iff colour).mpr
      change ProperThreeColouring huntWeakCrossoverCode
          (huntMarkedCellSplitColour colour).1 ∧
        (huntMarkedCellSplitColour colour).1 0 ≠
          (huntMarkedCellSplitColour colour).1 10 ∧
        (huntMarkedCellSplitColour colour).2 0 =
          (huntMarkedCellSplitColour colour).1 0 ∧
        (huntMarkedCellSplitColour colour).2 1 =
          (huntMarkedCellSplitColour colour).1 10
      rw [hsplit]
      exact ⟨hproper, by simpa [hx, hy] using hxy,
        hx.symm, hy.symm⟩
    refine ⟨colour, hmarked, ?_, ?_, ?_, ?_⟩
    · have he : (huntMarkedCellSplitColour colour).2 0 = x := by
        rw [hsplit]
        rfl
      exact (huntMarked_split_west colour).symm.trans he
    · simpa only [← huntMarked_split_north colour, hsplit] using hy
    · simpa only [← huntMarked_split_east colour, hsplit] using hxp
    · simpa only [← huntMarked_split_south colour, hsplit] using hyp
  left_inv := by
    rintro ⟨colour, hproper, hx, hy, hxp, hyp⟩
    apply Subtype.ext
    change (disjointSumColourEquiv huntWeakCrossoverCode
      huntMarkedEdgeCode (Fin 3)).symm
        ((huntMarkedCellSplitColour colour).1,
          huntMarkedEdgeColour x y) = colour
    have h := (huntMarkedCell_colour_iff colour).mp hproper
    have hwest : (huntMarkedCellSplitColour colour).2 0 = x :=
      (huntMarked_split_west colour).trans hx
    have hnorth : (huntMarkedCellSplitColour colour).2 1 = y := by
      calc
        (huntMarkedCellSplitColour colour).2 1 =
          (huntMarkedCellSplitColour colour).1 10 := h.2.2.2
        _ = colour 10 := huntMarked_split_north colour
        _ = y := hy
    have hedge : huntMarkedEdgeColour x y =
        (huntMarkedCellSplitColour colour).2 := by
      funext dart
      fin_cases dart
      · exact hwest.symm
      · exact hnorth.symm
    rw [hedge]
    exact (disjointSumColourEquiv huntWeakCrossoverCode
      huntMarkedEdgeCode (Fin 3)).symm_apply_apply colour
  right_inv := by
    rintro ⟨old, hproper, hx, hy, hxp, hyp⟩
    apply Subtype.ext
    exact congrArg Prod.fst
      ((disjointSumColourEquiv huntWeakCrossoverCode
        huntMarkedEdgeCode (Fin 3)).apply_symm_apply
          (old, huntMarkedEdgeColour x y))

/-- The marked cell retains Hunt's factor two exactly when the two
signals propagate and the marked input edge is properly coloured. -/
theorem huntMarkedPhysicalBoundaryFibre_card
    (x y xp yp : Fin 3) :
    Fintype.card (HuntMarkedPhysicalBoundaryFibre x y xp yp) =
      if xp = x ∧ yp = y ∧ x ≠ y then 2 else 0 := by
  classical
  by_cases hxy : x ≠ y
  · rw [Fintype.card_congr
      (huntMarkedPhysicalBoundaryFibreEquiv x y xp yp hxy),
      huntWeakPhysicalBoundaryFibre_card]
    by_cases hports : xp = x ∧ yp = y
    · simp [hports, hxy]
    · have htriple : ¬(xp = x ∧ yp = y ∧ x ≠ y) := by
        intro h
        exact hports ⟨h.1, h.2.1⟩
      simp [hports, htriple]
  · have hempty : IsEmpty (HuntMarkedPhysicalBoundaryFibre
        x y xp yp) := ⟨by
      rintro ⟨colour, hproper, hx, hy, hxp, hyp⟩
      have h := (huntMarkedCell_colour_iff colour).mp hproper
      have hfirst : (huntMarkedCellSplitColour colour).1 0 = x := by
        calc
          _ = (huntMarkedCellSplitColour colour).2 0 := h.2.2.1.symm
          _ = colour 64 := huntMarked_split_west colour
          _ = x := hx
      have hsecond : (huntMarkedCellSplitColour colour).1 10 = y :=
        (huntMarked_split_north colour).trans hy
      exact hxy (by simpa [hfirst, hsecond] using h.2.1)⟩
    rw [Fintype.card_eq_zero_iff.mpr hempty]
    simp [hxy]

end SymPlGH.Problem
