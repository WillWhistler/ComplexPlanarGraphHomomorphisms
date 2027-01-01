module

public import SymPlGH.Source.ShapeClosedEdgeCutReglueRotation
public import SymPlGH.Source.PairGlueTwoCycleGenus
public import SymPlGH.Source.Map.MapComponentQuotient
public import SymPlGH.Source.CanonicalMapEulerBound

/-!
# Generic planarity of a cut closed edge

Re-gluing the two fresh boundary flags recovers the original closed map
up to an explicit identity-numbered dart isomorphism. The cut itself
inserts a two-dart boundary vertex; neutral suppression preserves Euler
measure. These facts show that cutting any edge of a planar closed code
keeps the resulting two-port code planar.
-/

@[expose] public section

namespace SymPlGH.Source.ShapeCode

open SymPlGH.Diagram
open SymPlGH.Diagram.ShapeCode

/-- The original closed map and the cut-then-re-glued map have identical
dart numbering, rotation and pairing under a finite cast equivalence. -/
def cutReglueMapIsomorphism
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (selected : Fin code.flag_count) :
    MapCode.Isomorphism
      (canonicalMap code hwell)
      (canonicalMap (cutReglue code hwell selected)
        (cutReglue_wellFormed code hwell selected)) where
  dartEquiv := cutReglueFlagEquiv code hwell selected
  rotation_commutes := by
    intro flag
    exact (cutReglue_rotation_commutes code hwell hclosed selected flag).symm
  pairing_commutes := by
    intro flag
    exact (cutReglue_pairing_commutes code hwell selected flag).symm

private theorem cutFreshZero_cast
    (code : ShapeCode) (hclosed : code.boundaryCount = 0)
    (selected : Fin code.flag_count)
    (hcount : (code.cutEdge selected).boundaryCount = 2) :
    cutFreshZero code selected = Fin.cast hcount.symm (0 : Fin 2) := by
  apply Fin.ext
  simp only [Fin.val_cast]
  simp [cutFreshZero, hclosed]

private theorem cutFreshOne_cast
    (code : ShapeCode) (hclosed : code.boundaryCount = 0)
    (selected : Fin code.flag_count)
    (hcount : (code.cutEdge selected).boundaryCount = 2) :
    cutFreshOne code selected = Fin.cast hcount.symm (1 : Fin 2) := by
  apply Fin.ext
  simp only [Fin.val_cast]
  simp [cutFreshOne, hclosed]

/-- The two fresh boundary flags of a cut closed edge are a complete
two-dart boundary rotation cycle. -/
theorem cutEdge_freshBoundary_twoCycle
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (selected : Fin code.flag_count) :
    Permutation.IsDisplayedTwoCycle
      (canonicalRotation (code.cutEdge selected)
        (code.cutEdge_wellFormed hwell selected))
      ((code.cutEdge selected).boundaryFlag (cutFreshZero code selected))
      ((code.cutEdge selected).boundaryFlag (cutFreshOne code selected)) := by
  let hcount : (code.cutEdge selected).boundaryCount = 2 := by
    simp [hclosed]
  have hcycle := boundaryTwo_isDisplayedTwoCycle
    (code.cutEdge selected)
    (code.cutEdge_wellFormed hwell selected) hcount
  rw [cutFreshZero_cast code hclosed selected hcount,
    cutFreshOne_cast code hclosed selected hcount]
  exact hcycle

/-- Cutting a selected edge preserves componentwise planarity of the
canonical map, including disconnected and free-circle inputs. -/
theorem cutEdge_isPlanar
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (selected : Fin code.flag_count)
    (hplanar : (canonicalMap code hwell).IsPlanar) :
    (canonicalMap (code.cutEdge selected)
      (code.cutEdge_wellFormed hwell selected)).IsPlanar := by
  let cut := code.cutEdge selected
  let hcut := code.cutEdge_wellFormed hwell selected
  let b0 := cutFreshZero code selected
  let b1 := cutFreshOne code selected
  let hb := cutFreshZero_ne_one code selected
  have hreglued :
      (canonicalMap (cutReglue code hwell selected)
        (cutReglue_wellFormed code hwell selected)).IsPlanar :=
    (cutReglueMapIsomorphism code hwell hclosed selected).isPlanar_iff.mp
      hplanar
  have hregluedMeasure :=
    (canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
      (cutReglue code hwell selected)
      (cutReglue_wellFormed code hwell selected)).mp hreglued
  have hmeasure := gluePair_componentEulerMeasure_eq_of_twoCycle
    cut hcut b0 b1 hb
    (cutEdge_freshBoundary_twoCycle code hwell hclosed selected)
  have hcutMeasure : (canonicalMap cut hcut).componentEulerMeasure = 0 := by
    rw [← hmeasure]
    exact hregluedMeasure
  exact (canonicalMap_isPlanar_iff_componentEulerMeasure_eq_zero
    cut hcut).mpr hcutMeasure

end SymPlGH.Source.ShapeCode
