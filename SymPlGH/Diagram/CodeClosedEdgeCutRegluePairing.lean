module

public import SymPlGH.Diagram.CodeClosedEdgeCutReglueSurvivors
public import SymPlGH.Diagram.CodeGlueFoldFarPairing

/-!
# Pairing preservation under cut and canonical re-gluing

The selected edge is recovered by the boundary-far rewiring lemma.
Every other edge keeps both old flags through the survivor embedding.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Cutting and regluing an edge gives a well-formed code. -/
theorem cutReglue_wellFormed
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) :
    (cutReglue code hwell selected).WellFormed :=
  (code.cutEdge selected).gluePair_wellFormed
    (code.cutEdge_wellFormed hwell selected)
    (cutFreshZero code selected) (cutFreshOne code selected)
    (cutFreshZero_ne_one code selected)

private theorem selected_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected : Fin code.flag_count) :
    (cutReglue code hwell selected).pairing
      (cutReglueFlagEquiv code hwell selected selected) =
    cutReglueFlagEquiv code hwell selected (code.pairing selected) := by
  let cut := code.cutEdge selected
  let b0 := cutFreshZero code selected
  let b1 := cutFreshOne code selected
  let e := cutReglueFlagEquiv code hwell selected
  have hfirst :
      ((cut.survivingFlagEquiv
        (code.cutEdge_wellFormed hwell selected)
        b0 b1 (cutFreshZero_ne_one code selected)).symm
          (e selected)).val =
        cut.pairing (cut.boundaryFlag b0) := by
    rw [show
      ((cut.survivingFlagEquiv
        (code.cutEdge_wellFormed hwell selected)
        b0 b1 (cutFreshZero_ne_one code selected)).symm
          (e selected)).val =
        (cutOldSurvivor code selected selected).val from
      congrArg Subtype.val
        (cutReglueFlagEquiv_symm_survivor code hwell selected selected)]
    simp [cutOldSurvivor, cut, b0, cutFreshZero]
  have hsecond :
      ((cut.survivingFlagEquiv
        (code.cutEdge_wellFormed hwell selected)
        b0 b1 (cutFreshZero_ne_one code selected)).symm
          (e (code.pairing selected))).val =
        cut.pairing (cut.boundaryFlag b1) := by
    rw [show
      ((cut.survivingFlagEquiv
        (code.cutEdge_wellFormed hwell selected)
        b0 b1 (cutFreshZero_ne_one code selected)).symm
          (e (code.pairing selected))).val =
        (cutOldSurvivor code selected (code.pairing selected)).val from
      congrArg Subtype.val
        (cutReglueFlagEquiv_symm_survivor code hwell selected
          (code.pairing selected))]
    simp [cutOldSurvivor, cut, b1, cutFreshOne]
  exact cut.gluePair_pairing_boundaryFar
    (code.cutEdge_wellFormed hwell selected) b0 b1
    (cutFreshZero_ne_one code selected)
    (e selected) (e (code.pairing selected))
    hfirst hsecond

/-- The numeric flag equivalence intertwines the old pairing and the
pairing after re-gluing the cut edge. -/
theorem cutReglue_pairing_commutes
    (code : ShapeCode) (hwell : code.WellFormed)
    (selected flag : Fin code.flag_count) :
    (cutReglue code hwell selected).pairing
      (cutReglueFlagEquiv code hwell selected flag) =
    cutReglueFlagEquiv code hwell selected (code.pairing flag) := by
  let e := cutReglueFlagEquiv code hwell selected
  by_cases hselected : flag = selected
  · subst flag
    exact selected_pairing code hwell selected
  by_cases hmate : flag = code.pairing selected
  · subst flag
    rw [hwell.pairing_involutive selected]
    have hforward := selected_pairing code hwell selected
    calc
      (cutReglue code hwell selected).pairing
          (e (code.pairing selected)) =
        (cutReglue code hwell selected).pairing
          ((cutReglue code hwell selected).pairing (e selected)) := by
          rw [hforward]
      _ = e selected :=
        (cutReglue_wellFormed code hwell selected).pairing_involutive _
  · let cut := code.cutEdge selected
    let b0 := cutFreshZero code selected
    let b1 := cutFreshOne code selected
    have hpair :
        cut.pairing
          ((cut.survivingFlagEquiv
            (code.cutEdge_wellFormed hwell selected)
            b0 b1 (cutFreshZero_ne_one code selected)).symm
              (e flag)).val =
          ((cut.survivingFlagEquiv
            (code.cutEdge_wellFormed hwell selected)
            b0 b1 (cutFreshZero_ne_one code selected)).symm
              (e (code.pairing flag))).val := by
      rw [congrArg Subtype.val
        (cutReglueFlagEquiv_symm_survivor code hwell selected flag)]
      rw [congrArg Subtype.val
        (cutReglueFlagEquiv_symm_survivor code hwell selected
          (code.pairing flag))]
      exact code.cutEdge_pairing_other selected flag hselected hmate
    exact cut.gluePair_pairing_of_survivingMate
      (code.cutEdge_wellFormed hwell selected) b0 b1
      (cutFreshZero_ne_one code selected)
      (e flag) (e (code.pairing flag)) hpair

end SymPlGH.Diagram.ShapeCode
