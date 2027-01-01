module

public import SymPlGH.Bridge.RotationContourEulerSystem
public import SymPlGH.Bridge.RotationRowsFromOrbits
public import SymPlGH.Problem.BlackFace.BlackFaceNativeBaseVertices

/-!
# Rotation rows on the native checkerboard wires

The numbered checkerboard ribbon gives the rotation of the
actual site, signed-edge coupon and trace coupon incidences.
The typed rows and both numeric generators retain those
same wire-end addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Diagram
open SymPlGH.TwoSorted PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

abbrev BlackFaceNativeRotationRows.Wire := CheckerboardNativeWire input success
open BlackFaceNativeRotationRows
private abbrev Extra := checkerboardNativeRibbonExtra input success
abbrev BlackFaceNativeRotationRows.system := checkerboardNativeRibbonSystem input success
abbrev BlackFaceNativeRotationRows.graph := checkerboardNativeRailSkeleton input success seed
abbrev BlackFaceNativeRotationRows.directed := checkerboardRibbonDirectedDart input success
abbrev turn_blackFaceNativeRotationRows := checkerboardNativeDirectedRotation input success
private abbrev chart := publicCheckerboardWireChart input success
private abbrev baseTurn := checkerboardRailBaseRotation input success
private abbrev baseNumber := publicCheckerboardRawFlag input success seed
private abbrev baseShape := publicCheckerboardShape input success seed
private abbrev baseWell := publicCheckerboardShape_wellFormed input success seed

attribute [local irreducible] publicExteriorRawShapeProgram publicCheckerboardRawFlag
attribute [local irreducible] publicCheckerboardRotation

private theorem forgetLane_ribbon (d : VariableRibbonDart (Extra input success)) :
    (checkerboardForgetRailLane input success (checkerboardRibbonDart input success d).1,
      (checkerboardRibbonDart input success d).2) = d.1 := by
  rcases d with ⟨⟨w,b⟩,i⟩
  cases w with
  | inl w => rfl
  | inr j =>
    change (Sum.inr (publicBlackDartEquiv input success ((publicBlackDartEquiv input success).symm j)),b) = _
    rw [Equiv.apply_symm_apply]

private theorem baseFlag_ribbon (d : VariableRibbonDart (Extra input success)) :
    let p := checkerboardNativeSocketOfRibbon input success seed d
    checkerboardNativeBaseFlag input success seed p.1 p.2 = chart input success d.1 := by
  intro p
  have read : checkerboardNativeSocketEnds input success seed p = checkerboardRibbonDart input success d :=
    (checkerboardNativeSocketEnds input success seed).apply_symm_apply _
  change chart input success
    (checkerboardForgetRailLane input success (checkerboardNativeSocketEnds input success seed p).1,
      (checkerboardNativeSocketEnds input success seed p).2) = _
  rw [read,forgetLane_ribbon]

private theorem rotation_cell_eq {first second : MapCode} (equal : first = second)
    (a : Fin first.dartCount) (b : Fin second.dartCount) (same : a.val = b.val) :
    (first.rotation a).val = (second.rotation b).val := by
  subst second
  have read : a = b := Fin.ext same
  rw [read]

private theorem baseNumber_intertwines (d : PublicCheckerboardDart input success) :
    baseNumber input success seed (publicCheckerboardRotation input success d) =
      canonicalRotation (baseShape input success seed) (baseWell input success seed) (baseNumber input success seed d) := by
  let address := baseNumber input success seed d
  have same := rotation_cell_eq (publicCheckerboardShape_canonicalMap input success seed) address address rfl
  apply Fin.ext
  exact (congrArg Fin.val (MapCode.ofNumberedPermutations_rotation
    (baseNumber input success seed) (publicCheckerboardRotation input success)
    (publicCheckerboardPair input success) d)).symm.trans same.symm

private theorem ribbonHost_read (d : VariableRibbonDart (Extra input success)) :
    checkerboardBaseFlagCoupon input success seed (chart input success d.1) =
      ((graph input success seed).dartPair (directed input success d)).1 := by
  let p := checkerboardNativeSocketOfRibbon input success seed d
  calc
    _ = checkerboardBaseFlagCoupon input success seed (checkerboardNativeBaseFlag input success seed p.1 p.2) :=
      congrArg (checkerboardBaseFlagCoupon input success seed) (baseFlag_ribbon input success seed d).symm
    _ = p.1 := checkerboardNativeBaseFlag_coupon input success seed p.1 p.2
    _ = _ := (checkerboardRibbonDirectedDart_host input success seed d).symm

private theorem base_owners (a b : PublicCheckerboardDart input success) :
    (canonicalRotation (baseShape input success seed) (baseWell input success seed)).SameCycle
      (baseNumber input success seed a) (baseNumber input success seed b) ↔
      checkerboardBaseFlagCoupon input success seed a = checkerboardBaseFlagCoupon input success seed b := by
  let number := baseNumber input success seed
  let slots := flagSlotEquiv (baseShape input success seed) (baseWell input success seed)
  exact (canonicalRotation_sameCycle_iff_sameVertexSlot (baseShape input success seed)
    (baseWell input success seed) (number a) (number b)).trans
      (checkerboardBaseSlotCoupon_eq_iff input success seed (slots.symm (number a)) (slots.symm (number b))).symm

private theorem ribbon_sameCycle (a b : VariableRibbonDart (Extra input success)) :
    (system input success).left.SameCycle a b ↔
      ((graph input success seed).dartPair (directed input success a)).1 =
        ((graph input success seed).dartPair (directed input success b)).1 := by
  have lift := variableRibbonRotation_sameCycle (baseTurn input success) (Extra input success) a b
  have old := sameCycle_congr (chart input success)
    (first := baseTurn input success) (second := publicCheckerboardRotation input success) (by
      intro d
      change chart input success ((chart input success).symm (publicCheckerboardRotation input success (chart input success d))) = _
      rw [Equiv.apply_symm_apply]) a.1 b.1
  have numbered := sameCycle_congr (baseNumber input success seed)
    (baseNumber_intertwines input success seed) (chart input success a.1) (chart input success b.1)
  refine lift.trans (old.trans (numbered.trans ((base_owners input success seed _ _).trans ?_)))
  rw [ribbonHost_read, ribbonHost_read]

/-- The prescribed rotation cycles are exactly the incident
edge ends at each actual coupon. -/
theorem checkerboardNativeDirectedRotation_sameCycle (a b : Dart (Wire input success)) :
    (turn_blackFaceNativeRotationRows input success).SameCycle a b ↔
      ((graph input success seed).dartPair a).1 = ((graph input success seed).dartPair b).1 := by
  obtain ⟨a,rfl⟩ := (directed input success).surjective a
  obtain ⟨b,rfl⟩ := (directed input success).surjective b
  exact (sameCycle_congr (directed input success)
    (fun d => (checkerboardNativeDirectedRotation_ribbon input success d).symm) a b).symm.trans
      (ribbon_sameCycle input success seed a b)

/-- Every row is on the original named rail graph, with the
empty row at each isolated site. -/
def checkerboardNativeRotationRows : RotationRows (graph input success seed) :=
  RotationRows.ofHostOrbits (graph input success seed) (turn_blackFaceNativeRotationRows input success)
    (checkerboardNativeDirectedRotation_sameCycle input success seed)

/-- The rotation of the native rotation rows is the checkerboard turn. -/
@[simp] theorem checkerboardNativeRotationRows_rotation :
    (checkerboardNativeRotationRows input success seed).rotation = turn_blackFaceNativeRotationRows input success :=
  RotationRows.ofHostOrbits_rotation (graph input success seed) (turn_blackFaceNativeRotationRows input success)
    (checkerboardNativeDirectedRotation_sameCycle input success seed)

/-- The two checked permutations on the numbered ribbon are
also the geometric rotation and the reversal of the typed rows. -/
def checkerboardNativeRotationSystemIso :
    (system input success).Isomorphism (rotationSystem (checkerboardNativeRotationRows input success seed)) where
  pointEquiv := directed input success
  left_commutes d := by
    change directed input success ((system input success).left d) =
      (checkerboardNativeRotationRows input success seed).rotation (directed input success d)
    rw [checkerboardNativeRotationRows_rotation,checkerboardNativeDirectedRotation_ribbon]
  right_commutes := checkerboardRibbonDirectedDart_mate input success

/-- The typed rows inherit the proved componentwise plane
Euler characteristic of the numbered ribbon. -/
theorem checkerboardNativeRotationRows_zero :
    (rotationSystem (checkerboardNativeRotationRows input success seed)).planarEulerMeasure = 0 :=
  (checkerboardNativeRotationSystemIso input success seed).planarEulerMeasure_eq.symm.trans
    (checkerboardNativeRibbon_planar input success)

end SymPlGH.Record
