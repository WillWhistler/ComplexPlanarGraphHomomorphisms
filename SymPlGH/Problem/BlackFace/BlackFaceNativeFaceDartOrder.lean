module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeRotationRows
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalTrace

/-!
# The exact two-rail rotation at a retained black face

The original face contour advances by the predecessor of the
centre rotation. After doubling, the positive centre rotation
follows rail zero, rail one, then the previous face visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Source.Permutation
open PlanarHom.MultiGraph.Kasteleyn
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceNativeFaceDartOrder.map := publicBlockFaceMap input
open BlackFaceNativeFaceDartOrder
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
    (seed : PublicBlackDart input)

private theorem oldWell : (map input).WellFormed :=
  let graph := input.toOrdinaryInput
  (graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)).1

private abbrev visitWidth (root : PublicBlackDart input) :=
  (MapCode.orbitPortList ((map input).facePermutation (oldWell input)) root.val).length

attribute [local irreducible] MapCode.orbitPortList publicCheckerboardRotation

private theorem centre_visit_next (root : PublicBlackDart input) (j : Fin (visitWidth input root)) :
    (publicCheckerboardRotation input success).symm
      (publicCheckerboardCentreFlag input success (publicCheckerboardContourAt input success root j)) =
    publicCheckerboardCentreFlag input success
      (publicCheckerboardContourAt input success root (finRotate (visitWidth input root) j)) := by
  have centre := publicCheckerboardCentreFlag_tour input success (publicCheckerboardContourAt input success root j) 1
  simp only [Function.iterate_one] at centre
  refine centre.trans (congrArg (publicCheckerboardCentreFlag input success) ?_)
  apply Subtype.ext
  rw [publicCheckerboardContourAt_next]
  exact MapCode.facePermutation_apply (map input) (oldWell input) _

variable (f : CheckerboardNativeFace input seed)

abbrev BlackFaceNativeFaceDartOrder.width := checkerboardNativeFaceWidth input seed f
private abbrev Extra := checkerboardNativeRibbonExtra input success
private abbrev turn := checkerboardRailBaseRotation input success
private abbrev family := checkerboardNativeRibbonSystem input success
abbrev BlackFaceNativeFaceDartOrder.rows := checkerboardNativeRotationRows input success seed
abbrev BlackFaceNativeFaceDartOrder.coupon : CheckerboardNativeCoupon input success seed := .inr (.inr f)
abbrev BlackFaceNativeFaceDartOrder.dart (x : Fin (width input seed f) × Fin 2) :=
  checkerboardNativeSocketDart input success seed (coupon input success seed f) x

private def visit (j : Fin (width input seed f)) : PublicBlackDart input :=
  publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f j)

private theorem visit_next (j : Fin (width input seed f)) :
    (publicCheckerboardRotation input success).symm
      (publicCheckerboardCentreFlag input success (visit input success seed f j)) =
    publicCheckerboardCentreFlag input success
      (visit input success seed f (finRotate (width input seed f) j)) := by
  cases f with
  | none => exact centre_visit_next input success seed j
  | some openFace => exact centre_visit_next input success (publicCheckerboardUnopenedSeed input seed openFace) j

private def visitBase (j : Fin (width input seed f)) : PublicCheckerboardWire input success × Bool :=
  (.inr (publicBlackDartEquiv input success (visit input success seed f j)),true)

private theorem base_predecessor (j : Fin (width input seed f)) :
    (turn input success).symm (visitBase input success seed f j) =
      visitBase input success seed f (finRotate (width input seed f) j) := by
  let chart := publicCheckerboardWireChart input success
  apply chart.injective
  change chart (chart.symm ((publicCheckerboardRotation input success).symm
    (chart (visitBase input success seed f j)))) = _
  have atVisit (k : Fin (width input seed f)) : chart (visitBase input success seed f k) =
      publicCheckerboardCentreFlag input success (visit input success seed f k) :=
    publicCheckerboardWireChart_spoke input success (visit input success seed f k) true
  rw [Equiv.apply_symm_apply,atVisit,atVisit]
  exact visit_next input success seed f j

private def expanded (j : Fin (width input seed f)) (rail : Fin 2) : VariableRibbonDart (Extra input success) :=
  ⟨visitBase input success seed f j,rail⟩

private theorem expanded_dart (j : Fin (width input seed f)) (rail : Fin 2) :
    checkerboardRibbonDirectedDart input success (expanded input success seed f j rail) =
      dart input success seed f (j,rail) := by
  have name := checkerboardRibbonDart_matrix input success (visit input success seed f j) true rail
  exact congrArg (fun q : CheckerboardNativeWire input success × Bool => (q.1,!q.2)) name

private theorem rows_predecessor (a : VariableRibbonDart (Extra input success)) :
    (rows input success seed).rotation.symm (checkerboardRibbonDirectedDart input success a) =
      checkerboardRibbonDirectedDart input success ((family input success).left.symm a) := by
  apply (rows input success seed).rotation.injective
  rw [Equiv.apply_symm_apply,checkerboardNativeRotationRows_rotation,checkerboardNativeDirectedRotation_ribbon,
    Equiv.apply_symm_apply]

private theorem expanded_predecessor_zero (j : Fin (width input seed f)) :
    (family input success).left.symm (expanded input success seed f j 0) =
      expanded input success seed f (finRotate (width input seed f) j) 1 := by
  let base := (turn input success).symm (visitBase input success seed f j)
  change (⟨base,Fin.last _⟩ : VariableRibbonDart (Extra input success)) = _
  have changed := base_predecessor input success seed f j
  exact congrArg (fun p : PublicCheckerboardWire input success × Bool =>
    (⟨p,Fin.last _⟩ : VariableRibbonDart (Extra input success))) changed

/-- The positive rotation at a black face first visits both
rails of one occurrence. -/
theorem checkerboardNativeFaceDart_next_zero (j : Fin (width input seed f)) :
    (rows input success seed).rotation (dart input success seed f (j,0)) =
      dart input success seed f (j,1) := by
  apply (rows input success seed).rotation.symm.injective
  rw [Equiv.symm_apply_apply,← expanded_dart input success seed f j 1,
    rows_predecessor,← expanded_dart input success seed f j 0]
  exact congrArg (checkerboardRibbonDirectedDart input success)
    (checkerboardNativeRibbon_matrix_step input success (visit input success seed f j) true).symm

/-- The second rail continues at rail zero of the previous
printed occurrence, including the cyclic wrap. -/
theorem checkerboardNativeFaceDart_next_one (j : Fin (width input seed f)) :
    (rows input success seed).rotation (dart input success seed f (j,1)) =
      dart input success seed f ((finRotate (width input seed f)).symm j,0) := by
  let i := (finRotate (width input seed f)).symm j
  apply (rows input success seed).rotation.symm.injective
  rw [Equiv.symm_apply_apply,← expanded_dart input success seed f i 0,rows_predecessor,
    expanded_predecessor_zero,Equiv.apply_symm_apply,expanded_dart]

end SymPlGH.Record
