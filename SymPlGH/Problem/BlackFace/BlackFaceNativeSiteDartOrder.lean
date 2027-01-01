module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeRotationRows
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamPieces

/-!
# The signed arm and both rails at an original checkerboard site

On both shores the inverse native rotation first follows the
same signed arm and black leaf as the printed site piece. It
reads rail zero and rail one in that order at the leaf.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.Source SymPlGH.Source.Permutation
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceNativeSiteDartOrder.map := publicBlockFaceMap input
open BlackFaceNativeSiteDartOrder
variable (well : (map input).WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
    (seed : PublicBlackDart input) (v : PublicExteriorSite input)

abbrev BlackFaceNativeSiteDartOrder.printed := checkerboardPrintedSiteRow input v
private abbrev named := publicCheckerboardSiteDarts input success v
abbrev BlackFaceNativeSiteDartOrder.pair := checkerboardPrintedArmLeafPair input well success v
private abbrev chart := publicCheckerboardWireChart input success
private abbrev wire := PublicCheckerboardWire input success
private abbrev oldFlag := PublicCheckerboardDart input success
private abbrev number (f : oldFlag input success) := (publicCheckerboardFlagIndex input success f).val

private theorem formPerm_after_prefix {A : Type} [DecidableEq A] (front back : List A) (a b : A)
    (distinct : (front ++ a :: b :: back).Nodup) :
    (front ++ a :: b :: back).formPerm a = b := by
  have after : ((a :: b :: back) ++ front).Nodup := (List.perm_append_comm).nodup_iff.mp distinct
  have same : ((a :: b :: back) ++ front).formPerm = (front ++ a :: b :: back).formPerm := by
    rw [← List.rotate_append_length_eq front (a :: b :: back)]
    exact List.formPerm_rotate _ distinct _
  rw [← same]
  exact List.formPerm_apply_head a b (back ++ front) after

include success in
/-- A site flag has a unique printed address within its original row. -/
theorem checkerboardPrintedSite_nodup : (printed input v).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [← publicCheckerboardSiteDarts_number input success v]
  exact (publicCheckerboardSiteDarts_nodup input success v).map
    (fun _ _ same => (publicCheckerboardFlagIndex input success).injective (Fin.ext same))

/-- The printed arm is followed by its assigned black leaf,
including the pair across the original left-shore cut. -/
theorem checkerboardPrintedSite_arm_next (arm : CheckerboardPrintedArms input v) :
    checkerboardArmAt input arm.val ∈ printed input v ∧
      (printed input v).formPerm (checkerboardArmAt input arm.val) =
        checkerboardLeafAt input ((pair input well success v) arm).val := by
  cases v with
  | inl v =>
    refine ⟨?_,checkerboardPrintedArmLeafPair_left input well success v arm⟩
    rw [printed,checkerboardPrintedSiteRow_left input success]
    refine List.mem_map.mpr ⟨arm.val,arm.property.1,?_⟩
    have left : computedCheckerboardBit (map input) arm.val = false := arm.property.2
    simp only [checkerboardLeftSiteFlag,left,Bool.false_eq_true,ite_false]
  | inr v =>
    let word := (checkerboardOriginalSiteRow input (.inr v)).filter (computedCheckerboardBit (map input))
    have member : arm.val ∈ word := List.mem_filter.mpr ⟨arm.property.1,arm.property.2⟩
    obtain ⟨before,after,split⟩ := List.append_of_mem member
    let emit := fun d => [checkerboardArmAt input d,checkerboardLeafAt input d]
    have shape : printed input (.inr v) = before.flatMap emit ++
        checkerboardArmAt input arm.val :: checkerboardLeafAt input arm.val :: after.flatMap emit := by
      rw [printed,checkerboardPrintedSiteRow_right input success]
      change word.flatMap emit = _
      rw [split,List.flatMap_append,List.flatMap_cons]
      rfl
    rw [shape]
    exact ⟨by simp,formPerm_after_prefix _ _ _ _ (shape ▸ checkerboardPrintedSite_nodup input success (.inr v))⟩

private def armBase (a : CheckerboardPrintedArms input v) : wire input success × Bool :=
  (.inl ((checkerboardSignedArmWires input success).symm ⟨v,a⟩),false)

private def leafVisit (b : CheckerboardPrintedLeaves input v) : PublicBlackDart input := checkerboardSiteLeafDarts input ⟨v,b⟩

private def leafBase (b : CheckerboardPrintedLeaves input v) : wire input success × Bool :=
  (.inr (publicBlackDartEquiv input success (leafVisit input v b)),false)

private theorem arm_number (arm : CheckerboardPrintedArms input v) :
    number input success (chart input success (armBase input success v arm)) = (checkerboardArmAt input arm.val).1 ∧
      chart input success (armBase input success v arm) ∈ named input success v := by
  let edge := (checkerboardSignedArmWires input success).symm ⟨v,arm⟩
  let old := publicBlockEdgeDart input edge.1.val edge.2
  have asArm := congrArg (fun p : (s : PublicExteriorSite input) × CheckerboardPrintedArms input s => p.2.val)
    ((checkerboardSignedArmWires input success).apply_symm_apply ⟨v,arm⟩)
  have source : old = arm.val := (checkerboardSignedArmWires_at input success edge.1 edge.2).symm.trans asArm
  have kept : publicSpokeNegative input success old = true := by
    unfold publicSpokeNegative
    change computedPublicNegativeEdge input success (publicBlockFaceEdge input
      (publicBlockEdgeDart input edge.1.val edge.2)) = true
    rw [publicBlockFaceEdge_edgeDart]
    exact edge.1.property
  have flag : chart input success (armBase input success v arm) = publicCheckerboardSiteArm input success old kept := rfl
  refine ⟨?_,?_⟩
  · exact (congrArg (number input success) flag).trans
      ((publicCheckerboardSiteArm_number input success old kept).trans (congrArg (fun d => (checkerboardArmAt input d).1) source))
  · apply (mem_publicCheckerboardSiteDarts input success v _).mpr
    rw [flag]
    refine ⟨rfl,?_⟩
    change publicBlockFaceHost input old = v
    rw [source]
    exact (mem_checkerboardOriginalSiteRow input v _).mp arm.property.1

private theorem leaf_number (leaf : CheckerboardPrintedLeaves input v) :
    number input success (chart input success (leafBase input success v leaf)) = (checkerboardLeafAt input leaf.val).1 := by
  have flag : chart input success (leafBase input success v leaf) =
      publicCheckerboardSiteSpoke input success (leafVisit input v leaf) :=
    publicCheckerboardWireChart_spoke input success (leafVisit input v leaf) false
  exact (congrArg (number input success) flag).trans
    (publicCheckerboardSiteSpoke_number input success (leafVisit input v leaf))

attribute [local irreducible] checkerboardOriginalSiteRow publicCheckerboardSiteDarts

private theorem leaf_member (leaf : CheckerboardPrintedLeaves input v) :
    chart input success (leafBase input success v leaf) ∈ named input success v := by
  rw [leafBase,publicCheckerboardWireChart_spoke]
  apply (mem_publicCheckerboardSiteDarts input success v _).mpr
  refine ⟨rfl,?_⟩
  exact (mem_checkerboardOriginalSiteRow input v _).mp leaf.property.1

private theorem base_previous {a b : wire input success × Bool} {first second : ExteriorSiteFlag}
    (aListed : chart input success a ∈ named input success v)
    (aNumber : number input success (chart input success a) = first.1)
    (bNumber : number input success (chart input success b) = second.1)
    (firstListed : first ∈ printed input v)
    (next : (printed input v).formPerm first = second) :
    (checkerboardRailBaseRotation input success).symm a = b := by
  let root := chart input success
  let f := root a
  let letters := named input success v
  let tags := printed input v
  let encode := number input success
  have lettersRead : letters.map encode = tags.map Prod.fst := publicCheckerboardSiteDarts_number input success v
  have numbered : (letters.map encode).Nodup := (publicCheckerboardSiteDarts_nodup input success v).map
    (fun _ _ same => (publicCheckerboardFlagIndex input success).injective (Fin.ext same))
  have tagsClean : (tags.map Prod.fst).Nodup := lettersRead ▸ numbered
  have step : (tags.map Prod.fst).formPerm first.1 = second.1 :=
    (formPerm_map_apply_of_mem tags Prod.fst tagsClean _ firstListed).trans (congrArg Prod.fst next)
  apply root.injective
  change root (root.symm ((publicCheckerboardRotation input success).symm f)) = _
  rw [Equiv.apply_symm_apply]
  apply (publicCheckerboardFlagIndex input success).injective
  apply Fin.ext
  change encode ((publicCheckerboardRotation input success).symm f) = encode (root b)
  calc
    _ = encode (letters.formPerm f) := congrArg encode (public_checkerboard_site_inverse input success v f aListed)
    _ = (letters.map encode).formPerm (encode f) := (formPerm_map_apply_of_mem letters encode numbered f aListed).symm
    _ = (tags.map Prod.fst).formPerm first.1 :=
      congrArg₂ (fun list num => (list : List ℕ).formPerm num) lettersRead aNumber
    _ = _ := step.trans bNumber.symm

private theorem base_arm_previous (arm : CheckerboardPrintedArms input v) :
    (checkerboardRailBaseRotation input success).symm (armBase input success v arm) =
      leafBase input success v (pair input well success v arm) :=
  base_previous input success v (arm_number input success v arm).2
    (arm_number input success v arm).1
    (leaf_number input success v (pair input well success v arm))
    (checkerboardPrintedSite_arm_next input well success v arm).1
    (checkerboardPrintedSite_arm_next input well success v arm).2

include well success in
/-- Every typed original leaf occurs in the printed contour row. -/
theorem checkerboardPrintedSite_leaf_mem (leaf : CheckerboardPrintedLeaves input v) :
    checkerboardLeafAt input leaf.val ∈ printed input v := by
  let arm := (pair input well success v).symm leaf
  have same := (pair input well success v).apply_symm_apply leaf
  have next := checkerboardPrintedSite_arm_next input well success v arm
  rw [same] at next
  rw [← next.2]
  exact List.formPerm_apply_mem_of_mem next.1

private abbrev extra := checkerboardNativeRibbonExtra input success
private abbrev ribbon := checkerboardNativeRibbonSystem input success
abbrev BlackFaceNativeSiteDartOrder.row := (checkerboardNativeRotationRows input success seed).rotation

private def liftedArm (arm : CheckerboardPrintedArms input v) : VariableRibbonDart (extra input success) :=
  variableRibbonBoundary (extra input success) (armBase input success v arm)

private def liftedLeaf (leaf : CheckerboardPrintedLeaves input v) (rail : Fin 2) : VariableRibbonDart (extra input success) :=
  ⟨leafBase input success v leaf,rail.rev⟩

private theorem liftedLeaf_read (leaf : CheckerboardPrintedLeaves input v) (rail : Fin 2) :
    checkerboardRibbonDirectedDart input success (liftedLeaf input success v leaf rail) =
      checkerboardNativeSocketDart input success seed (.inl v) (.inr (leaf,rail)) := by
  have read := checkerboardRibbonDart_matrix input success (leafVisit input v leaf) false rail.rev
  have restored := congrArg (fun ends : CheckerboardNativeWire input success × Bool => (ends.1,!ends.2)) read
  calc
    _ = ((.inr (leafVisit input v leaf,rail) : CheckerboardNativeWire input success),true) := by
      change ((checkerboardRibbonDart input success (liftedLeaf input success v leaf rail)).1,
        !(checkerboardRibbonDart input success (liftedLeaf input success v leaf rail)).2) = _
      simpa only [liftedLeaf,leafBase,Bool.false_eq_true,ite_false,Bool.not_false,Fin.rev_rev] using restored
    _ = _ := by
      have named := checkerboardNativeSocketEnds_wire input success seed (.inl v) (.inr (leaf,rail))
      have past := checkerboardNativeSocketEnds_site input success seed v (.inr (leaf,rail))
      exact (Prod.ext named (congrArg Bool.not past)).symm

private theorem compiled_previous (d : VariableRibbonDart (extra input success)) :
    (row input success seed).symm (checkerboardRibbonDirectedDart input success d) =
      checkerboardRibbonDirectedDart input success ((ribbon input success).left.symm d) := by
  apply (row input success seed).injective
  rw [Equiv.apply_symm_apply]
  rw [show row input success seed = checkerboardNativeDirectedRotation input success from
    checkerboardNativeRotationRows_rotation input success seed]
  rw [checkerboardNativeDirectedRotation_ribbon,Equiv.apply_symm_apply]

/-- In the original numbering the printed arm runs to the first
rail of its own paired leaf on either shore. -/
theorem checkerboardNativeSiteDart_arm_previous (arm : CheckerboardPrintedArms input v) :
    (row input success seed).symm (checkerboardNativeSocketDart input success seed (.inl v) (.inl arm)) =
      checkerboardNativeSocketDart input success seed (.inl v) (.inr (pair input well success v arm,0)) := by
  change (row input success seed).symm (checkerboardRibbonDirectedDart input success (liftedArm input success v arm)) = _
  rw [compiled_previous,← liftedLeaf_read input success seed v]
  apply congrArg (checkerboardRibbonDirectedDart input success)
  change (⟨(checkerboardRailBaseRotation input success).symm (armBase input success v arm),Fin.last _⟩ :
    VariableRibbonDart (extra input success)) = _
  exact congrArg (fun p : wire input success × Bool => (⟨p,Fin.last _⟩ : VariableRibbonDart (extra input success)))
    (base_arm_previous input well success v arm)

/-- The site's printed first rail is followed by the second
rail of exactly the same black visit. -/
theorem checkerboardNativeSiteDart_leaf_previous (leaf : CheckerboardPrintedLeaves input v) :
    (row input success seed).symm (checkerboardNativeSocketDart input success seed (.inl v) (.inr (leaf,0))) =
      checkerboardNativeSocketDart input success seed (.inl v) (.inr (leaf,1)) := by
  rw [← liftedLeaf_read input success seed v leaf 0,compiled_previous,← liftedLeaf_read input success seed v leaf 1]
  exact congrArg (checkerboardRibbonDirectedDart input success)
    (checkerboardNativeRibbon_matrix_step input success (leafVisit input v leaf) false)

include well in
/-- The second rail of a leaf exits to the next printed arm. -/
theorem checkerboardNativeSiteDart_leaf_exit (leaf : CheckerboardPrintedLeaves input v)
    (arm : CheckerboardPrintedArms input v)
    (next : (printed input v).formPerm (checkerboardLeafAt input leaf.val) =
      checkerboardArmAt input arm.val) :
    (row input success seed).symm (checkerboardNativeSocketDart input success seed (.inl v) (.inr (leaf,1))) =
      checkerboardNativeSocketDart input success seed (.inl v) (.inl arm) := by
  rw [← liftedLeaf_read input success seed v leaf 1,compiled_previous]
  change checkerboardRibbonDirectedDart input success ((ribbon input success).left.symm
    (liftedLeaf input success v leaf 1)) = checkerboardRibbonDirectedDart input success (liftedArm input success v arm)
  apply congrArg (checkerboardRibbonDirectedDart input success)
  change (⟨(checkerboardRailBaseRotation input success).symm (leafBase input success v leaf),Fin.last _⟩ :
    VariableRibbonDart (extra input success)) = _
  have base := base_previous input success v
    (leaf_member input success v leaf) (leaf_number input success v leaf)
    (arm_number input success v arm).1 (checkerboardPrintedSite_leaf_mem input well success v leaf) next
  exact congrArg (fun p : wire input success × Bool => (⟨p,Fin.last _⟩ : VariableRibbonDart (extra input success))) base

end SymPlGH.Record
