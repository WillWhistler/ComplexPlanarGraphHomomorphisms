module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfSelectedStep
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityConditionalRawValid

/-!
# Literal selected self-erasure row and terminal rotation

The target selected variable row is read back at its original physical
dart names.  The resulting ordered list is precisely the original left
row with both selected equality incidence darts deleted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation


/-- The darts of the surviving ports are the old left darts. -/
theorem rightEqualitySurvivingPorts_oldFalseDarts
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount)) :
    (rightEqualitySurvivingPorts edgeCount blockStart hbinary ports).map
        (fun edge =>
          (rightEqualityOldEdge edgeCount blockStart hbinary edge, false)) =
      (ports.map (fun edge => (edge, false))).filter
        (fun dart => dart.1.val ≠ blockStart ∧
          dart.1.val ≠ blockStart + 1) := by
  calc
    _ = ((rightEqualitySurvivingPorts edgeCount blockStart hbinary
          ports).map
        (rightEqualityOldEdge edgeCount blockStart hbinary)).map
          (fun edge => (edge, false)) := by simp [List.map_map]
    _ = (ports.filter (fun edge =>
          edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1)).map
          (fun edge => (edge, false)) := by
      rw [rightEqualitySurvivingPorts_oldEdge]
    _ = _ := by
      induction ports with
      | nil => rfl
      | cons edge rest ih =>
          by_cases hkeep : edge.val ≠ blockStart ∧
              edge.val ≠ blockStart + 1
          · simpa [hkeep] using congrArg (List.cons (edge, false)) ih
          · simpa [hkeep] using ih

set_option maxHeartbeats 300000 in
/-- The selected variable row of the literal self-erasure follows the
same cyclic successor as the physical contraction-then-loop-erasure
terminal, after the canonical two-edge renumbering. -/
theorem rightEqualitySelfErasurePrintedRotation_selectedLeft
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (vertex : Fin base.left.length)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hrightCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get vertex).ports)
    (rotation : Equiv.Perm (Dart base))
    (hrotation : RotationMatches base rotation) :
    let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary
      (base.left.get vertex)
    ∀ port : Fin new.ports.length,
      rightEqualitySelfErasurePrintedRotation base blockStart hbinary
          (rawPermutationSystem base rotation)
          (new.ports.get port, false) =
        (new.nextPort port, false) := by
  dsimp only
  let old := base.left.get vertex
  let new := rightEqualitySurvivingRow base.edgeCount blockStart hbinary old
  let first := rightEqualityFirstEdge base.edgeCount blockStart hbinary
  let second := rightEqualitySecondEdge base.edgeCount blockStart hbinary
  let a : Dart base := (first, false)
  let b : Dart base := (first, true)
  let c : Dart base := (second, true)
  let d : Dart base := (second, false)
  let E := rightEqualityTerminalDartEquiv
    base.edgeCount blockStart hbinary
  let f : Fin (base.edgeCount - 2) → Dart base :=
    fun edge =>
      (rightEqualityOldEdge base.edgeCount blockStart hbinary edge, false)
  let firstWord : List (Dart base) :=
    old.ports.map (fun edge => (edge, false))
  have hfiltered : new.ports.map f =
      firstWord.filter (fun dart => dart ≠ a ∧ dart ≠ d) := by
    have h := rightEqualitySurvivingPorts_oldFalseDarts
      base.edgeCount blockStart hbinary old.ports
    change new.ports.map f =
      (old.ports.map (fun edge => (edge, false))).filter
        (fun dart => dart ≠ a ∧ dart ≠ d)
    have hfilterEq :
        (old.ports.map (fun edge => (edge, false))).filter
          (fun dart => dart.1.val ≠ blockStart ∧
            dart.1.val ≠ blockStart + 1) =
        (old.ports.map (fun edge => (edge, false))).filter
          (fun dart => dart ≠ a ∧ dart ≠ d) := by
      apply List.filter_congr
      intro dart hdart
      obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hdart
      simp [a, d, first, second,
        rightEqualityFirstEdge, rightEqualitySecondEdge,
        Fin.ext_iff, Prod.mk.injEq]
    exact (show new.ports.map f =
      (old.ports.map (fun edge => (edge, false))).filter
        (fun dart => dart.1.val ≠ blockStart ∧
          dart.1.val ≠ blockStart + 1) from h).trans hfilterEq
  have holdSideN : (sidePorts base.left).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hleftCount edge)
  have holdRowsN : (base.left.map Row.ports).flatten.Nodup := by
    simpa only [sidePorts, List.flatMap_def] using holdSideN
  have holdN : old.ports.Nodup :=
    (List.nodup_flatten.mp holdRowsN).1 old.ports
      (List.mem_map_of_mem (List.get_mem base.left vertex))
  have hnewMap : new.ports.map
      (rightEqualityOldEdge base.edgeCount blockStart hbinary) =
        old.ports.filter (fun edge =>
          edge.val ≠ blockStart ∧ edge.val ≠ blockStart + 1) := by
    exact rightEqualitySurvivingPorts_oldEdge
      base.edgeCount blockStart hbinary old.ports
  have hnewN : new.ports.Nodup := by
    apply List.Nodup.of_map
      (rightEqualityOldEdge base.edgeCount blockStart hbinary)
    rw [hnewMap]
    exact holdN.filter _
  have hf : Function.Injective f := by
    intro x y h
    have hold : rightEqualityOldEdge base.edgeCount blockStart hbinary x =
        rightEqualityOldEdge base.edgeCount blockStart hbinary y :=
      congrArg Prod.fst h
    apply (rightEqualitySurvivorEdgeEquiv base.edgeCount
      blockStart hbinary).injective
    exact Subtype.ext hold
  have huniq := rotationMatches_unique base hleftCount hrightCount
    rotation hrotation
  have hcanon := rightEqualityRawDartRows_eq_canonicalRotation
    base hleftCount hrightCount
  have hrotEq : rotation =
      contourRowsRotation (rightEqualityRawDartRows base) :=
    huniq.trans hcanon.symm
  obtain ⟨left, other, hcut, hmem, hrot, hnodup⟩ :=
    rightEquality_rawSelfContour_headCut base blockStart hbinary
      selected vertex hleftCount hrightCount hselected hfirst hsecond
  have hfirstSecond : first ≠ second :=
    rightEqualityFirstSecondEdge_ne base.edgeCount blockStart hbinary
  have hab : a ≠ b := by simp [a, b]
  have hc : c ≠ a ∧ c ≠ b := by
    constructor
    · intro h
      exact hfirstSecond (congrArg Prod.fst h).symm
    · intro h
      exact hfirstSecond (congrArg Prod.fst h).symm
  have hd : d ≠ a ∧ d ≠ b := by
    constructor
    · intro h
      exact hfirstSecond (congrArg Prod.fst h).symm
    · intro h
      exact hfirstSecond (congrArg Prod.fst h).symm
  have hcd : d ≠ c := by simp [d, c]
  intro port
  let edge := new.ports.get port
  let point := E (edge, false)
  have hpointOld : point.val.val = f edge := by
    exact rightEqualityTerminalDartEquiv_oldVal
      base.edgeCount blockStart hbinary (edge, false)
  have hwordMem : f edge ∈ firstWord := by
    have hmem' : f edge ∈ new.ports.map f :=
      List.mem_map_of_mem (List.get_mem new.ports port)
    rw [hfiltered] at hmem'
    exact (List.mem_filter.mp hmem').1
  have hpointMem : point.val.val ∈ firstWord := by
    rw [hpointOld]
    exact hwordMem
  have hselectedStep := rightEquality_selfContour_selectedStep
    a b c d left other firstWord hab hc hd hcd hmem
      hnodup hcut point hpointMem
  have hphysicalOld :
      ((((rawPermutationSystem base rotation).contractNonloopEdge
        (first, false) (first, true) (by simp)).erasePairedEdge
        (rightEqualitySecondFalseSurvivor base.edgeCount blockStart hbinary)
        (rightEqualitySecondTrueSurvivor base.edgeCount blockStart hbinary)
        (by
          intro h
          have hv := congrArg (fun q : PairSurvivor
            (first, false) (first, true) => q.val.2) h
          cases hv)).left point).val.val =
        (firstWord.filter (fun x => x ≠ a ∧ x ≠ d)).formPerm
          point.val.val := by
    rw [hrotEq, hrot]
    convert hselectedStep using 1
    simp [rawPermutationSystem, PermutationSystem.contractNonloopEdge,
      PermutationSystem.erasePairedEdge, contractNonloopRotation,
      rightEqualitySecondFalseSurvivor,
      rightEqualitySecondTrueSurvivor, first, second,
      a, b, c, d]
    rfl
  have hform : new.ports.formPerm edge = new.nextPort port := by
    simpa [edge, Row.nextPort, List.get_eq_getElem] using
      (List.formPerm_apply_getElem new.ports hnewN port.val port.isLt)
  have hmapStep := PlanarHom.ListRotationErasure.formPerm_map_apply
    f hf new.ports edge
  have htargetStep :
      (firstWord.filter (fun x => x ≠ a ∧ x ≠ d)).formPerm (f edge) =
        f (new.nextPort port) := by
    rw [← hfiltered, hmapStep, hform]
  apply E.injective
  unfold rightEqualitySelfErasurePrintedRotation
  rw [rightEqualityTransportPerm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [hphysicalOld, hpointOld, htargetStep]
  exact (rightEqualityTerminalDartEquiv_oldVal
    base.edgeCount blockStart hbinary
      (new.nextPort port, false)).symm

end SymPlGH.Bridge
