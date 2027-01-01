module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctUnchangedLeft
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctLeftCoverage

/-!
# Duplicate-free fused variable row

The count-one incidence law makes every printed variable row
duplicate-free, including the two-tail row produced by equality fusion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation

/-- A duplicate-free physical row whose mapped darts follow a cyclic
word also follows the corresponding ordered row successor. -/
theorem rightEquality_joinedPortWord_matches
    {edgeCount : ℕ} (row : Row edgeCount)
    (rotation : Equiv.Perm (Fin edgeCount × Bool))
    (hrowN : row.ports.Nodup)
    (hword : ∀ x ∈ row.ports.map (fun edge => (edge, false)),
      rotation x =
        (row.ports.map (fun edge => (edge, false))).formPerm x)
    (port : Fin row.ports.length) :
    rotation (row.ports.get port, false) =
      (row.nextPort port, false) := by
  let f : Fin edgeCount → Fin edgeCount × Bool :=
    fun edge => (edge, false)
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.fst h
  have hmem : f (row.ports.get port) ∈ row.ports.map f :=
    List.mem_map_of_mem (List.get_mem row.ports port)
  have hstep := hword (f (row.ports.get port)) hmem
  have hform : row.ports.formPerm (row.ports.get port) =
      row.nextPort port := by
    simpa [Row.nextPort, List.get_eq_getElem] using
      (List.formPerm_apply_getElem row.ports hrowN port.val port.isLt)
  have hmap := PlanarHom.ListRotationErasure.formPerm_map_apply
    f hf row.ports (row.ports.get port)
  change _ = (row.ports.map f).formPerm _ at hstep
  rw [hmap] at hstep
  simpa only [hform, f] using hstep

/-- Name the literal survivor port list of the fused first variable. -/
def rightEqualityJoinedPorts
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (first second : Fin base.left.length) :
    List (Fin (base.edgeCount - 2)) :=
  rightEqualityCutAfterPort base.edgeCount blockStart hbinary
      (base.left.get first).ports
      (rightEqualityFirstEdge base.edgeCount blockStart hbinary) ++
    rightEqualityCutAfterPort base.edgeCount blockStart hbinary
      (base.left.get second).ports
      (rightEqualitySecondEdge base.edgeCount blockStart hbinary)

/-- For a right equality with two distinct left ends, the printed rotation acts on the left darts
    of the joined ports as the cyclic permutation of the joined port word. -/
theorem rightEqualityTwoNonloopPrintedRotation_joinedWord
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (hrightCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (hselected : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1])
    (hfirst : rightEqualityFirstEdge base.edgeCount blockStart hbinary ∈
      (base.left.get first).ports)
    (hsecond : rightEqualitySecondEdge base.edgeCount blockStart hbinary ∈
      (base.left.get second).ports) :
    ∀ x ∈ (rightEqualityJoinedPorts base blockStart hbinary
        first second).map (fun edge => (edge, false)),
      rightEqualityTwoNonloopPrintedRotation base blockStart hbinary
          (rawPermutationSystem base
            (contourRowsRotation (rightEqualityRawDartRows base))) x =
        ((rightEqualityJoinedPorts base blockStart hbinary
          first second).map (fun edge => (edge, false))).formPerm x := by
  exact rightEqualityTwoNonloopPrintedRotation_joinedStep
    base blockStart hbinary selected first second hne
    hleftCount hrightCount hselected hfirst hsecond

/-- Every left row of the splice code has distinct ports. -/
theorem rightEqualityPhysicalSpliceCode_leftRow_nodup
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    ∀ row ∈ (rightEqualityPhysicalSpliceCode base blockStart hbinary
      selected first second).left, row.ports.Nodup := by
  let target := rightEqualityPhysicalSpliceCode base blockStart hbinary
    selected first second
  have htargetCount : ∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1 :=
    rightEqualityPhysicalSpliceCode_leftIncidence
      base blockStart hbinary selected first second hne hleftCount
  have htargetN : (sidePorts target.left).Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => htargetCount edge)
  have hrowsN : (target.left.map Row.ports).flatten.Nodup := by
    simpa only [sidePorts, List.flatMap_def] using htargetN
  intro row hrow
  exact (List.nodup_flatten.mp hrowsN).1 row.ports
    (List.mem_map_of_mem hrow)

/-- The actual joined first-row port word is duplicate-free, even
when one or both cut tails are empty. -/
theorem rightEqualityJoinedPorts_nodup
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (hleftCount : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1) :
    (rightEqualityCutAfterPort base.edgeCount blockStart hbinary
        (base.left.get first).ports
        (rightEqualityFirstEdge base.edgeCount blockStart hbinary) ++
      rightEqualityCutAfterPort base.edgeCount blockStart hbinary
        (base.left.get second).ports
        (rightEqualitySecondEdge base.edgeCount blockStart hbinary)).Nodup := by
  let target := rightEqualityPhysicalSpliceCode base blockStart hbinary
    selected first second
  let firstRow : Fin target.left.length :=
    ⟨first.val, by
      change first.val <
        (rightEqualityPhysicalSpliceCode base blockStart hbinary
          selected first second).left.length
      rw [rightEqualityPhysicalSpliceCode_left_length]
      exact first.isLt⟩
  have hn := rightEqualityPhysicalSpliceCode_leftRow_nodup
    base blockStart hbinary selected first second hne hleftCount
    (target.left.get firstRow) (List.get_mem target.left firstRow)
  have hports := rightEqualityPhysicalSpliceCode_firstRow_ports
    base blockStart hbinary selected first second
  change (target.left[first.val]?).map Row.ports = some _ at hports
  rw [List.getElem?_eq_getElem firstRow.isLt] at hports
  exact (Option.some.inj hports) ▸ hn

end SymPlGH.Bridge
