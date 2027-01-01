module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDisjointPairSupport

/-!
# Shared primitive blocks after deleting one port

The same-block branch of Cai–Fu Theorem 3.5 removes a third port
from two primitive blocks with the same physical support. Restricting
both partitions preserves their compatible geometry and the equality
of those two blocks. Consequently the selected common quotient block
remains a whole block on both sides.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Restriction to the surviving ports preserves compatible
primitive partition geometry. -/
theorem cai_fu_restricted_partitions_compatible
    {Port : Type}
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second)
    (removed : Port) :
    CaiFuPrimitivePartitionsCompatible
      (caiFuRestrictedPartition first removed)
      (caiFuRestrictedPartition second removed) := by
  intro anchor firstWitness secondWitness
    hfirstDistinct hsecondDistinct
    hfirstRel hsecondRel port
  have hfirstValue : anchor.val ≠ firstWitness.val := by
    intro h
    exact hfirstDistinct (Subtype.ext h)
  have hsecondValue : anchor.val ≠ secondWitness.val := by
    intro h
    exact hsecondDistinct (Subtype.ext h)
  exact hgeometry anchor.val firstWitness.val
    secondWitness.val hfirstValue hsecondValue
    hfirstRel hsecondRel port.val

/-- If both original partitions have the same block through the
deleted port, they still have the same block through every retained
port of that block. -/
theorem caiFuRestrictedPartitions_sameClass
    {Port : Type}
    (first second : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : first.r survivor removed)
    (hclass : ∀ port : Port,
      first.r removed port ↔ second.r removed port) :
    ∀ port : {port : Port // port ≠ removed},
      (caiFuRestrictedPartition first removed).r
          ⟨survivor, hsurvivor⟩ port ↔
        (caiFuRestrictedPartition second removed).r
          ⟨survivor, hsurvivor⟩ port := by
  have hsecondRelated : second.r survivor removed :=
    second.iseqv.symm
      ((hclass survivor).mp
        (first.iseqv.symm hrelated))
  intro port
  constructor
  · intro hfirst
    exact second.iseqv.trans hsecondRelated
      ((hclass port.val).mp
        (first.iseqv.trans
          (first.iseqv.symm hrelated) hfirst))
  · intro hsecond
    exact first.iseqv.trans hrelated
      ((hclass port.val).mpr
        (second.iseqv.trans
          (second.iseqv.symm hsecondRelated) hsecond))

/-- Two coincident primitive blocks have canonically equivalent
local port types, with identical underlying physical ports. -/
def caiFuSameClassPortEquiv
    {Port : Type}
    (first second : Setoid Port)
    (anchor : Port)
    (hclass : ∀ port : Port,
      first.r anchor port ↔ second.r anchor port) :
    caiFuPartitionPorts first
        (Quotient.mk first anchor) ≃
      caiFuPartitionPorts second
        (Quotient.mk second anchor) where
  toFun port := ⟨port.val, by
    apply Quotient.sound
    apply second.iseqv.symm
    apply (hclass port.val).mp
    exact Quotient.exact port.property.symm⟩
  invFun port := ⟨port.val, by
    apply Quotient.sound
    apply first.iseqv.symm
    apply (hclass port.val).mpr
    exact Quotient.exact port.property.symm⟩
  left_inv port := Subtype.ext rfl
  right_inv port := Subtype.ext rfl

/-- The same-class port equivalence keeps the underlying port. -/
@[simp] theorem caiFuSameClassPortEquiv_val
    {Port : Type}
    (first second : Setoid Port)
    (anchor : Port)
    (hclass : ∀ port : Port,
      first.r anchor port ↔ second.r anchor port)
    (port : caiFuPartitionPorts first
      (Quotient.mk first anchor)) :
    (caiFuSameClassPortEquiv first second anchor
      hclass port).val = port.val := rfl

/-- The inverse of the same-class port equivalence keeps the underlying port. -/
@[simp] theorem caiFuSameClassPortEquiv_symm_val
    {Port : Type}
    (first second : Setoid Port)
    (anchor : Port)
    (hclass : ∀ port : Port,
      first.r anchor port ↔ second.r anchor port)
    (port : caiFuPartitionPorts second
      (Quotient.mk second anchor)) :
    ((caiFuSameClassPortEquiv first second anchor
      hclass).symm port).val = port.val := by
  have h := congrArg Subtype.val
    ((caiFuSameClassPortEquiv first second anchor
      hclass).apply_symm_apply port)
  simpa only [caiFuSameClassPortEquiv_val] using h

/-- The physical-port equivalence between the two selected blocks
continues to hold after deleting their common port. -/
def caiFuDeletedSameClassPortEquiv
    {Port : Type}
    (first second : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : first.r survivor removed)
    (hclass : ∀ port : Port,
      first.r removed port ↔ second.r removed port) :
    caiFuPartitionPorts
        (caiFuRestrictedPartition first removed)
        (Quotient.mk
          (caiFuRestrictedPartition first removed)
          ⟨survivor, hsurvivor⟩) ≃
      caiFuPartitionPorts
        (caiFuRestrictedPartition second removed)
        (Quotient.mk
          (caiFuRestrictedPartition second removed)
          ⟨survivor, hsurvivor⟩) :=
  caiFuSameClassPortEquiv
    (caiFuRestrictedPartition first removed)
    (caiFuRestrictedPartition second removed)
    ⟨survivor, hsurvivor⟩
    (caiFuRestrictedPartitions_sameClass
      first second removed survivor hsurvivor
      hrelated hclass)

/-- The same-class port equivalence after a deletion keeps the underlying port. -/
@[simp] theorem caiFuDeletedSameClassPortEquiv_val
    {Port : Type}
    (first second : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : first.r survivor removed)
    (hclass : ∀ port : Port,
      first.r removed port ↔ second.r removed port)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition first removed)
      (Quotient.mk
        (caiFuRestrictedPartition first removed)
        ⟨survivor, hsurvivor⟩)) :
    (caiFuDeletedSameClassPortEquiv first second
      removed survivor hsurvivor hrelated hclass
      port).val = port.val := rfl

/-- The inverse of the same-class port equivalence after deleting `removed` leaves the underlying
    port unchanged. -/
@[simp] theorem caiFuDeletedSameClassPortEquiv_symm_val
    {Port : Type}
    (first second : Setoid Port)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : first.r survivor removed)
    (hclass : ∀ port : Port,
      first.r removed port ↔ second.r removed port)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition second removed)
      (Quotient.mk
        (caiFuRestrictedPartition second removed)
        ⟨survivor, hsurvivor⟩)) :
    ((caiFuDeletedSameClassPortEquiv first second
      removed survivor hsurvivor hrelated hclass).symm
        port).val = port.val := by
  have h := congrArg Subtype.val
    ((caiFuDeletedSameClassPortEquiv first second
      removed survivor hsurvivor hrelated hclass
      ).apply_symm_apply port)
  simpa only [caiFuDeletedSameClassPortEquiv_val]
    using h

end SymPlGH.Bridge
