module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDeletePortNonzero
/-!
# Incompatible primitive partition geometry under port deletion

In Cai–Fu Theorem 3.5's first incompatible-type branch, the two
primitive partitions have overlapping but unequal nontrivial
blocks. A finite set of witness ports certifies the incompatibility.
Deleting any other port retains that certificate exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- A four-port witness for incompatible primitive partition
geometry persists if the deleted port is outside that witness. -/
theorem caiFuRestrictedPartitions_notCompatible_of_witness
    {Port : Type}
    (first second : Setoid Port)
    (anchor firstWitness secondWitness testPort removed : Port)
    (hfirstDistinct : anchor ≠ firstWitness)
    (hsecondDistinct : anchor ≠ secondWitness)
    (hfirstRel : first.r anchor firstWitness)
    (hsecondRel : second.r anchor secondWitness)
    (htest : ¬ (first.r anchor testPort ↔
      second.r anchor testPort))
    (hanchorRemoved : anchor ≠ removed)
    (hfirstRemoved : firstWitness ≠ removed)
    (hsecondRemoved : secondWitness ≠ removed)
    (htestRemoved : testPort ≠ removed) :
    ¬ CaiFuPrimitivePartitionsCompatible
      (caiFuRestrictedPartition first removed)
      (caiFuRestrictedPartition second removed) := by
  intro hgeometry
  have hfirstSubtype :
      (⟨anchor, hanchorRemoved⟩ :
        {port : Port // port ≠ removed}) ≠
      ⟨firstWitness, hfirstRemoved⟩ := by
    intro h
    exact hfirstDistinct (congrArg Subtype.val h)
  have hsecondSubtype :
      (⟨anchor, hanchorRemoved⟩ :
        {port : Port // port ≠ removed}) ≠
      ⟨secondWitness, hsecondRemoved⟩ := by
    intro h
    exact hsecondDistinct (congrArg Subtype.val h)
  exact htest
    (hgeometry ⟨anchor, hanchorRemoved⟩
      ⟨firstWitness, hfirstRemoved⟩
      ⟨secondWitness, hsecondRemoved⟩
      hfirstSubtype hsecondSubtype
      hfirstRel hsecondRel
      ⟨testPort, htestRemoved⟩)

/-- For nonzero contracted signatures with the expected restricted
primitive partitions, a surviving four-port geometry witness
already rules out compatible type. The remaining analytic step in
Cai–Fu's induction is to choose a unary weight that makes both
contracted tables nonzero and gives these presentations when the
deleted position is a singleton primitive factor. -/
theorem caiFuRestrictedGeometry_notCompatibleType
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (anchor firstWitness secondWitness testPort removed : Port)
    (hfirstDistinct : anchor ≠ firstWitness)
    (hsecondDistinct : anchor ≠ secondWitness)
    (hfirstRel : first.r anchor firstWitness)
    (hsecondRel : second.r anchor secondWitness)
    (htest : ¬ (first.r anchor testPort ↔
      second.r anchor testPort))
    (hanchorRemoved : anchor ≠ removed)
    (hfirstRemoved : firstWitness ≠ removed)
    (hsecondRemoved : secondWitness ≠ removed)
    (htestRemoved : testPort ≠ removed)
    (firstTable secondTable :
      ({port : Port // port ≠ removed} → Fin 2) → K)
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstPartition : firstP.partition =
      caiFuRestrictedPartition first removed)
    (hsecondPartition : secondP.partition =
      caiFuRestrictedPartition second removed)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0) :
    ¬ CaiFuCompatibleType firstTable secondTable := by
  intro hcompatible
  obtain ⟨hgeometry, _⟩ :=
    CaiFuCompatibleType.on_presentations
      firstTable secondTable hfirstNonzero hsecondNonzero
      hcompatible firstP secondP
  have hbad :=
    caiFuRestrictedPartitions_notCompatible_of_witness
      first second anchor firstWitness secondWitness
      testPort removed hfirstDistinct hsecondDistinct
      hfirstRel hsecondRel htest hanchorRemoved
      hfirstRemoved hsecondRemoved htestRemoved
  apply hbad
  simpa only [hfirstPartition, hsecondPartition]
    using hgeometry

end SymPlGH.Bridge
