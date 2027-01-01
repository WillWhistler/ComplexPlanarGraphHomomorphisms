module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeBlockAnchor

/-!
# Whole-block geometry of Cai–Fu's common partition

For three geometrically compatible primitive partitions, every
common block with at least two physical ports is already a whole
block of one source partition. The quotient formulation below gives
the unique fine block needed by exact factor regrouping.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- One fine block occupies an entire coarse block, with no other
fine block mapping into it. -/
def CaiFuWholeFineBlock
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (block : Quotient coarse) : Prop :=
  ∃ wholeBlock : Quotient fine,
    caiFuPartitionQuotientMap fine coarse hcontains
      wholeBlock = block ∧
    ∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse hcontains
        fineBlock = block →
      fineBlock = wholeBlock

/-- Equality of the coarse and fine classes at an anchor produces
one unique whole fine block in that coarse block. -/
theorem caiFuWholeFineBlock_of_class_eq
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (block : Quotient coarse)
    (anchor : Port)
    (hanchor : Quotient.mk coarse anchor = block)
    (hclass : ∀ port : Port,
      coarse.r anchor port ↔ fine.r anchor port) :
    CaiFuWholeFineBlock fine coarse hcontains block := by
  refine ⟨Quotient.mk fine anchor, hanchor, ?_⟩
  intro fineBlock hblock
  induction fineBlock using Quotient.inductionOn with
  | _ port =>
      apply Quotient.sound
      apply fine.iseqv.symm
      apply (hclass port).mp
      apply Quotient.exact
      exact hanchor.trans hblock.symm

/-- A non-singleton common block of three pairwise geometrically
compatible partitions is a whole block of at least one source
partition. -/
theorem caiFuCommonThree_nontrivialBlock_hasWholeSource
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    (block : Quotient
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird))
    (hports : ∃ (anchor witness : caiFuPartitionPorts
        (caiFuCommonThreePrimitivePartitions
          first second third hfirstSecond hfirstThird
            hsecondThird) block),
      anchor ≠ witness) :
    CaiFuWholeFineBlock first
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird)
      (caiFuCommonThreePrimitivePartitions_containsFirst
        first second third hfirstSecond hfirstThird
          hsecondThird) block ∨
    CaiFuWholeFineBlock second
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird)
      (caiFuCommonThreePrimitivePartitions_containsSecond
        first second third hfirstSecond hfirstThird
          hsecondThird) block ∨
    CaiFuWholeFineBlock third
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird)
      (caiFuCommonThreePrimitivePartitions_containsThird
        first second third hfirstSecond hfirstThird
          hsecondThird) block := by
  obtain ⟨anchor, witness, hdistinct⟩ := hports
  have hneq : anchor.val ≠ witness.val := by
    intro hsame
    exact hdistinct (Subtype.ext hsame)
  have hcommon :
      (caiFuCommonThreePrimitivePartitions
        first second third hfirstSecond hfirstThird
          hsecondThird).r anchor.val witness.val := by
    apply Quotient.exact
    exact anchor.property.trans witness.property.symm
  rcases caiFuCommonThree_nontrivialClass_fromSource
      first second third hfirstSecond hfirstThird
        hsecondThird hneq hcommon with
    hfirstClass | hsecondClass | hthirdClass
  · exact Or.inl <|
      caiFuWholeFineBlock_of_class_eq
        first _
        (caiFuCommonThreePrimitivePartitions_containsFirst
          first second third hfirstSecond hfirstThird
            hsecondThird)
        block anchor.val anchor.property hfirstClass
  · exact Or.inr <| Or.inl <|
      caiFuWholeFineBlock_of_class_eq
        second _
        (caiFuCommonThreePrimitivePartitions_containsSecond
          first second third hfirstSecond hfirstThird
            hsecondThird)
        block anchor.val anchor.property hsecondClass
  · exact Or.inr <| Or.inr <|
      caiFuWholeFineBlock_of_class_eq
        third _
        (caiFuCommonThreePrimitivePartitions_containsThird
          first second third hfirstSecond hfirstThird
            hsecondThird)
        block anchor.val anchor.property hthirdClass

/-- A common block with only one physical port has only two Boolean
assignments, so every factor on it automatically has two-point
support. -/
theorem caiFuSingletonPartitionBlock_assignments_two
    {Port : Type} (partition : Setoid Port)
    (block : Quotient partition)
    (hsingle : ¬ ∃ (first second : caiFuPartitionPorts
        partition block), first ≠ second) :
    ∃ alpha beta : caiFuPartitionPorts
        partition block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      ∀ bits : caiFuPartitionPorts
        partition block → Fin 2,
        bits = alpha ∨ bits = beta := by
  induction block using Quotient.inductionOn with
  | _ anchor =>
      let pivot : caiFuPartitionPorts partition
          (Quotient.mk partition anchor) := ⟨anchor, rfl⟩
      refine ⟨(fun _ => 0), (fun _ => 1),
        (by intro _; exact (by decide : (0 : Fin 2) ≠ 1)), ?_⟩
      intro bits
      have hstate : bits pivot = 0 ∨ bits pivot = 1 := by
        omega
      rcases hstate with hzero | hone
      · left
        funext port
        have hsame : port = pivot := by
          by_contra hneq
          exact hsingle ⟨port, pivot, hneq⟩
        simpa [hsame] using hzero
      · right
        funext port
        have hsame : port = pivot := by
          by_contra hneq
          exact hsingle ⟨port, pivot, hneq⟩
        simpa [hsame] using hone

/-- A whole fine block with two coarse ports has two fine ports.
Its two-point primitive factor therefore anchors the grouped factor. -/
theorem caiFuWholeFineBlock_anchor_of_nontrivial
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (block : Quotient coarse)
    (hwhole : CaiFuWholeFineBlock
      fine coarse hcontains block)
    (hports : ∃ (first second : caiFuPartitionPorts
        coarse block), first ≠ second)
    (hprimitive : ∀ fineBlock : Quotient fine,
      (∃ (first second : caiFuPartitionPorts
          fine fineBlock), first ≠ second) →
      CaiFuTwoPointAnchor (factor fineBlock)) :
    CaiFuTwoPointAnchor
      (caiFuGroupedPartitionFactor fine coarse hcontains
        factor block) := by
  obtain ⟨wholeBlock, hmap, hunique⟩ := hwhole
  let equiv := caiFuWholeFinePortEquiv fine coarse hcontains
    block wholeBlock hmap hunique
  have hsourcePorts : ∃ (first second :
      caiFuPartitionPorts fine wholeBlock),
      first ≠ second := by
    obtain ⟨first, second, hdistinct⟩ := hports
    refine ⟨equiv.symm first, equiv.symm second, ?_⟩
    intro hsame
    apply hdistinct
    have hvalue := congrArg equiv hsame
    simpa using hvalue
  exact caiFuGroupedPartitionFactor_twoPointAnchor_of_wholeBlock
    fine coarse hcontains factor block wholeBlock
      hmap hunique (hprimitive wholeBlock hsourcePorts)

/-- A non-singleton whole source factor with antipodal support gives
an antipodal anchor after regrouping. -/
theorem caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (block : Quotient coarse)
    (hwhole : CaiFuWholeFineBlock
      fine coarse hcontains block)
    (hports : ∃ (first second : caiFuPartitionPorts
        coarse block), first ≠ second)
    (hprimitive : ∀ fineBlock : Quotient fine,
      (∃ (first second : caiFuPartitionPorts
          fine fineBlock), first ≠ second) →
      CaiFuAntipodalTwoPointAnchor (factor fineBlock)) :
    CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor fine coarse hcontains
        factor block) := by
  obtain ⟨wholeBlock, hmap, hunique⟩ := hwhole
  let equiv := caiFuWholeFinePortEquiv fine coarse hcontains
    block wholeBlock hmap hunique
  have hsourcePorts : ∃ (first second :
      caiFuPartitionPorts fine wholeBlock),
      first ≠ second := by
    obtain ⟨first, second, hdistinct⟩ := hports
    refine ⟨equiv.symm first, equiv.symm second, ?_⟩
    intro hsame
    apply hdistinct
    have hvalue := congrArg equiv hsame
    simpa using hvalue
  exact caiFuGroupedPartitionFactor_antipodalAnchor_of_wholeBlock
    fine coarse hcontains factor block wholeBlock
      hmap hunique (hprimitive wholeBlock hsourcePorts)

end SymPlGH.Bridge
