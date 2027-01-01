module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUnaryAnchorValues

/-!
# A full unary refutes whole versus discrete primitive type

On a common block with at least two ports, one antipodal whole factor
has support on two opposite assignments. A product of singleton
factors with one full unary has two nonzero assignments that differ at
only that port, contradicting the shared support pair.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A full unary on one discrete block creates a one-bit flip that
the opposite whole antipodal block cannot support. -/
theorem caiFuWholeDiscreteFullUnary_notCompatible
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hwhole : ∀ a b : Port,
      firstP.partition.r a b)
    (hdiscrete : ∀ a b : Port,
      secondP.partition.r a b → a = b)
    (pivot other : Port) (hdistinct : pivot ≠ other)
    (hfull : ∀ state : Fin 2,
      secondP.factor
        (Quotient.mk secondP.partition pivot)
        (fun _ => state) ≠ 0) :
    ¬ CaiFuCompatibleType firstTable secondTable := by
  classical
  intro hcompatible
  obtain ⟨hgeometry, htype⟩ :=
    CaiFuCompatibleType.on_presentations
      firstTable secondTable hfirstNonzero hsecondNonzero
      hcompatible firstP secondP
  let common := caiFuCommonTwoPrimitivePartitions
    firstP.partition secondP.partition hgeometry
  let firstContains : ∀ {a b : Port},
      firstP.partition.r a b → common.r a b :=
    fun {_ _} h => caiFuCommonTwo_containsFirst
      firstP.partition secondP.partition hgeometry h
  let secondContains : ∀ {a b : Port},
      secondP.partition.r a b → common.r a b :=
    fun {_ _} h => caiFuCommonTwo_containsSecond
      firstP.partition secondP.partition hgeometry h
  let block : Quotient common := Quotient.mk common pivot
  have hcommonWhole : ∀ a b : Port,
      common.r a b := fun a b => firstContains (hwhole a b)
  have hfirstClass : ∀ port : Port,
      common.r pivot port ↔
        firstP.partition.r pivot port := by
    intro port
    exact ⟨fun _ => hwhole pivot port,
      fun h => firstContains h⟩
  obtain ⟨wholeBlock, hmap, hunique⟩ :=
    caiFuWholeFineBlock_of_class_eq
      firstP.partition common firstContains
      block pivot rfl hfirstClass
  have hblockEq : wholeBlock =
      Quotient.mk firstP.partition pivot :=
    (hunique _ rfl).symm
  have hports : ∃ first second :
      caiFuPartitionPorts firstP.partition
        (Quotient.mk firstP.partition pivot),
      first ≠ second := by
    refine ⟨⟨pivot, rfl⟩,
      ⟨other, Quotient.sound (hwhole other pivot)⟩, ?_⟩
    intro heq
    exact hdistinct (congrArg Subtype.val heq)
  have hfirstAnchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor firstP.partition
        common firstContains firstP.factor block) := by
    exact caiFuGroupedPartitionFactor_antipodalAnchor_of_wholeBlock
      firstP.partition common firstContains firstP.factor
      block wholeBlock hmap hunique
      (by rw [hblockEq]; exact firstP.nontrivial_anchor _ hports)
  obtain ⟨gamma, hgamma⟩ :=
    secondP.groupedFactor_nonzero
      common secondContains hsecondNonzero block
  let pivotLocal : caiFuPartitionPorts common block :=
    ⟨pivot, rfl⟩
  let otherLocal : caiFuPartitionPorts common block :=
    ⟨other, Quotient.sound (hcommonWhole other pivot)⟩
  have hlocalDiscrete : ∀ a b : Port,
      Quotient.mk common a = block →
      secondP.partition.r a b → a = b := by
    intro a b _ hrel
    exact hdiscrete a b hrel
  let unary : caiFuPartitionPorts common block →
      Fin 2 → K := fun port state =>
    secondP.factor
      (Quotient.mk secondP.partition port.val)
      (fun _ => state)
  have hproduct :
      caiFuSingletonFactorProduct unary gamma ≠ 0 := by
    rw [caiFuGroupedPartitionFactor_eq_singletonProduct
      secondP.partition common secondContains secondP.factor
      block hlocalDiscrete gamma] at hgamma
    exact hgamma
  have hpivot : ∀ state : Fin 2,
      unary pivotLocal state ≠ 0 := hfull
  letI : DecidableEq (caiFuPartitionPorts common block) :=
    Classical.decEq _
  let replacement : Fin 2 :=
    if gamma pivotLocal = 0 then 1 else 0
  let delta : caiFuPartitionPorts common block → Fin 2 :=
    Function.update gamma pivotLocal replacement
  have hdelta :
      caiFuGroupedPartitionFactor secondP.partition
        common secondContains secondP.factor block delta ≠ 0 := by
    rw [caiFuGroupedPartitionFactor_eq_singletonProduct
      secondP.partition common secondContains secondP.factor
      block hlocalDiscrete delta]
    change caiFuSingletonFactorProduct unary delta ≠ 0
    simpa only [delta] using
      (caiFuSingletonFactorProduct_replace_nonzero
        unary gamma hproduct pivotLocal hpivot replacement)
  have hdifferent : gamma pivotLocal ≠ delta pivotLocal := by
    change gamma pivotLocal ≠
      Function.update gamma pivotLocal replacement pivotLocal
    simp only [Function.update_self]
    dsimp [replacement]
    split <;> omega
  have hsame : gamma otherLocal = delta otherLocal := by
    change gamma otherLocal =
      Function.update gamma pivotLocal replacement otherLocal
    have hneq : otherLocal ≠ pivotLocal := by
      intro heq
      exact hdistinct (congrArg Subtype.val heq).symm
    simp [Function.update, hneq]
  have hpair :=
    caiFuPrimitiveFactorPairCompatible_groupedSupport
      firstP.partition secondP.partition hgeometry
      firstP.factor secondP.factor htype block
  exact (caiFuPairSupport_false_of_oneBitFlip
    (caiFuGroupedPartitionFactor firstP.partition
      common firstContains firstP.factor block)
    (caiFuGroupedPartitionFactor secondP.partition
      common secondContains secondP.factor block)
    hfirstAnchor gamma delta hgamma hdelta
    pivotLocal otherLocal hdifferent hsame) hpair

end SymPlGH.Bridge
