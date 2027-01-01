module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreePortPairGeometry

/-!
# The three-tail-port geometry shrink

At the smallest high-arity boundary, a geometry mismatch contracts
to a whole antipodal block opposite a product of two singleton
factors. The selected singleton inherits both nonzero values from
its old two-port primitive block, so the contracted types remain
incompatible at a weight chosen from any three distinct candidates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- The oriented three-port geometry mismatch has a good weight
whose contracted whole and discrete primitive tables cannot have
compatible type. -/
theorem caiFuThreePortPairShrink_oriented
    {K Port : Type} [Field K] [Fintype Port]
    {wholeTable discreteTable : (Port → Fin 2) → K}
    (wholeP : CaiFuPrimitivePresentation wholeTable)
    (discreteP : CaiFuPrimitivePresentation discreteTable)
    (hwholeNonzero : ∃ bits, wholeTable bits ≠ 0)
    (hdiscreteNonzero : ∃ bits, discreteTable bits ≠ 0)
    (hcard : Fintype.card Port = 3)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hwhole : ∀ a b : {port : Port // port ≠ removed},
      (caiFuRestrictedPartition wholeP.partition removed).r
        a b)
    (hdiscrete : ∀ a b : {port : Port // port ≠ removed},
      (caiFuRestrictedPartition discreteP.partition removed).r
        a b → a = b)
    (hrelated : discreteP.partition.r survivor removed)
    (hclass : ∀ port : Port,
      discreteP.partition.r removed port →
        port = removed ∨ port = survivor)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      (∃ bits, caiFuDeletePortUnary wholeTable removed
        weight bits ≠ 0) ∧
      (∃ bits, caiFuDeletePortUnary discreteTable removed
        weight bits ≠ 0) ∧
      ¬ CaiFuCompatibleType
        (caiFuDeletePortUnary wholeTable removed weight)
        (caiFuDeletePortUnary discreteTable removed weight) := by
  classical
  obtain ⟨weight, hchoice, hwholeGood, hdiscreteGood⟩ :=
    caiFuUnaryWeightValue_choose_three_for_two
      (wholeP.goodWeightUnary removed)
      (discreteP.goodWeightUnary removed)
      (wholeP.goodWeightUnary_nonzero
        removed hwholeNonzero)
      (discreteP.goodWeightUnary_nonzero
        removed hdiscreteNonzero)
      first second third hfirstSecond hfirstThird
      hsecondThird
  have hnontrivial : ¬ ∀ port : Port,
      discreteP.partition.r removed port →
        port = removed := by
    intro hsingleton
    exact hsurvivor
      (hsingleton survivor
        (discreteP.partition.iseqv.symm hrelated))
  have hweight : weight ≠ 0 := by
    rw [discreteP.goodWeightUnary_of_nontrivial
      removed hnontrivial] at hdiscreteGood
    simpa [caiFuUnaryWeightValue] using hdiscreteGood
  obtain ⟨wholeNew, hwholePartition,
    hwholeFactors, hwholeValue⟩ :=
    wholeP.goodWeight_contract_exactFactors
      removed hwholeNonzero weight hwholeGood
  obtain ⟨discreteNew, hdiscretePartition,
    hdiscreteFactors, hdiscreteValue⟩ :=
    discreteP.goodWeight_contract_exactFactors
      removed hdiscreteNonzero weight hdiscreteGood
  rcases wholeNew with
    ⟨wholePartition, wholeScalar, wholeFactor,
      hwholeTableEq, hwholeAnchor⟩
  rcases discreteNew with
    ⟨discretePartition, discreteScalar, discreteFactor,
      hdiscreteTableEq, hdiscreteAnchor⟩
  change wholePartition = _ at hwholePartition
  change discretePartition = _ at hdiscretePartition
  subst wholePartition
  subst discretePartition
  cases hwholeFactors
  cases hdiscreteFactors
  let survivorPort : {port : Port // port ≠ removed} :=
    ⟨survivor, hsurvivor⟩
  obtain ⟨other, hotherSurvivor, hotherRemoved⟩ :=
    caiFu_exists_third_port (by omega)
      survivor removed hsurvivor
  let otherPort : {port : Port // port ≠ removed} :=
    ⟨other, hotherRemoved⟩
  have hportDistinct : survivorPort ≠ otherPort := by
    intro heq
    exact hotherSurvivor (congrArg Subtype.val heq).symm
  have hpivot : ∀ state : Fin 2,
      discreteP.deletedFactor removed weight
        (Quotient.mk
          (caiFuRestrictedPartition
            discreteP.partition removed) survivorPort)
        (fun _ => state) ≠ 0 := by
    obtain ⟨hzero, hone⟩ :=
      discreteP.deletePairBlock_bothValues
        removed survivor hsurvivor hrelated hclass
        weight hweight
    intro state
    fin_cases state
    · exact hzero
    · exact hone
  refine ⟨weight, hchoice, hwholeValue,
    hdiscreteValue, ?_⟩
  exact caiFuWholeDiscreteFullUnary_notCompatible
    ⟨_, wholeScalar, wholeP.deletedFactor removed weight,
      hwholeTableEq, hwholeAnchor⟩
    ⟨_, discreteScalar, discreteP.deletedFactor removed weight,
      hdiscreteTableEq, hdiscreteAnchor⟩
    hwholeValue hdiscreteValue hwhole hdiscrete
    survivorPort otherPort hportDistinct hpivot

/-- The exact three-tail-port geometry boundary of Cai–Fu's
high-arity induction: some weight among any three distinct choices
preserves incompatible type after one port deletion. -/
theorem caiFuIncompatibleGeometry_threePort_allWeightShrink
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hcard : Fintype.card Port = 3)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ removed : Port, ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      (∃ bits, caiFuDeletePortUnary firstTable removed
        weight bits ≠ 0) ∧
      (∃ bits, caiFuDeletePortUnary secondTable removed
        weight bits ≠ 0) ∧
      ¬ CaiFuCompatibleType
        (caiFuDeletePortUnary firstTable removed weight)
        (caiFuDeletePortUnary secondTable removed weight) := by
  obtain ⟨removed, survivor, hsurvivor, hshape⟩ :=
    caiFuIncompatibleGeometry_threePort_pairShape
      firstP.partition secondP.partition hcard hfailure
  rcases hshape with
    ⟨hwhole, hdiscrete, hrelated, hclass⟩ |
    ⟨hwhole, hdiscrete, hrelated, hclass⟩
  · obtain ⟨weight, hchoice, hfirstValue,
      hsecondValue, hfailureNew⟩ :=
      caiFuThreePortPairShrink_oriented
        firstP secondP hfirstNonzero hsecondNonzero
        hcard removed survivor hsurvivor
        hwhole hdiscrete hrelated hclass
        first second third hfirstSecond hfirstThird
        hsecondThird
    exact ⟨removed, weight, hchoice,
      hfirstValue, hsecondValue, hfailureNew⟩
  · obtain ⟨weight, hchoice, hsecondValue,
      hfirstValue, hfailureNew⟩ :=
      caiFuThreePortPairShrink_oriented
        secondP firstP hsecondNonzero hfirstNonzero
        hcard removed survivor hsurvivor
        hwhole hdiscrete hrelated hclass
        first second third hfirstSecond hfirstThird
        hsecondThird
    refine ⟨removed, weight, hchoice,
      hfirstValue, hsecondValue, ?_⟩
    intro hcompatible
    exact hfailureNew hcompatible.symm

end SymPlGH.Bridge
