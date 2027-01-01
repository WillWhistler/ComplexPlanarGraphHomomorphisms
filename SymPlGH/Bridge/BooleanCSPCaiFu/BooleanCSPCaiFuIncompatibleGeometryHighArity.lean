module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBadBlockThreeWeightShrink

/-!
# Incompatible primitive geometry at arity above three

A failure of partition geometry gives at most three named witness
ports. With another physical port available, deleting it preserves
all witnesses. The restricted-geometry obstruction then
proves incompatible type for a contraction that also keeps both
signatures nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Incompatible primitive geometry has an explicit finite witness
of overlapping unequal classes. -/
theorem caiFuIncompatibleGeometry_extractWitness
    {Port : Type}
    (first second : Setoid Port)
    (hfailure : ¬ CaiFuPrimitivePartitionsCompatible
      first second) :
    ∃ anchor firstWitness secondWitness testPort : Port,
      anchor ≠ firstWitness ∧
      anchor ≠ secondWitness ∧
      first.r anchor firstWitness ∧
      second.r anchor secondWitness ∧
      ¬ (first.r anchor testPort ↔
        second.r anchor testPort) := by
  unfold CaiFuPrimitivePartitionsCompatible at hfailure
  push Not at hfailure
  obtain ⟨anchor, firstWitness, secondWitness,
    hfirstDistinct, hsecondDistinct,
    hfirstRel, hsecondRel, testPort, htest⟩ := hfailure
  refine ⟨anchor, firstWitness, secondWitness, testPort,
    hfirstDistinct, hsecondDistinct,
    hfirstRel, hsecondRel, ?_⟩
  rcases htest with ⟨hfirst, hnotSecond⟩ |
    ⟨hnotFirst, hsecond⟩
  · intro hiff
    exact hnotSecond (hiff.mp hfirst)
  · intro hiff
    exact hnotFirst (hiff.mpr hsecond)


/-- A geometry mismatch can be witnessed by three named ports:
the port showing the class difference can replace one original
nontrivial-block witness. -/
theorem caiFuIncompatibleGeometry_extractThreePorts
    {Port : Type}
    (first second : Setoid Port)
    (hfailure : ¬ CaiFuPrimitivePartitionsCompatible
      first second) :
    ∃ anchor firstWitness secondWitness : Port,
      anchor ≠ firstWitness ∧
      anchor ≠ secondWitness ∧
      first.r anchor firstWitness ∧
      second.r anchor secondWitness ∧
      (¬ second.r anchor firstWitness ∨
        ¬ first.r anchor secondWitness) := by
  obtain ⟨anchor, firstWitness, secondWitness, testPort,
    hfirstDistinct, hsecondDistinct,
    hfirstRel, hsecondRel, htest⟩ :=
    caiFuIncompatibleGeometry_extractWitness
      first second hfailure
  by_cases hfirstTest : first.r anchor testPort
  · have hnotSecond : ¬ second.r anchor testPort := by
      intro hsecondTest
      exact htest ⟨fun _ => hsecondTest,
        fun _ => hfirstTest⟩
    have hdistinct : anchor ≠ testPort := by
      intro h
      subst testPort
      exact hnotSecond (second.iseqv.refl anchor)
    exact ⟨anchor, testPort, secondWitness,
      hdistinct, hsecondDistinct, hfirstTest,
      hsecondRel, Or.inl hnotSecond⟩
  · have hsecondTest : second.r anchor testPort := by
      by_contra hnotSecond
      apply htest
      exact ⟨fun h => False.elim (hfirstTest h),
        fun h => False.elim (hnotSecond h)⟩
    have hdistinct : anchor ≠ testPort := by
      intro h
      subst testPort
      exact hfirstTest (first.iseqv.refl anchor)
    exact ⟨anchor, firstWitness, testPort,
      hfirstDistinct, hdistinct, hfirstRel,
      hsecondTest, Or.inr hfirstTest⟩

/-- With more than three ports, one port avoids all three normalized
geometry witnesses. -/
theorem caiFu_exists_port_outside_three
    {Port : Type} [Fintype Port]
    (hcard : 3 < Fintype.card Port)
    (anchor firstWitness secondWitness : Port) :
    ∃ removed : Port,
      removed ≠ anchor ∧ removed ≠ firstWitness ∧
      removed ≠ secondWitness := by
  classical
  let witnessSet : Finset Port :=
    {anchor, firstWitness, secondWitness}
  have hbound : witnessSet.card ≤ 3 := by
    simpa only [witnessSet] using
      (Finset.card_le_three (a := anchor)
        (b := firstWitness) (c := secondWitness))
  have hexists : ∃ removed : Port,
      removed ∉ witnessSet := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset Port) ⊆
        witnessSet := by
      intro port _
      exact hnone port
    have htotal := Finset.card_le_card hsub
    simp only [Finset.card_univ] at htotal
    omega
  obtain ⟨removed, hnotmem⟩ := hexists
  refine ⟨removed, ?_, ?_, ?_⟩
  · intro h
    apply hnotmem
    simp [witnessSet, h]
  · intro h
    apply hnotmem
    simp [witnessSet, h]
  · intro h
    apply hnotmem
    simp [witnessSet, h]

/-- For arity above three, incompatible primitive partition geometry
yields a third-port unary contraction that preserves both nonzero
tables and incompatible type. -/
theorem caiFuIncompatibleGeometry_highArity_threeWeight
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometryFailure : ¬ CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hcard : 3 < Fintype.card Port)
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
  obtain ⟨anchor, firstWitness, secondWitness,
    hfirstDistinct, hsecondDistinct, hfirstRel,
    hsecondRel, hwhich⟩ :=
    caiFuIncompatibleGeometry_extractThreePorts
      firstP.partition secondP.partition hgeometryFailure
  obtain ⟨removed, hanchorRemoved, hfirstRemoved,
    hsecondRemoved⟩ :=
    caiFu_exists_port_outside_three hcard
      anchor firstWitness secondWitness
  obtain ⟨testPort, htest, htestRemoved⟩ :
      ∃ testPort : Port,
        ¬ (firstP.partition.r anchor testPort ↔
          secondP.partition.r anchor testPort) ∧
        testPort ≠ removed := by
    rcases hwhich with hnotSecond | hnotFirst
    · refine ⟨firstWitness, ?_, Ne.symm hfirstRemoved⟩
      intro hiff
      exact hnotSecond (hiff.mp hfirstRel)
    · refine ⟨secondWitness, ?_, Ne.symm hsecondRemoved⟩
      intro hiff
      exact hnotFirst (hiff.mpr hsecondRel)
  obtain ⟨weight, hchoice, hfirstGood, hsecondGood⟩ :=
    caiFuUnaryWeightValue_choose_three_for_two
      (firstP.goodWeightUnary removed)
      (secondP.goodWeightUnary removed)
      (firstP.goodWeightUnary_nonzero
        removed hfirstNonzero)
      (secondP.goodWeightUnary_nonzero
        removed hsecondNonzero)
      first second third hfirstSecond hfirstThird
      hsecondThird
  obtain ⟨firstContracted, hfirstPartition,
    hfirstValue⟩ := firstP.goodWeight_contract
      removed hfirstNonzero weight hfirstGood
  obtain ⟨secondContracted, hsecondPartition,
    hsecondValue⟩ := secondP.goodWeight_contract
      removed hsecondNonzero weight hsecondGood
  refine ⟨removed, weight, hchoice,
    hfirstValue, hsecondValue, ?_⟩
  exact caiFuRestrictedGeometry_notCompatibleType
    firstP.partition secondP.partition
    anchor firstWitness secondWitness testPort removed
    hfirstDistinct hsecondDistinct hfirstRel hsecondRel
    htest (Ne.symm hanchorRemoved)
    (Ne.symm hfirstRemoved) (Ne.symm hsecondRemoved)
    htestRemoved
    (caiFuDeletePortUnary firstTable removed weight)
    (caiFuDeletePortUnary secondTable removed weight)
    firstContracted secondContracted
    hfirstPartition hsecondPartition
    hfirstValue hsecondValue

end SymPlGH.Bridge
