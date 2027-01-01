module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairwiseTypeDefinition

/-!
# Transporting pairwise factor tables to a triple common block

When one pairwise common block fills a block of the triple common
partition, grouping the original fine factors directly into the
triple block agrees exactly with first grouping them into the
pairwise block. The port sets are identified by their physical
members, so no scalar or permutation is introduced.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Quotient maps along nested port partitions compose. -/
theorem caiFuPartitionQuotientMap_comp
    {Port : Type}
    (fine middle coarse : Setoid Port)
    (hFineMiddle : ∀ {first second : Port},
      fine.r first second → middle.r first second)
    (hMiddleCoarse : ∀ {first second : Port},
      middle.r first second → coarse.r first second)
    (block : Quotient fine) :
    caiFuPartitionQuotientMap fine coarse
        (fun h => hMiddleCoarse (hFineMiddle h)) block =
      caiFuPartitionQuotientMap middle coarse
        hMiddleCoarse
        (caiFuPartitionQuotientMap fine middle
          hFineMiddle block) := by
  induction block using Quotient.inductionOn with
  | _ port => rfl

/-- A fine block is inside a whole middle block exactly when it is
inside that block's coarse image. -/
theorem caiFuFineBlock_in_wholeMiddle_iff
    {Port : Type}
    (fine middle coarse : Setoid Port)
    (hFineMiddle : ∀ {first second : Port},
      fine.r first second → middle.r first second)
    (hMiddleCoarse : ∀ {first second : Port},
      middle.r first second → coarse.r first second)
    (middleBlock : Quotient middle)
    (coarseBlock : Quotient coarse)
    (hwhole : caiFuPartitionQuotientMap middle coarse
      hMiddleCoarse middleBlock = coarseBlock)
    (hunique : ∀ current : Quotient middle,
      caiFuPartitionQuotientMap middle coarse
        hMiddleCoarse current = coarseBlock →
      current = middleBlock)
    (fineBlock : Quotient fine) :
    caiFuPartitionQuotientMap fine middle
        hFineMiddle fineBlock = middleBlock ↔
      caiFuPartitionQuotientMap fine coarse
        (fun h => hMiddleCoarse (hFineMiddle h))
        fineBlock = coarseBlock := by
  constructor
  · intro hblock
    rw [caiFuPartitionQuotientMap_comp,
      hblock]
    exact hwhole
  · intro hblock
    apply hunique
    rw [← caiFuPartitionQuotientMap_comp]
    exact hblock

/-- Exact local regrouping is unchanged when a middle block fills
the entire coarse block. -/
theorem caiFuGroupedPartitionFactor_transport_wholeMiddle
    {K Port : Type} [Field K] [Fintype Port]
    (fine middle coarse : Setoid Port)
    (hFineMiddle : ∀ {first second : Port},
      fine.r first second → middle.r first second)
    (hMiddleCoarse : ∀ {first second : Port},
      middle.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (middleBlock : Quotient middle)
    (coarseBlock : Quotient coarse)
    (hwhole : caiFuPartitionQuotientMap middle coarse
      hMiddleCoarse middleBlock = coarseBlock)
    (hunique : ∀ current : Quotient middle,
      caiFuPartitionQuotientMap middle coarse
        hMiddleCoarse current = coarseBlock →
      current = middleBlock)
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2) :
    caiFuGroupedPartitionFactor fine coarse
        (fun h => hMiddleCoarse (hFineMiddle h))
        factor coarseBlock bits =
      caiFuGroupedPartitionFactor fine middle
        hFineMiddle factor middleBlock
        (fun port => bits
          (caiFuWholeFinePortEquiv middle coarse
            hMiddleCoarse coarseBlock middleBlock
              hwhole hunique port)) := by
  classical
  letI : Fintype (Quotient fine) := Quotient.fintype fine
  unfold caiFuGroupedPartitionFactor
  apply Finset.prod_congr rfl
  intro fineBlock _
  have hiff := caiFuFineBlock_in_wholeMiddle_iff
    fine middle coarse hFineMiddle hMiddleCoarse
      middleBlock coarseBlock hwhole hunique fineBlock
  by_cases hblock : caiFuPartitionQuotientMap
      fine middle hFineMiddle fineBlock = middleBlock
  · have hcoarse := hiff.mp hblock
    simp only [dite_eq_left hcoarse, dite_eq_left hblock]
    congr 1
  · have hcoarse : ¬ caiFuPartitionQuotientMap
      fine coarse
        (fun h => hMiddleCoarse (hFineMiddle h))
        fineBlock = coarseBlock :=
      fun h => hblock (hiff.mpr h)
    simp [hblock, hcoarse]

/-- If a fine block fills a coarse block, every intermediate block
between those partitions also fills the same coarse block. -/
theorem caiFuWholeFineBlock_lifts
    {Port : Type}
    (fine middle coarse : Setoid Port)
    (hFineMiddle : ∀ {first second : Port},
      fine.r first second → middle.r first second)
    (hMiddleCoarse : ∀ {first second : Port},
      middle.r first second → coarse.r first second)
    (block : Quotient coarse)
    (hwhole : CaiFuWholeFineBlock fine coarse
      (fun h => hMiddleCoarse (hFineMiddle h)) block) :
    CaiFuWholeFineBlock middle coarse hMiddleCoarse block := by
  obtain ⟨wholeFine, hmap, hunique⟩ := hwhole
  induction wholeFine using Quotient.inductionOn with
  | _ anchor =>
      refine ⟨Quotient.mk middle anchor, hmap, ?_⟩
      intro current hcurrent
      induction current using Quotient.inductionOn with
      | _ port =>
          apply Quotient.sound
          apply hFineMiddle
          apply Quotient.exact
          apply hunique
          exact hcurrent

/-- A common support envelope transports unchanged across a
bijection of its assignment coordinates. -/
theorem CaiFuPairSupport.transport_equiv
    {K Middle Coarse : Type} [Zero K]
    (equiv : Middle ≃ Coarse)
    (firstMiddle secondMiddle : (Middle → Fin 2) → K)
    (firstCoarse secondCoarse : (Coarse → Fin 2) → K)
    (hfirst : ∀ bits : Coarse → Fin 2,
      firstCoarse bits =
        firstMiddle (fun port => bits (equiv port)))
    (hsecond : ∀ bits : Coarse → Fin 2,
      secondCoarse bits =
        secondMiddle (fun port => bits (equiv port)))
    (hpair : CaiFuPairSupport
      firstMiddle secondMiddle) :
    CaiFuPairSupport firstCoarse secondCoarse := by
  obtain ⟨alpha, beta, hfirstSupport,
    hsecondSupport⟩ := hpair
  let alphaCoarse : Coarse → Fin 2 :=
    fun port => alpha (equiv.symm port)
  let betaCoarse : Coarse → Fin 2 :=
    fun port => beta (equiv.symm port)
  refine ⟨alphaCoarse, betaCoarse, ?_, ?_⟩
  · intro bits hvalue
    rw [hfirst] at hvalue
    rcases hfirstSupport _ hvalue with h | h
    · left
      funext port
      have hpoint := congrFun h (equiv.symm port)
      simpa [alphaCoarse] using hpoint
    · right
      funext port
      have hpoint := congrFun h (equiv.symm port)
      simpa [betaCoarse] using hpoint

  · intro bits hvalue
    rw [hsecond] at hvalue
    rcases hsecondSupport _ hvalue with h | h
    · left
      funext port
      have hpoint := congrFun h (equiv.symm port)
      simpa [alphaCoarse] using hpoint
    · right
      funext port
      have hpoint := congrFun h (equiv.symm port)
      simpa [betaCoarse] using hpoint

/-- Pairwise support established on a pairwise common block remains
valid on a triple common block when the pairwise block fills it. -/
theorem caiFuGroupedPairSupport_transport_wholeMiddle
    {K Port : Type} [Field K] [Fintype Port]
    (first second middle coarse : Setoid Port)
    (hFirstMiddle : ∀ {left right : Port},
      first.r left right → middle.r left right)
    (hSecondMiddle : ∀ {left right : Port},
      second.r left right → middle.r left right)
    (hMiddleCoarse : ∀ {left right : Port},
      middle.r left right → coarse.r left right)
    (factorFirst : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (factorSecond : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (middleBlock : Quotient middle)
    (coarseBlock : Quotient coarse)
    (hwhole : caiFuPartitionQuotientMap middle coarse
      hMiddleCoarse middleBlock = coarseBlock)
    (hunique : ∀ current : Quotient middle,
      caiFuPartitionQuotientMap middle coarse
        hMiddleCoarse current = coarseBlock →
      current = middleBlock)
    (hpair : CaiFuPairSupport
      (caiFuGroupedPartitionFactor first middle
        hFirstMiddle factorFirst middleBlock)
      (caiFuGroupedPartitionFactor second middle
        hSecondMiddle factorSecond middleBlock)) :
    CaiFuPairSupport
      (caiFuGroupedPartitionFactor first coarse
        (fun h => hMiddleCoarse (hFirstMiddle h))
        factorFirst coarseBlock)
      (caiFuGroupedPartitionFactor second coarse
        (fun h => hMiddleCoarse (hSecondMiddle h))
        factorSecond coarseBlock) := by
  let equiv := caiFuWholeFinePortEquiv middle coarse
    hMiddleCoarse coarseBlock middleBlock hwhole hunique
  apply CaiFuPairSupport.transport_equiv equiv
    (caiFuGroupedPartitionFactor first middle
      hFirstMiddle factorFirst middleBlock)
    (caiFuGroupedPartitionFactor second middle
      hSecondMiddle factorSecond middleBlock)
    (caiFuGroupedPartitionFactor first coarse
      (fun h => hMiddleCoarse (hFirstMiddle h))
      factorFirst coarseBlock)
    (caiFuGroupedPartitionFactor second coarse
      (fun h => hMiddleCoarse (hSecondMiddle h))
      factorSecond coarseBlock)
  · intro bits
    exact caiFuGroupedPartitionFactor_transport_wholeMiddle
      first middle coarse hFirstMiddle hMiddleCoarse
      factorFirst middleBlock coarseBlock hwhole
        hunique bits
  · intro bits
    exact caiFuGroupedPartitionFactor_transport_wholeMiddle
      second middle coarse hSecondMiddle hMiddleCoarse
      factorSecond middleBlock coarseBlock hwhole
        hunique bits
  · exact hpair

end SymPlGH.Bridge
