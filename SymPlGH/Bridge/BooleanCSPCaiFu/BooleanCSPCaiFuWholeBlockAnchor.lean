module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairwiseSupportAlignment

/-!
# Whole primitive block as a common-support anchor

If a fine primitive block fills a coarse common block, the grouped
factor is exactly that fine factor under the canonical port
bijection. Thus a two-point primitive factor becomes a two-point
anchor for the common-block support alignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A whole fine block is the only factor included in its coarse
block, so regrouping preserves its exact table under port
restriction. -/
theorem caiFuGroupedPartitionFactor_eq_of_wholeBlock
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (wholeBlock : Quotient fine)
    (hwhole : caiFuPartitionQuotientMap fine coarse
      hcontains wholeBlock = coarseBlock)
    (hunique : ∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock →
      fineBlock = wholeBlock)
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2) :
    caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits =
      factor wholeBlock
        (fun port => bits
          (caiFuFinePortToCoarsePort fine coarse
            hcontains wholeBlock coarseBlock hwhole port)) := by
  classical
  letI : Fintype (Quotient fine) := Quotient.fintype fine
  unfold caiFuGroupedPartitionFactor
  rw [Finset.prod_eq_single wholeBlock]
  · simp [hwhole]
  · intro current _ hneq
    by_cases hcurrent : caiFuPartitionQuotientMap
        fine coarse hcontains current = coarseBlock
    · exact False.elim (hneq (hunique current hcurrent))
    · simp [hcurrent]
  · simp

/-- If a fine block fills a coarse block, the physical port sets
are canonically equivalent. -/
noncomputable def caiFuWholeFinePortEquiv
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (coarseBlock : Quotient coarse)
    (wholeBlock : Quotient fine)
    (hwhole : caiFuPartitionQuotientMap fine coarse
      hcontains wholeBlock = coarseBlock)
    (hunique : ∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock →
      fineBlock = wholeBlock) :
    caiFuPartitionPorts fine wholeBlock ≃
      caiFuPartitionPorts coarse coarseBlock where
  toFun port := caiFuFinePortToCoarsePort
    fine coarse hcontains wholeBlock coarseBlock hwhole port
  invFun port := ⟨port.val,
    hunique (Quotient.mk fine port.val) (by
      simpa using port.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Exact value transport from a whole fine factor's assignments
to assignments on the common block. -/
theorem caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (wholeBlock : Quotient fine)
    (hwhole : caiFuPartitionQuotientMap fine coarse
      hcontains wholeBlock = coarseBlock)
    (hunique : ∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock →
      fineBlock = wholeBlock)
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2) :
    caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits =
      factor wholeBlock
        (fun port => bits
          (caiFuWholeFinePortEquiv fine coarse hcontains
            coarseBlock wholeBlock hwhole hunique port)) := by
  exact caiFuGroupedPartitionFactor_eq_of_wholeBlock
    fine coarse hcontains factor coarseBlock wholeBlock
      hwhole hunique bits

/-- A genuine two-point primitive factor filling the common block
produces the anchor needed to align all pairwise compatible factors
on that block. -/
theorem caiFuGroupedPartitionFactor_twoPointAnchor_of_wholeBlock
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (wholeBlock : Quotient fine)
    (hwhole : caiFuPartitionQuotientMap fine coarse
      hcontains wholeBlock = coarseBlock)
    (hunique : ∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock →
      fineBlock = wholeBlock)
    (hanchor : CaiFuTwoPointAnchor (factor wholeBlock)) :
    CaiFuTwoPointAnchor
      (caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock) := by
  classical
  obtain ⟨alpha, beta, hne, hα, hβ, hsupport⟩ :=
    hanchor
  let equiv := caiFuWholeFinePortEquiv fine coarse hcontains
    coarseBlock wholeBlock hwhole hunique
  let alphaCoarse : caiFuPartitionPorts coarse coarseBlock →
      Fin 2 := fun port => alpha (equiv.symm port)
  let betaCoarse : caiFuPartitionPorts coarse coarseBlock →
      Fin 2 := fun port => beta (equiv.symm port)
  have hneCoarse : alphaCoarse ≠ betaCoarse := by
    intro hsame
    apply hne
    funext port
    have hvalue := congrFun hsame (equiv port)
    simpa [alphaCoarse, betaCoarse] using hvalue
  have hvalue : ∀ bits : caiFuPartitionPorts
      coarse coarseBlock → Fin 2,
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits =
      factor wholeBlock (fun port => bits (equiv port)) := by
    intro bits
    exact caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      fine coarse hcontains factor coarseBlock
        wholeBlock hwhole hunique bits
  refine ⟨alphaCoarse, betaCoarse, hneCoarse,
    ?_, ?_, ?_⟩
  · rw [hvalue]
    convert hα using 1
    congr 1
  · rw [hvalue]
    convert hβ using 1
    congr 1
  · intro bits hgroup
    rw [hvalue] at hgroup
    rcases hsupport _ hgroup with h | h
    · left
      funext port
      have hvalueAt := congrFun h (equiv.symm port)
      simpa [alphaCoarse] using hvalueAt
    · right
      funext port
      have hvalueAt := congrFun h (equiv.symm port)
      simpa [betaCoarse] using hvalueAt

/-- The whole-block transport also preserves pointwise antipodality
of the two supported patterns. -/
theorem caiFuGroupedPartitionFactor_antipodalAnchor_of_wholeBlock
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (wholeBlock : Quotient fine)
    (hwhole : caiFuPartitionQuotientMap fine coarse
      hcontains wholeBlock = coarseBlock)
    (hunique : ∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock →
      fineBlock = wholeBlock)
    (hanchor : CaiFuAntipodalTwoPointAnchor
      (factor wholeBlock)) :
    CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock) := by
  classical
  obtain ⟨alpha, beta, hantipodal, hne, hα, hβ,
    hsupport⟩ := hanchor
  let equiv := caiFuWholeFinePortEquiv fine coarse hcontains
    coarseBlock wholeBlock hwhole hunique
  let alphaCoarse : caiFuPartitionPorts coarse coarseBlock →
      Fin 2 := fun port => alpha (equiv.symm port)
  let betaCoarse : caiFuPartitionPorts coarse coarseBlock →
      Fin 2 := fun port => beta (equiv.symm port)
  have hvalue : ∀ bits : caiFuPartitionPorts
      coarse coarseBlock → Fin 2,
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits =
      factor wholeBlock (fun port => bits (equiv port)) := by
    intro bits
    exact caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      fine coarse hcontains factor coarseBlock
        wholeBlock hwhole hunique bits
  refine ⟨alphaCoarse, betaCoarse, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro port
    exact hantipodal (equiv.symm port)
  · intro hsame
    apply hne
    funext port
    have hpoint := congrFun hsame (equiv port)
    simpa [alphaCoarse, betaCoarse] using hpoint
  · rw [hvalue]
    convert hα using 1
    congr 1
  · rw [hvalue]
    convert hβ using 1
    congr 1
  · intro bits hgroup
    rw [hvalue] at hgroup
    rcases hsupport _ hgroup with h | h
    · left
      funext port
      have hpoint := congrFun h (equiv.symm port)
      simpa [alphaCoarse] using hpoint
    · right
      funext port
      have hpoint := congrFun h (equiv.symm port)
      simpa [betaCoarse] using hpoint

end SymPlGH.Bridge
