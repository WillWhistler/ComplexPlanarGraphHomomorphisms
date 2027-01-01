module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveCommonRefinement

/-!
# Support projection for nonzero primitive factorizations

For a nonzero tensor product over a port partition, the support of
each local factor is exactly the projection of the global table's
support to that block. The proof fixes all other blocks at one
nonzero reference assignment and replaces only the selected block.
This is the first uniqueness invariant of Cai–Fu's primitive
decomposition.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Replace one block of a global Boolean assignment by local bits,
keeping every other physical port unchanged. -/
noncomputable def caiFuReplacePartitionBlock
    {Port : Type}
    (partition : Setoid Port)
    (block : Quotient partition)
    (reference : Port → Fin 2)
    (localBits : caiFuPartitionPorts partition block → Fin 2) :
    Port → Fin 2 :=
  fun port =>
    if h : Quotient.mk partition port = block then
      localBits ⟨port, h⟩ else reference port

/-- Replacing a block of a partition takes the local bits on that block. -/
@[simp] theorem caiFuReplacePartitionBlock_on
    {Port : Type}
    (partition : Setoid Port)
    (block : Quotient partition)
    (reference : Port → Fin 2)
    (localBits : caiFuPartitionPorts partition block → Fin 2)
    (port : caiFuPartitionPorts partition block) :
    caiFuReplacePartitionBlock partition block
      reference localBits port.val = localBits port := by
  classical
  simp [caiFuReplacePartitionBlock, port.property]

/-- A different partition block retains the reference assignment. -/
theorem caiFuReplacePartitionBlock_off
    {Port : Type}
    (partition : Setoid Port)
    (block other : Quotient partition)
    (hother : other ≠ block)
    (reference : Port → Fin 2)
    (localBits : caiFuPartitionPorts partition block → Fin 2) :
    (fun port : caiFuPartitionPorts partition other =>
      caiFuReplacePartitionBlock partition block
        reference localBits port.val) =
      (fun port => reference port.val) := by
  classical
  funext port
  have hport : Quotient.mk partition port.val ≠ block := by
    intro hsame
    exact hother (port.property.symm.trans hsame)
  simp [caiFuReplacePartitionBlock, hport]

/-- A local factor value is nonzero exactly when its assignment is
the restriction of some nonzero global table entry. -/
theorem caiFuPrimitiveFactor_support_iff_globalProjection
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (hnonzero : ∃ bits : Port → Fin 2,
      table bits ≠ 0)
    (block : Quotient partition)
    (localBits : caiFuPartitionPorts partition block → Fin 2) :
    factor block localBits ≠ 0 ↔
      ∃ bits : Port → Fin 2,
        table bits ≠ 0 ∧
        (∀ port : caiFuPartitionPorts partition block,
          bits port.val = localBits port) := by
  classical
  letI : Fintype (Quotient partition) :=
    Quotient.fintype partition
  obtain ⟨reference, href⟩ := hnonzero
  have hscalar : scalar ≠ 0 := by
    intro hzero
    have hvalue := hfactor reference
    rw [hzero, zero_mul] at hvalue
    exact href hvalue
  have hrefProduct :
      (∏ current : Quotient partition,
        factor current (fun port => reference port.val)) ≠ 0 := by
    intro hzero
    have hvalue := hfactor reference
    rw [hzero, mul_zero] at hvalue
    exact href hvalue
  have hrefFactor : ∀ current : Quotient partition,
      factor current
        (fun port => reference port.val) ≠ 0 := by
    intro current
    exact (Finset.prod_ne_zero_iff.mp hrefProduct)
      current (Finset.mem_univ current)
  constructor
  · intro hlocal
    let bits := caiFuReplacePartitionBlock partition
      block reference localBits
    have hterm : ∀ current : Quotient partition,
        factor current (fun port => bits port.val) ≠ 0 := by
      intro current
      by_cases hsame : current = block
      · subst current
        have hrestricted :
            (fun port : caiFuPartitionPorts
              partition block => bits port.val) =
            localBits := by
          funext port
          exact caiFuReplacePartitionBlock_on
            partition block reference localBits port
        rw [hrestricted]
        exact hlocal
      · rw [caiFuReplacePartitionBlock_off
          partition block current hsame reference
            localBits]
        exact hrefFactor current
    have htable : table bits ≠ 0 := by
      rw [hfactor bits]
      exact mul_ne_zero hscalar
        (Finset.prod_ne_zero_iff.mpr
          (fun current _ => hterm current))
    exact ⟨bits, htable,
      fun port => caiFuReplacePartitionBlock_on
        partition block reference localBits port⟩
  · rintro ⟨bits, htable, hrestriction⟩
    have hproduct :
        (∏ current : Quotient partition,
          factor current (fun port => bits port.val)) ≠ 0 := by
      intro hzero
      have hvalue := hfactor bits
      rw [hzero, mul_zero] at hvalue
      exact htable hvalue
    have hblock :=
      (Finset.prod_ne_zero_iff.mp hproduct)
        block (Finset.mem_univ block)
    have hlocal :
        (fun port : caiFuPartitionPorts partition block =>
          bits port.val) = localBits := by
      funext port
      exact hrestriction port
    rwa [hlocal] at hblock

/-- Replacing one block of a nonzero global assignment by any
nonzero local factor assignment keeps the entire table nonzero. -/
theorem caiFuReplacePartitionBlock_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (reference : Port → Fin 2)
    (href : table reference ≠ 0)
    (block : Quotient partition)
    (localBits : caiFuPartitionPorts partition block → Fin 2)
    (hlocal : factor block localBits ≠ 0) :
    table (caiFuReplacePartitionBlock partition block
      reference localBits) ≠ 0 := by
  classical
  letI : Fintype (Quotient partition) :=
    Quotient.fintype partition
  have hscalar : scalar ≠ 0 := by
    intro hzero
    have hvalue := hfactor reference
    rw [hzero, zero_mul] at hvalue
    exact href hvalue
  have hrefProduct :
      (∏ current : Quotient partition,
        factor current (fun port => reference port.val)) ≠ 0 := by
    intro hzero
    have hvalue := hfactor reference
    rw [hzero, mul_zero] at hvalue
    exact href hvalue
  have hrefFactor : ∀ current : Quotient partition,
      factor current
        (fun port => reference port.val) ≠ 0 := by
    intro current
    exact (Finset.prod_ne_zero_iff.mp hrefProduct)
      current (Finset.mem_univ current)
  let newBits := caiFuReplacePartitionBlock partition
    block reference localBits
  have hterm : ∀ current : Quotient partition,
      factor current (fun port => newBits port.val) ≠ 0 := by
    intro current
    by_cases hsame : current = block
    · subst current
      have hrestricted :
          (fun port : caiFuPartitionPorts
            partition block => newBits port.val) =
          localBits := by
        funext port
        exact caiFuReplacePartitionBlock_on
          partition block reference localBits port
      rw [hrestricted]
      exact hlocal
    · rw [caiFuReplacePartitionBlock_off
        partition block current hsame reference
          localBits]
      exact hrefFactor current
  rw [hfactor newBits]
  exact mul_ne_zero hscalar
    (Finset.prod_ne_zero_iff.mpr
      (fun current _ => hterm current))

end SymPlGH.Bridge
