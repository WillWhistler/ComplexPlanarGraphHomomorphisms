module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedPartition

/-!
# The exact factor left by a zero pin

A normalized unary `[1, 0]` selects the zero slice. On an old
antipodal primitive block with at least one surviving port, this
slice has at most one support point. Its factor is therefore an
exact product of unary pins, including its scalar coefficient.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A normalized zero-weight unary is evaluation at the zero
state of the deleted port. -/
theorem caiFuDeletePortUnary_zero_eq
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (removed : Port)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuDeletePortUnary table removed 0 remaining =
      table (caiFuFillRemovedPort removed 0 remaining) := by
  simp [caiFuDeletePortUnary]

/-- If the first antipodal pattern has zero at the deleted port,
the zero slice is supported only on its projection. -/
theorem caiFuDeletePortUnary_zero_singletonSupport
    {K Port : Type} [Field K]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (halphaZero : alpha removed = 0)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (hvalue : caiFuDeletePortUnary table removed 0
      remaining ≠ 0) :
    remaining = caiFuWithoutPort removed alpha := by
  rw [caiFuDeletePortUnary_zero_eq] at hvalue
  rcases hsupport _ hvalue with hfirst | hsecond
  · rw [← caiFuWithoutPort_filled removed 0 remaining,
      hfirst]
  · have hbad := congrFun hsecond removed
    have hbetaZero : beta removed = 0 := by
      simpa using hbad.symm
    exact False.elim
      (hantipodal removed (halphaZero.trans hbetaZero.symm))

/-- The zero slice of an antipodal factor is an exact scalar times
one unary pin at each retained port. The scalar may itself vanish. -/
theorem caiFuDeletePortUnary_zero_unaryProduct
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (removed : Port)
    (hantipodal : ∀ port, alpha port ≠ beta port)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (halphaZero : alpha removed = 0)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    caiFuDeletePortUnary table removed 0 remaining =
      table alpha *
        ∏ port : {port : Port // port ≠ removed},
          if remaining port = alpha port.val then
            (1 : K) else 0 := by
  have hproduct := caiFuSingletonSupport_eq_unaryProduct
    (caiFuDeletePortUnary table removed 0)
    (caiFuWithoutPort removed alpha)
    (caiFuDeletePortUnary_zero_singletonSupport
      table alpha beta removed hantipodal hsupport
      halphaZero) remaining
  rw [hproduct]
  have hpoint : caiFuDeletePortUnary table removed 0
      (caiFuWithoutPort removed alpha) = table alpha := by
    rw [caiFuDeletePortUnary_zero_eq]
    simpa [halphaZero] using
      congrArg table
        (caiFuFillRemovedPort_original removed alpha)
  rw [hpoint]
  rfl

/-- Every antipodal pair has a unique pattern with zero at a
specified port; the zero slice is pinned to its projection. -/
theorem caiFuAntipodalAnchor_zero_unaryProduct
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (removed : Port)
    (hanchor : CaiFuAntipodalTwoPointAnchor table) :
    ∃ pinned : Port → Fin 2,
      pinned removed = 0 ∧
      table pinned ≠ 0 ∧
      (∀ remaining : {port : Port // port ≠ removed} → Fin 2,
        caiFuDeletePortUnary table removed 0 remaining ≠ 0 →
          remaining = caiFuWithoutPort removed pinned) ∧
      ∀ remaining : {port : Port // port ≠ removed} → Fin 2,
        caiFuDeletePortUnary table removed 0 remaining =
          table pinned *
            ∏ port : {port : Port // port ≠ removed},
              if remaining port = pinned port.val then
                (1 : K) else 0 := by
  obtain ⟨alpha, beta, hantipodal, _,
    halpha, hbeta, hsupport⟩ := hanchor
  by_cases halphaZero : alpha removed = 0
  · exact ⟨alpha, halphaZero, halpha,
      caiFuDeletePortUnary_zero_singletonSupport
        table alpha beta removed hantipodal hsupport
        halphaZero,
      caiFuDeletePortUnary_zero_unaryProduct
        table alpha beta removed hantipodal hsupport
        halphaZero⟩
  · have hbetaZero : beta removed = 0 := by
      have hne := hantipodal removed
      omega
    exact ⟨beta, hbetaZero, hbeta,
      caiFuDeletePortUnary_zero_singletonSupport
        table beta alpha removed
        (fun port => (hantipodal port).symm)
        (fun bits hbits => (hsupport bits hbits).symm)
        hbetaZero,
      caiFuDeletePortUnary_zero_unaryProduct
        table beta alpha removed
        (fun port => (hantipodal port).symm)
        (fun bits hbits => (hsupport bits hbits).symm)
        hbetaZero⟩

/-- A one-supported factor remains an exact product of unary pins
under an arbitrary finite reindexing of its ports. -/
theorem caiFuSingletonSupport_reindex_unaryProduct
    {K Old New : Type} [Field K] [Fintype New]
    (equiv : New ≃ Old)
    (factor : (Old → Fin 2) → K)
    (pinned : Old → Fin 2)
    (hvalue : factor pinned ≠ 0)
    (hsupport : ∀ bits, factor bits ≠ 0 → bits = pinned) :
    ∃ pinnedNew : New → Fin 2,
      (fun bits : New → Fin 2 =>
        factor (fun old => bits (equiv.symm old)))
          pinnedNew ≠ 0 ∧
      ∀ bits : New → Fin 2,
        factor (fun old => bits (equiv.symm old)) =
          factor (fun old => pinnedNew (equiv.symm old)) *
            ∏ port : New,
              if bits port = pinnedNew port then
                (1 : K) else 0 := by
  let pinnedNew : New → Fin 2 := fun port => pinned (equiv port)
  have hpoint :
      (fun old => pinnedNew (equiv.symm old)) = pinned := by
    funext old
    simp [pinnedNew]
  refine ⟨pinnedNew, ?_, ?_⟩
  · simpa only [hpoint] using hvalue
  · intro bits
    exact caiFuSingletonSupport_eq_unaryProduct
      (fun current : New → Fin 2 =>
        factor (fun old => current (equiv.symm old)))
      pinnedNew
      (by
        intro current hcurrent
        have hold := hsupport
          (fun old => current (equiv.symm old)) hcurrent
        funext port
        have h := congrFun hold (equiv port)
        simpa [pinnedNew] using h)
      bits

/-- The selected factor of the explicit deleted presentation is
nonzero at one retained assignment and equals a product of unary
pins there. This is the local algebra needed to split its surviving
ports into singleton primitive blocks. -/
theorem CaiFuPrimitivePresentation.selectedDeletedFactor_zero_unaryProduct
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hselected : caiFuRestrictedQuotientMap
      presentation.partition removed block =
        Quotient.mk presentation.partition removed) :
    ∃ pinned : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block → Fin 2,
      presentation.deletedFactor removed 0 block pinned ≠ 0 ∧
      ∀ bits,
        presentation.deletedFactor removed 0 block bits =
          presentation.deletedFactor removed 0 block pinned *
            ∏ port,
              if bits port = pinned port then (1 : K) else 0 := by
  classical
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  let oldRemoved : caiFuPartitionPorts
      presentation.partition selected := ⟨removed, rfl⟩
  let oldSurvivor : caiFuPartitionPorts
      presentation.partition selected :=
    ⟨survivor, Quotient.sound hrelated⟩
  have hdistinct : oldRemoved ≠ oldSurvivor := by
    intro heq
    exact hsurvivor (congrArg Subtype.val heq).symm
  have hanchor : CaiFuAntipodalTwoPointAnchor
      (presentation.factor selected) :=
    presentation.nontrivial_anchor selected
      ⟨oldRemoved, oldSurvivor, hdistinct⟩
  obtain ⟨pinned, hpinZero, hpinValue,
    hsupport, _⟩ :=
    caiFuAntipodalAnchor_zero_unaryProduct
      (presentation.factor selected) oldRemoved hanchor
  let localEquiv := caiFuRestrictedSelectedPortEquiv
    presentation.partition removed block hselected
  have hvalue :
      caiFuDeletePortUnary
        (presentation.factor selected) oldRemoved 0
        (caiFuWithoutPort oldRemoved pinned) ≠ 0 := by
    rw [caiFuDeletePortUnary_zero_eq]
    rw [← hpinZero, caiFuFillRemovedPort_original]
    exact hpinValue
  obtain ⟨pinnedNew, hnewValue, hnewProduct⟩ :=
    caiFuSingletonSupport_reindex_unaryProduct
      localEquiv
      (caiFuDeletePortUnary
        (presentation.factor selected) oldRemoved 0)
      (caiFuWithoutPort oldRemoved pinned)
      hvalue hsupport
  refine ⟨pinnedNew, ?_, ?_⟩
  · simpa only [CaiFuPrimitivePresentation.deletedFactor,
      hselected, dite_true] using hnewValue
  · intro bits
    simpa only [CaiFuPrimitivePresentation.deletedFactor,
      hselected, dite_true] using hnewProduct bits

end SymPlGH.Bridge
