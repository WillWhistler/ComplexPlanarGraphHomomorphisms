module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonPartitionFactorRegrouping

/-!
# Support transfer through Cai–Fu's common factor regrouping

In the second clause of Cai–Fu type compatibility, a nontrivial
common block is split into unary primitive factors whose product has
singleton support at one of the common block's two antipodal points.
The lemma below transfers that per-factor pinning through the exact
regrouping operation. It handles arbitrary finite fine partitions;
the geometric whole-or-discrete lemma supplies the singleton case
when applied to primitive partitions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- If every fine factor in a coarse block can be nonzero only at
the restriction of one coherent coarse assignment, their grouped
factor has support at that assignment. -/
theorem caiFuGroupedPartitionFactor_support_of_pins
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (pinned : caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hpin : ∀ (fineBlock : Quotient fine)
      (hblock : caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock)
      (fineBits : caiFuPartitionPorts fine fineBlock → Fin 2),
      factor fineBlock fineBits ≠ 0 →
        ∀ finePort : caiFuPartitionPorts fine fineBlock,
          fineBits finePort =
            pinned (caiFuFinePortToCoarsePort
              fine coarse hcontains fineBlock coarseBlock
                hblock finePort))
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hnonzero :
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0) :
    bits = pinned := by
  classical
  letI : Fintype (Quotient fine) := Quotient.fintype fine
  funext port
  let fineBlock : Quotient fine := Quotient.mk fine port.val
  have hblock : caiFuPartitionQuotientMap fine coarse
      hcontains fineBlock = coarseBlock := by
    simpa [fineBlock] using port.property
  have hterm :
      factor fineBlock
        (fun finePort =>
          bits (caiFuFinePortToCoarsePort
            fine coarse hcontains fineBlock coarseBlock
              hblock finePort)) ≠ 0 := by
    have hproduct :
        (∏ current : Quotient fine,
          if hcurrent : caiFuPartitionQuotientMap
              fine coarse hcontains current = coarseBlock then
            factor current
              (fun finePort =>
                bits (caiFuFinePortToCoarsePort
                  fine coarse hcontains current coarseBlock
                    hcurrent finePort))
          else 1) ≠ 0 := by
      simpa only [caiFuGroupedPartitionFactor] using hnonzero
    have hselected :=
      (Finset.prod_ne_zero_iff.mp hproduct)
        fineBlock (Finset.mem_univ fineBlock)
    simpa [hblock] using hselected
  have hvalue := hpin fineBlock hblock
    (fun finePort =>
      bits (caiFuFinePortToCoarsePort
        fine coarse hcontains fineBlock coarseBlock
          hblock finePort)) hterm
    (⟨port.val, rfl⟩ : caiFuPartitionPorts fine fineBlock)
  simpa [caiFuFinePortToCoarsePort] using hvalue

/-- If the coherent pin is one of two antipodal patterns, the
regrouped factor has support in that pair. This is the support
conclusion needed for Cai–Fu Lemma 2.25 in its singleton-refinement
case. -/
theorem caiFuGroupedPartitionFactor_twoPointSupport_of_pins
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (alpha beta pinned :
      caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hpair : pinned = alpha ∨ pinned = beta)
    (hpin : ∀ (fineBlock : Quotient fine)
      (hblock : caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock)
      (fineBits : caiFuPartitionPorts fine fineBlock → Fin 2),
      factor fineBlock fineBits ≠ 0 →
        ∀ finePort : caiFuPartitionPorts fine fineBlock,
          fineBits finePort =
            pinned (caiFuFinePortToCoarsePort
              fine coarse hcontains fineBlock coarseBlock
                hblock finePort))
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hnonzero :
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0) :
    bits = alpha ∨ bits = beta := by
  have hsame := caiFuGroupedPartitionFactor_support_of_pins
    fine coarse hcontains factor coarseBlock pinned
      hpin bits hnonzero
  rcases hpair with h | h
  · exact Or.inl (hsame.trans h)
  · exact Or.inr (hsame.trans h)

/-- In the other compatibility case, one fine block fills the
entire coarse block and is the only fine block mapped there. Its
two-point support transfers directly to the grouped factor. -/
theorem caiFuGroupedPartitionFactor_twoPointSupport_of_wholeBlock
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
    (alpha beta :
      caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hfactorSupport :
      ∀ fineBits : caiFuPartitionPorts fine wholeBlock → Fin 2,
      factor wholeBlock fineBits ≠ 0 →
        fineBits = (fun port =>
          alpha (caiFuFinePortToCoarsePort
            fine coarse hcontains wholeBlock coarseBlock
              hwhole port)) ∨
        fineBits = (fun port =>
          beta (caiFuFinePortToCoarsePort
            fine coarse hcontains wholeBlock coarseBlock
              hwhole port)))
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hnonzero :
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0) :
    bits = alpha ∨ bits = beta := by
  classical
  letI : Fintype (Quotient fine) := Quotient.fintype fine
  have hterm :
      factor wholeBlock
        (fun port =>
          bits (caiFuFinePortToCoarsePort
            fine coarse hcontains wholeBlock coarseBlock
              hwhole port)) ≠ 0 := by
    have hproduct :
        (∏ current : Quotient fine,
          if hcurrent : caiFuPartitionQuotientMap
              fine coarse hcontains current = coarseBlock then
            factor current
              (fun port =>
                bits (caiFuFinePortToCoarsePort
                  fine coarse hcontains current coarseBlock
                    hcurrent port))
          else 1) ≠ 0 := by
      simpa only [caiFuGroupedPartitionFactor] using hnonzero
    have hselected :=
      (Finset.prod_ne_zero_iff.mp hproduct)
        wholeBlock (Finset.mem_univ wholeBlock)
    simpa [hwhole] using hselected
  have honto : ∀ port : caiFuPartitionPorts coarse coarseBlock,
      ∃ finePort : caiFuPartitionPorts fine wholeBlock,
        caiFuFinePortToCoarsePort fine coarse hcontains
          wholeBlock coarseBlock hwhole finePort = port := by
    intro port
    have hmap : caiFuPartitionQuotientMap fine coarse
        hcontains (Quotient.mk fine port.val) =
          coarseBlock := by
      simpa using port.property
    have hport : Quotient.mk fine port.val = wholeBlock :=
      hunique _ hmap
    refine ⟨⟨port.val, hport⟩, ?_⟩
    apply Subtype.ext
    rfl
  rcases hfactorSupport _ hterm with hfirst | hsecond
  · left
    funext port
    obtain ⟨finePort, hport⟩ := honto port
    have hvalue := congrFun hfirst finePort
    simpa [hport] using hvalue
  · right
    funext port
    obtain ⟨finePort, hport⟩ := honto port
    have hvalue := congrFun hsecond finePort
    simpa [hport] using hvalue

/-- The two concrete support-compatible shapes of a fine
factorization inside one common block: either all fine factors are
coherently pinned to one antipodal point, or one whole-block factor
has the common two-point support. -/
def CaiFuFineFactorPairCompatible
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (alpha beta :
      caiFuPartitionPorts coarse coarseBlock → Fin 2) : Prop :=
  (∃ pinned : caiFuPartitionPorts coarse coarseBlock → Fin 2,
    (pinned = alpha ∨ pinned = beta) ∧
    ∀ (fineBlock : Quotient fine)
      (hblock : caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock)
      (fineBits : caiFuPartitionPorts fine fineBlock → Fin 2),
      factor fineBlock fineBits ≠ 0 →
        ∀ finePort : caiFuPartitionPorts fine fineBlock,
          fineBits finePort =
            pinned (caiFuFinePortToCoarsePort
              fine coarse hcontains fineBlock coarseBlock
                hblock finePort)) ∨
  (∃ (wholeBlock : Quotient fine)
      (hwhole : caiFuPartitionQuotientMap fine coarse
        hcontains wholeBlock = coarseBlock),
    (∀ fineBlock : Quotient fine,
      caiFuPartitionQuotientMap fine coarse
        hcontains fineBlock = coarseBlock →
        fineBlock = wholeBlock) ∧
    ∀ fineBits : caiFuPartitionPorts fine wholeBlock → Fin 2,
      factor wholeBlock fineBits ≠ 0 →
        fineBits = (fun port =>
          alpha (caiFuFinePortToCoarsePort
            fine coarse hcontains wholeBlock coarseBlock
              hwhole port)) ∨
        fineBits = (fun port =>
          beta (caiFuFinePortToCoarsePort
            fine coarse hcontains wholeBlock coarseBlock
              hwhole port)))

/-- Either support-compatible shape gives the same two-point
support conclusion for the grouped common factor. -/
theorem caiFuGroupedPartitionFactor_twoPointSupport
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (alpha beta :
      caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hcompatible : CaiFuFineFactorPairCompatible
      fine coarse hcontains factor coarseBlock alpha beta)
    (bits : caiFuPartitionPorts coarse coarseBlock → Fin 2)
    (hnonzero :
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0) :
    bits = alpha ∨ bits = beta := by
  rcases hcompatible with
    ⟨pinned, hpair, hpins⟩ |
    ⟨wholeBlock, hwhole, hunique, hsupport⟩
  · exact caiFuGroupedPartitionFactor_twoPointSupport_of_pins
      fine coarse hcontains factor coarseBlock
      alpha beta pinned hpair hpins bits hnonzero
  · exact caiFuGroupedPartitionFactor_twoPointSupport_of_wholeBlock
      fine coarse hcontains factor coarseBlock
      wholeBlock hwhole hunique alpha beta
      hsupport bits hnonzero

end SymPlGH.Bridge
