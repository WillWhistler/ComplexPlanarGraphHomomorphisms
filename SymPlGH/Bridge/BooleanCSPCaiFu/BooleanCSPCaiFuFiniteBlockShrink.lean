module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniqueIndependentBlock

/-!
# Cai–Fu Theorem 3.5: shrinking a common antipodal block

The common partition's blocks are finite types of physical ports,
not necessarily `Fin n` in a specified order. This module contracts
all ports of a block except a chosen anchor against one unary weight.
Antipodal support prevents cancellation in either anchor-bit slice.
Three pairwise distinct available unary weights then give a final
contraction that is nonzero for both first and second factors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Weight of a Boolean assignment when every port except the
anchor receives `[1,u]`. -/
noncomputable def caiFuFiniteBlockTailWeight
    {K Port : Type} [Field K] [Fintype Port]
    (anchor : Port) (u : K) (bits : Port → Fin 2) : K :=
  ∏ port : Port,
    if port = anchor then 1
    else if bits port = 0 then 1 else u

/-- Leave the anchor port open while contracting all other ports
with copies of `[1,u]`. -/
noncomputable def caiFuFiniteBlockTailUnary
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (anchor : Port) (u : K) (state : Fin 2) : K :=
  ∑ bits : Port → Fin 2,
    (if bits anchor = state then (1 : K) else 0) *
      caiFuFiniteBlockTailWeight anchor u bits *
      table bits

/-- The one-stage expression for putting `[1,initial]` on every
non-anchor port and `[1,final]` on the anchor. -/
noncomputable def caiFuFiniteBlockFullUnaryContraction
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (anchor : Port) (initial final : K) : K :=
  ∑ bits : Port → Fin 2,
    (if bits anchor = 0 then (1 : K) else final) *
      caiFuFiniteBlockTailWeight anchor initial bits *
      table bits

/-- The two-stage construction is exactly the contraction against
the full family of selected physical unary weights. -/
theorem caiFuFiniteBlockFullUnaryContraction_eq
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (anchor : Port) (initial final : K) :
    caiFuFiniteBlockFullUnaryContraction
        table anchor initial final =
      caiFuUnaryValue
        (caiFuFiniteBlockTailUnary table anchor initial)
        final := by
  classical
  unfold caiFuFiniteBlockFullUnaryContraction
    caiFuUnaryValue caiFuFiniteBlockTailUnary
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro bits _
  have hstate : bits anchor = 0 ∨ bits anchor = 1 := by
    omega
  rcases hstate with hzero | hone
  · simp [hzero]
  · simp [hone]
    ring

/-- The tail weight is nonzero whenever the second unary entry is
nonzero. -/
theorem caiFuFiniteBlockTailWeight_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    (anchor : Port) (u : K) (hu : u ≠ 0)
    (bits : Port → Fin 2) :
    caiFuFiniteBlockTailWeight anchor u bits ≠ 0 := by
  classical
  unfold caiFuFiniteBlockTailWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro port _
  by_cases hanchor : port = anchor
  · simp [hanchor]
  by_cases hbit : bits port = 0
  · simp [hanchor, hbit]
  · simp [hanchor, hbit, hu]

/-- At a supported pattern, no other supported pattern can
contribute to its anchor-bit slice. -/
theorem caiFuFiniteBlockTailUnary_atSupport
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port) (u : K)
    (hanchor : alpha anchor ≠ beta anchor)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    caiFuFiniteBlockTailUnary table anchor u
        (alpha anchor) =
      caiFuFiniteBlockTailWeight anchor u alpha *
        table alpha := by
  classical
  unfold caiFuFiniteBlockTailUnary
  rw [Finset.sum_eq_single_of_mem alpha
    (Finset.mem_univ _) ?_]
  · simp
  · intro bits _ hne
    by_cases htable : table bits = 0
    · simp [htable]
    rcases hsupport bits htable with hsame | hother
    · exact False.elim (hne hsame)
    · subst bits
      simp [hanchor.symm]

/-- Shrinking the tail leaves a nonzero value at the anchor bit of
any supported nonzero assignment. -/
theorem caiFuFiniteBlockTailUnary_atSupport_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port) (u : K) (hu : u ≠ 0)
    (hanchor : alpha anchor ≠ beta anchor)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (halpha : table alpha ≠ 0) :
    caiFuFiniteBlockTailUnary table anchor u
      (alpha anchor) ≠ 0 := by
  rw [caiFuFiniteBlockTailUnary_atSupport
    table alpha beta anchor u hanchor hsupport]
  exact mul_ne_zero
    (caiFuFiniteBlockTailWeight_nonzero
      anchor u hu alpha) halpha

/-- Every nonzero antipodal factor produces a nonzero unary table
after the first shrink. -/
theorem caiFuFiniteBlockTailUnary_vectorNonzero
    {K Port : Type} [Field K] [Fintype Port]
    (table : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port) (u : K) (hu : u ≠ 0)
    (hanchor : alpha anchor ≠ beta anchor)
    (hsupport : ∀ bits, table bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    caiFuFiniteBlockTailUnary table anchor u 0 ≠ 0 ∨
      caiFuFiniteBlockTailUnary table anchor u 1 ≠ 0 := by
  obtain ⟨bits, hbits⟩ := hnonzero
  have hvalue : caiFuFiniteBlockTailUnary table anchor u
      (bits anchor) ≠ 0 := by
    rcases hsupport bits hbits with hsame | hother
    · subst bits
      exact caiFuFiniteBlockTailUnary_atSupport_nonzero
        table alpha beta anchor u hu hanchor
          hsupport hbits
    · subst bits
      exact caiFuFiniteBlockTailUnary_atSupport_nonzero
        table beta alpha anchor u hu hanchor.symm
          (by
            intro assignment hnonzero'
            rcases hsupport assignment hnonzero' with
              hfirst | hsecond
            · exact Or.inr hfirst
            · exact Or.inl hsecond)
          hbits
  have hstate : bits anchor = 0 ∨ bits anchor = 1 := by
    omega
  rcases hstate with hzero | hone
  · exact Or.inl (by simpa [hzero] using hvalue)
  · exact Or.inr (by simpa [hone] using hvalue)

/-- Cai–Fu's two-stage shrink for a pair of nonzero factors on a
finite common block. The initial unary is used at every non-anchor
port; the final unary closes the anchor. -/
theorem caiFuFiniteBlockPair_shrinkToNonzeroScalars
    {K Port : Type} [Field K] [Fintype Port]
    (first second : (Port → Fin 2) → K)
    (alpha beta : Port → Fin 2)
    (anchor : Port)
    (hanchor : alpha anchor ≠ beta anchor)
    (hfirstSupport : ∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hsecondSupport : ∀ bits, second bits ≠ 0 →
      bits = alpha ∨ bits = beta)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ initial final : K,
      (initial = a ∨ initial = b ∨ initial = c) ∧
      initial ≠ 0 ∧
      (final = a ∨ final = b ∨ final = c) ∧
      caiFuUnaryValue
        (caiFuFiniteBlockTailUnary first anchor initial)
          final ≠ 0 ∧
      caiFuUnaryValue
        (caiFuFiniteBlockTailUnary second anchor initial)
          final ≠ 0 := by
  have hinitial : ∃ initial : K,
      (initial = a ∨ initial = b ∨ initial = c) ∧
      initial ≠ 0 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hz
        exact hab (ha.trans hz.symm)
      exact ⟨b, Or.inr (Or.inl rfl), hb⟩
    · exact ⟨a, Or.inl rfl, ha⟩
  obtain ⟨initial, hmember, hnonzero⟩ := hinitial
  have hfirstVector :=
    caiFuFiniteBlockTailUnary_vectorNonzero
      first alpha beta anchor initial hnonzero
      hanchor hfirstSupport hfirstNonzero
  have hsecondVector :=
    caiFuFiniteBlockTailUnary_vectorNonzero
      second alpha beta anchor initial hnonzero
      hanchor hsecondSupport hsecondNonzero
  obtain ⟨final, hfinal, hfirstValue, hsecondValue⟩ :=
    caiFuThreeWeights_avoidTwoZeros
      (caiFuFiniteBlockTailUnary first anchor initial)
      (caiFuFiniteBlockTailUnary second anchor initial)
      a b c hab hac hbc hfirstVector hsecondVector
  exact ⟨initial, final, hmember, hnonzero,
    hfinal, hfirstValue, hsecondValue⟩

/-- Every quotient block of a physical port partition contains an
actual physical port that can serve as its retained anchor. -/
theorem caiFuPartitionPorts_nonempty
    {Port : Type} (partition : Setoid Port)
    (block : Quotient partition) :
    Nonempty (caiFuPartitionPorts partition block) := by
  induction block using Quotient.inductionOn with
  | _ port => exact ⟨⟨port, rfl⟩⟩

/-- The source-facing finite-block shrink applies to every block
of the exact common presentation obtained from Lemma 2.25. -/
theorem CaiFuCommonPartitionPresentation.shrink_block
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (block : Quotient presentation.partition) :
    ∃ (anchor : caiFuPartitionPorts
        presentation.partition block)
      (initial final : K),
      (initial = a ∨ initial = b ∨ initial = c) ∧
      initial ≠ 0 ∧
      (final = a ∨ final = b ∨ final = c) ∧
      caiFuFiniteBlockFullUnaryContraction
        (presentation.factorFirst block)
          anchor initial final ≠ 0 ∧
      caiFuFiniteBlockFullUnaryContraction
        (presentation.factorSecond block)
          anchor initial final ≠ 0 := by
  classical
  obtain ⟨alpha, beta, hantipodal,
    hfirstSupport, hsecondSupport, _⟩ :=
    presentation.common_support block
  obtain ⟨anchor⟩ :=
    caiFuPartitionPorts_nonempty presentation.partition block
  have hfirstFactorNonzero :=
    caiFuCommonPartition_factorNonzero
      presentation.partition first
      presentation.scalarFirst presentation.factorFirst
      presentation.first_eq hfirstNonzero block
  have hsecondFactorNonzero :=
    caiFuCommonPartition_factorNonzero
      presentation.partition second
      presentation.scalarSecond presentation.factorSecond
      presentation.second_eq hsecondNonzero block
  obtain ⟨initial, final, hinitialMember,
    hinitialNonzero, hfinalMember,
    hfirstValue, hsecondValue⟩ :=
    caiFuFiniteBlockPair_shrinkToNonzeroScalars
      (presentation.factorFirst block)
      (presentation.factorSecond block)
      alpha beta anchor (hantipodal anchor)
      hfirstSupport hsecondSupport
      hfirstFactorNonzero hsecondFactorNonzero
      a b c hab hac hbc
  exact ⟨anchor, initial, final,
    hinitialMember, hinitialNonzero,
    hfinalMember,
    by simpa only [caiFuFiniteBlockFullUnaryContraction_eq]
      using hfirstValue,
    by simpa only [caiFuFiniteBlockFullUnaryContraction_eq]
      using hsecondValue⟩

/-- One simultaneous selection of two allowed unary weights per
common block makes both first and second factor contractions nonzero.
The distinguished independent block can be left open later. -/
theorem CaiFuCommonPartitionPresentation.shrink_all_blocks
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (anchor : (block : Quotient presentation.partition) →
        caiFuPartitionPorts presentation.partition block)
      (initial final : Quotient presentation.partition → K),
      ∀ block : Quotient presentation.partition,
        (initial block = a ∨ initial block = b ∨
          initial block = c) ∧
        initial block ≠ 0 ∧
        (final block = a ∨ final block = b ∨
          final block = c) ∧
        caiFuFiniteBlockFullUnaryContraction
          (presentation.factorFirst block)
            (anchor block) (initial block)
            (final block) ≠ 0 ∧
        caiFuFiniteBlockFullUnaryContraction
          (presentation.factorSecond block)
            (anchor block) (initial block)
            (final block) ≠ 0 := by
  classical
  have hblock : ∀ block : Quotient presentation.partition,
      ∃ (anchor : caiFuPartitionPorts
          presentation.partition block)
        (initial final : K),
        (initial = a ∨ initial = b ∨ initial = c) ∧
        initial ≠ 0 ∧
        (final = a ∨ final = b ∨ final = c) ∧
        caiFuFiniteBlockFullUnaryContraction
          (presentation.factorFirst block)
            anchor initial final ≠ 0 ∧
        caiFuFiniteBlockFullUnaryContraction
          (presentation.factorSecond block)
            anchor initial final ≠ 0 :=
    presentation.shrink_block
      hfirstNonzero hsecondNonzero a b c hab hac hbc
  choose anchor initial final hdata using hblock
  exact ⟨anchor, initial, final, hdata⟩

/-- Product of the scalar contributions from every block other than
the distinguished block retained by Theorem 3.5. -/
noncomputable def caiFuOtherBlockShrinkScalar
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K) : K :=
  ∏ block : Quotient partition,
    if block = retained then 1
    else caiFuFiniteBlockFullUnaryContraction
      (factor block) (anchor block)
        (initial block) (final block)

/-- The simultaneously selected physical unary contractions give
nonzero first and second scalar products on all irrelevant blocks. -/
theorem CaiFuCommonPartitionPresentation.other_block_scalars_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {first second third : (Port → Fin 2) → K}
    (presentation : CaiFuCommonPartitionPresentation
      first second third)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (retained : Quotient presentation.partition) :
    ∃ (anchor : (block : Quotient presentation.partition) →
        caiFuPartitionPorts presentation.partition block)
      (initial final : Quotient presentation.partition → K),
      (∀ block,
        (initial block = a ∨ initial block = b ∨
          initial block = c) ∧
        initial block ≠ 0 ∧
        (final block = a ∨ final block = b ∨
          final block = c)) ∧
      caiFuOtherBlockShrinkScalar
        presentation.partition presentation.factorFirst
        retained anchor initial final ≠ 0 ∧
      caiFuOtherBlockShrinkScalar
        presentation.partition presentation.factorSecond
        retained anchor initial final ≠ 0 := by
  classical
  obtain ⟨anchor, initial, final, hdata⟩ :=
    presentation.shrink_all_blocks
      hfirstNonzero hsecondNonzero
      a b c hab hac hbc
  refine ⟨anchor, initial, final, ?_, ?_, ?_⟩
  · intro block
    exact ⟨(hdata block).1, (hdata block).2.1,
      (hdata block).2.2.1⟩
  · unfold caiFuOtherBlockShrinkScalar
    apply Finset.prod_ne_zero_iff.mpr
    intro block _
    by_cases hretained : block = retained
    · simp [hretained]
    · simp only [hretained, ite_false]
      exact (hdata block).2.2.2.1
  · unfold caiFuOtherBlockShrinkScalar
    apply Finset.prod_ne_zero_iff.mpr
    intro block _
    by_cases hretained : block = retained
    · simp [hretained]
    · simp only [hretained, ite_false]
      exact (hdata block).2.2.2.2

/-- The compatible-type branch of Cai–Fu Theorem 3.5 reaches one
distinguished independent block and simultaneous nonzero scalar
contributions from every other physical block. The full weighted
global contraction and ensuing binary extraction are separate
steps. -/
theorem caiFuCompatibleTypes_prepareUniqueBlockShrink
    {K Port : Type} [Field K] [Fintype Port]
    (first second third : (Port → Fin 2) → K)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hthirdNonzero : ∃ bits, third bits ≠ 0)
    (hfirstSecond : CaiFuCompatibleType first second)
    (hfirstThird : CaiFuCompatibleType first third)
    (hsecondThird : CaiFuCompatibleType second third)
    (hglobalIndependent :
      CaiFuTablePairIndependent first second)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrelation : ∀ bits : Port → Fin 2,
      (b - a) * third bits =
        (b - c) * first bits +
          (c - a) * second bits) :
    ∃ (presentation : CaiFuCommonPartitionPresentation
        first second third)
      (retained : Quotient presentation.partition),
      CaiFuTablePairIndependent
        (presentation.factorFirst retained)
        (presentation.factorSecond retained) ∧
      (∀ block,
        CaiFuTablePairIndependent
          (presentation.factorFirst block)
          (presentation.factorSecond block) →
            block = retained) ∧
      ∃ (anchor : (block : Quotient presentation.partition) →
          caiFuPartitionPorts presentation.partition block)
        (initial final : Quotient presentation.partition → K),
        (∀ block,
          (initial block = a ∨ initial block = b ∨
            initial block = c) ∧
          initial block ≠ 0 ∧
          (final block = a ∨ final block = b ∨
            final block = c)) ∧
        caiFuOtherBlockShrinkScalar
          presentation.partition presentation.factorFirst
          retained anchor initial final ≠ 0 ∧
        caiFuOtherBlockShrinkScalar
          presentation.partition presentation.factorSecond
          retained anchor initial final ≠ 0 := by
  classical
  obtain ⟨presentation, retained,
    hretainedIndependent, hretainedUnique⟩ :=
    caiFuCompatibleTypes_uniqueIndependentBlock
      first second third
      hfirstNonzero hsecondNonzero hthirdNonzero
      hfirstSecond hfirstThird hsecondThird
      hglobalIndependent a b c hab hac hbc hrelation
  obtain ⟨anchor, initial, final,
    hweights, hfirstScalar, hsecondScalar⟩ :=
    presentation.other_block_scalars_nonzero
      hfirstNonzero hsecondNonzero
      a b c hab hac hbc retained
  exact ⟨presentation, retained,
    hretainedIndependent, hretainedUnique,
    anchor, initial, final,
    hweights, hfirstScalar, hsecondScalar⟩

end SymPlGH.Bridge
