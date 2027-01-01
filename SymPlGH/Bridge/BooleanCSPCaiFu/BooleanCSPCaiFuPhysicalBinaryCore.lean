module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatibleBinaryObstruction

/-!
# The compatible-case binary core is one physical contraction

The recovered binary matrix from Cai–Fu's two unary contractions is
the table obtained by applying the selected unary weights directly
to the original signature. The first physical port and one retained
port stay open. This is the semantic table law needed by a planar
open-gadget realization of the compatible branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Weighted contraction over all but one common block commutes with
a normalized linear combination of source tables. -/
theorem caiFuOneBlockContractedTable_normalized
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (first second : (Port → Fin 2) → K)
    (weight : K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (bits : caiFuPartitionPorts partition retained → Fin 2) :
    caiFuOneBlockContractedTable partition
        (fun assignment => first assignment +
          weight * second assignment)
        retained anchor initial final bits =
      caiFuOneBlockContractedTable partition first
          retained anchor initial final bits +
        weight *
          caiFuOneBlockContractedTable partition second
            retained anchor initial final bits := by
  classical
  unfold caiFuOneBlockContractedTable
    caiFuPartitionWeightedContraction
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro localBits _
  ring

/-- Contracting every retained-block port except its anchor against
`[1,1]` also commutes with normalized linear combinations. -/
theorem caiFuFiniteBlockTailUnary_normalized
    {K Port : Type} [Field K] [Fintype Port]
    (first second : (Port → Fin 2) → K)
    (weight : K) (anchor : Port) (state : Fin 2) :
    caiFuFiniteBlockTailUnary
        (fun bits => first bits + weight * second bits)
        anchor 1 state =
      caiFuFiniteBlockTailUnary first anchor 1 state +
        weight *
          caiFuFiniteBlockTailUnary second anchor 1 state := by
  classical
  unfold caiFuFiniteBlockTailUnary
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro bits _
  ring

/-- The literal two-port table after closing all other common
blocks and every non-anchor port of the retained block. -/
noncomputable def caiFuPhysicalBinaryCore
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (originalBit retainedBit : Fin 2) : K :=
  caiFuFiniteBlockTailUnary
    (caiFuOneBlockContractedTable partition
      (original originalBit) retained anchor initial final)
    (anchor retained) 1 retainedBit

/-- The recovered matrix used in the compatible-case product-type
obstruction is exactly the physical binary contraction of the
original signature. This keeps every scalar from both shrink stages. -/
theorem caiFuRecoveredBinaryCore_eq_physical
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (first second : (Port → Fin 2) → K)
    (a b : K) (hab : a ≠ b)
    (hfirst : ∀ bits, first bits =
      original 0 bits + a * original 1 bits)
    (hsecond : ∀ bits, second bits =
      original 0 bits + b * original 1 bits)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (originalBit retainedBit : Fin 2) :
    caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable partition first
            retained anchor initial final)
          (anchor retained) 1)
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable partition second
            retained anchor initial final)
          (anchor retained) 1)
        originalBit retainedBit =
      caiFuPhysicalBinaryCore partition original retained
        anchor initial final originalBit retainedBit := by
  let firstRow := caiFuFiniteBlockTailUnary
    (caiFuOneBlockContractedTable partition first
      retained anchor initial final) (anchor retained) 1
  let secondRow := caiFuFiniteBlockTailUnary
    (caiFuOneBlockContractedTable partition second
      retained anchor initial final) (anchor retained) 1
  have hfirstRow : ∀ state : Fin 2,
      firstRow state =
        caiFuPhysicalBinaryCore partition original retained
          anchor initial final 0 state +
        a * caiFuPhysicalBinaryCore partition original retained
          anchor initial final 1 state := by
    intro state
    have htable : first =
        (fun bits => original 0 bits +
          a * original 1 bits) := by
      funext bits
      exact hfirst bits
    have hinner :
        caiFuOneBlockContractedTable partition
          (fun bits => original 0 bits +
            a * original 1 bits)
          retained anchor initial final =
        (fun bits =>
          caiFuOneBlockContractedTable partition
            (original 0) retained anchor initial final bits +
          a * caiFuOneBlockContractedTable partition
            (original 1) retained anchor initial final bits) := by
      funext bits
      exact caiFuOneBlockContractedTable_normalized
        partition (original 0) (original 1) a
        retained anchor initial final bits
    dsimp [firstRow]
    rw [htable, hinner,
      caiFuFiniteBlockTailUnary_normalized]
    rfl
  have hsecondRow : ∀ state : Fin 2,
      secondRow state =
        caiFuPhysicalBinaryCore partition original retained
          anchor initial final 0 state +
        b * caiFuPhysicalBinaryCore partition original retained
          anchor initial final 1 state := by
    intro state
    have htable : second =
        (fun bits => original 0 bits +
          b * original 1 bits) := by
      funext bits
      exact hsecond bits
    have hinner :
        caiFuOneBlockContractedTable partition
          (fun bits => original 0 bits +
            b * original 1 bits)
          retained anchor initial final =
        (fun bits =>
          caiFuOneBlockContractedTable partition
            (original 0) retained anchor initial final bits +
          b * caiFuOneBlockContractedTable partition
            (original 1) retained anchor initial final bits) := by
      funext bits
      exact caiFuOneBlockContractedTable_normalized
        partition (original 0) (original 1) b
        retained anchor initial final bits
    dsimp [secondRow]
    rw [htable, hinner,
      caiFuFiniteBlockTailUnary_normalized]
    rfl
  exact caiFuRecoveredBinaryCore_of_contractions
    a b hab
    (caiFuPhysicalBinaryCore partition original retained
      anchor initial final)
    firstRow secondRow hfirstRow hsecondRow
    originalBit retainedBit

/-- In the compatible-type branch, a non-product original
signature yields an actual two-port weighted contraction that is
outside the official binary product-type class. -/
theorem caiFuCompatibleTypes_physicalBinaryNonproduct
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (first second third : (Port → Fin 2) → P.K)
    (a b c : P.K)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits +
        a * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits +
        b * original 1 bits)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hthirdNonzero : ∃ bits, third bits ≠ 0)
    (hfirstSecond : CaiFuCompatibleType first second)
    (hfirstThird : CaiFuCompatibleType first third)
    (hsecondThird : CaiFuCompatibleType second third)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrelation : ∀ bits : Port → Fin 2,
      (b - a) * third bits =
        (b - c) * first bits +
          (c - a) * second bits)
    {n : ℕ}
    (fullOrder : Fin n ≃ Option Port)
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          original (bits (fullOrder.symm none))
            (fun port => bits
              (fullOrder.symm (some port)))))) :
    ∃ (presentation : CaiFuCommonPartitionPresentation
        first second third)
      (retained : Quotient presentation.partition)
      (anchor : (block : Quotient presentation.partition) →
        caiFuPartitionPorts presentation.partition block)
      (initial final : Quotient presentation.partition → P.K),
      (∀ block,
        (initial block = a ∨ initial block = b ∨
          initial block = c) ∧
        initial block ≠ 0 ∧
        (final block = a ∨ final block = b ∨
          final block = c)) ∧
      ¬ FixedLanguageProductType P
        (SymPlGH.Problem.GraphMatrix.matrixLanguage
          (caiFuPhysicalBinaryCore presentation.partition
            original retained anchor initial final)) := by
  obtain ⟨presentation, retained, anchor,
    initial, final, hweights, hbinary⟩ :=
    caiFuCompatibleTypes_binaryNonproduct_withWeights
      P original first second third a b c
      hfirstContraction hsecondContraction
      hfirstNonzero hsecondNonzero hthirdNonzero
      hfirstSecond hfirstThird hsecondThird
      hab hac hbc hrelation fullOrder hnotProduct
  have hmatrix :
      caiFuRecoveredBinaryCore a b
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition first retained
            anchor initial final)
          (anchor retained) 1)
        (caiFuFiniteBlockTailUnary
          (caiFuOneBlockContractedTable
            presentation.partition second retained
            anchor initial final)
          (anchor retained) 1) =
      caiFuPhysicalBinaryCore presentation.partition
        original retained anchor initial final := by
    funext originalBit retainedBit
    exact caiFuRecoveredBinaryCore_eq_physical
      presentation.partition original first second
      a b hab hfirstContraction hsecondContraction
      retained anchor initial final
      originalBit retainedBit
  rw [hmatrix] at hbinary
  exact ⟨presentation, retained, anchor,
    initial, final, hweights, hbinary⟩

end SymPlGH.Bridge
