module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentationProductType

/-!
# Cai–Fu Theorem 3.5: binary obstruction in the compatible case

The preceding full-signature assembly has a useful contrapositive.
If an original signature outside product type has three nonzero,
pairwise compatible unary contractions in product type, the checked
common-partition shrinking produces an actual binary table outside
product type. This is the structural obstruction used before the
physical binary-to-symmetric ternary gadget of Lemma 3.3.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A non-product original signature with three compatible
product-type contractions has a non-product binary core after the
physical common-block shrink. The source unaries and the local
support structure determine the contraction weights; no binary
nonmembership is assumed. -/
theorem caiFuCompatibleTypes_binaryNonproduct_withWeights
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
          (caiFuRecoveredBinaryCore a b
            (caiFuFiniteBlockTailUnary
              (caiFuOneBlockContractedTable
                presentation.partition first retained
                anchor initial final)
              (anchor retained) 1)
            (caiFuFiniteBlockTailUnary
              (caiFuOneBlockContractedTable
                presentation.partition second retained
                anchor initial final)
              (anchor retained) 1))) := by
  classical
  let tailOrder : Fin (Fintype.card Port) ≃ Port :=
    (Fintype.equivFin Port).symm
  have hglobalIndependent :
      CaiFuTablePairIndependent first second :=
    caiFuNonproductContractions_independent
      P original first second a b hab
      hfirstContraction hsecondContraction
      hfirstNonzero hfirstSecond
      tailOrder fullOrder hnotProduct
  obtain ⟨presentation, retained,
    hretainedIndependent, hunique,
    anchor, initial, final, hweights,
    hfirstScalar, hsecondScalar⟩ :=
    caiFuCompatibleTypes_prepareUniqueBlockShrink
      first second third
      hfirstNonzero hsecondNonzero hthirdNonzero
      hfirstSecond hfirstThird hsecondThird
      hglobalIndependent a b c hab hac hbc hrelation
  obtain ⟨ratio, hratio⟩ :=
    presentation.other_factors_proportional
      hfirstNonzero retained hunique
  refine ⟨presentation, retained,
    anchor, initial, final, hweights, ?_⟩
  intro hphysicalProduct
  apply hnotProduct
  let localOrder :
      Fin (Fintype.card
        (Option (caiFuPartitionPorts
          presentation.partition retained))) ≃
        Option (caiFuPartitionPorts
          presentation.partition retained) :=
    (Fintype.equivFin _).symm
  exact presentation.originalProductType_of_physicalBinary
    P original a b hab
    hfirstContraction hsecondContraction
    hfirstNonzero hsecondNonzero
    retained hretainedIndependent ratio hratio
    anchor initial final
    hfirstScalar hsecondScalar
    localOrder fullOrder hphysicalProduct

end SymPlGH.Bridge
