module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatibleActualBinary

/-!
# Preparing the three product-type contraction case

When three distinct first-port unary contractions of a nonproduct
Boolean table all belong to the official product-type class, none
can vanish and no two can be proportional. The contractions also
satisfy Cai–Fu's exact three-weight linear relation. These are
the common hypotheses of the compatible and incompatible branches.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- If two distinct contractions are product type but the original
table is not, the first contraction cannot vanish: otherwise the
other contraction is a unary tensor factorization of the original. -/
theorem caiFuNonproductContractions_firstNonzero
    (P : Presentation 2)
    {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (first second : (Fin n → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (hfirst : ∀ bits,
      first bits = original 0 bits + a * original 1 bits)
    (hsecond : ∀ bits,
      second bits = original 0 bits + b * original 1 bits)
    (hsecondProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage second))
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin (n + 1) → Fin 2 =>
          original (bits 0)
            (fun port => bits port.succ)))) :
    ∃ bits, first bits ≠ 0 := by
  by_contra hfirstNonzero
  have hzero : ∀ bits, first bits = 0 := by
    intro bits
    by_contra hne
    exact hfirstNonzero ⟨bits, hne⟩
  have hdependent : ∀ bits,
      first bits = (0 : P.K) * second bits := by
    intro bits
    simp [hzero bits]
  have hsecondProduct' : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable
          (Equiv.refl (Fin n)) second)) := by
    have htable : caiFuReindexedTable
        (Equiv.refl (Fin n)) second = second := by
      funext bits
      simp [caiFuReindexedTable]
    rw [htable]
    exact hsecondProduct
  have hfull := caiFuDependentContractions_fullProductType
    P original second first b a 0 hab.symm
    hsecond hfirst hdependent
    (Equiv.refl (Fin n)) (finSuccEquiv n)
    hsecondProduct'
  apply hnotProduct
  simpa only [caiFuFinSucc_sourceTable] using hfull

/-- In the nonproduct branch, two distinct product-type unary
contractions are nonzero and linearly independent. Compatibility
of their primitive decompositions is not needed for this step. -/
theorem caiFuNonproductContractions_pairPrepared
    (P : Presentation 2)
    {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (first second : (Fin n → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (hfirst : ∀ bits,
      first bits = original 0 bits + a * original 1 bits)
    (hsecond : ∀ bits,
      second bits = original 0 bits + b * original 1 bits)
    (hfirstProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage first))
    (hsecondProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage second))
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin (n + 1) → Fin 2 =>
          original (bits 0)
            (fun port => bits port.succ)))) :
    (∃ bits, first bits ≠ 0) ∧
      (∃ bits, second bits ≠ 0) ∧
      CaiFuTablePairIndependent first second := by
  have hfirstNonzero := caiFuNonproductContractions_firstNonzero
    P original first second a b hab
    hfirst hsecond hsecondProduct hnotProduct
  have hsecondNonzero := caiFuNonproductContractions_firstNonzero
    P original second first b a hab.symm
    hsecond hfirst hfirstProduct hnotProduct
  refine ⟨hfirstNonzero, hsecondNonzero, ?_⟩
  by_contra hdependent
  obtain ⟨ratio, hratio⟩ :=
    caiFuTablePair_proportional_of_not_independent
      first second hfirstNonzero hdependent
  have hfirstProduct' : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable
          (Equiv.refl (Fin n)) first)) := by
    have htable : caiFuReindexedTable
        (Equiv.refl (Fin n)) first = first := by
      funext bits
      simp [caiFuReindexedTable]
    rw [htable]
    exact hfirstProduct
  have hfull := caiFuDependentContractions_fullProductType
    P original first second a b ratio hab
    hfirst hsecond hratio
    (Equiv.refl (Fin n)) (finSuccEquiv n)
    hfirstProduct'
  apply hnotProduct
  simpa only [caiFuFinSucc_sourceTable] using hfull

/-- The common hypotheses for Cai–Fu's two high-arity cases
follow from three distinct product-type contractions of one
nonproduct source table. -/
theorem caiFuThreeContractions_prepared
    (P : Presentation 2)
    {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (first second third : (Fin n → Fin 2) → P.K)
    (a b c : P.K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfirst : ∀ bits,
      first bits = original 0 bits + a * original 1 bits)
    (hsecond : ∀ bits,
      second bits = original 0 bits + b * original 1 bits)
    (hthird : ∀ bits,
      third bits = original 0 bits + c * original 1 bits)
    (hfirstProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage first))
    (hsecondProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage second))
    (hthirdProduct : FixedLanguageProductType P
      (caiFuOneTableLanguage third))
    (hnotProduct : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin (n + 1) → Fin 2 =>
          original (bits 0)
            (fun port => bits port.succ)))) :
    (∃ bits, first bits ≠ 0) ∧
      (∃ bits, second bits ≠ 0) ∧
      (∃ bits, third bits ≠ 0) ∧
      CaiFuTablePairIndependent first second ∧
      CaiFuTablePairIndependent first third ∧
      CaiFuTablePairIndependent second third ∧
      (∀ bits : Fin n → Fin 2,
        (b - a) * third bits =
          (b - c) * first bits +
            (c - a) * second bits) := by
  obtain ⟨hfirstNonzero, hsecondNonzero,
    hfirstSecond⟩ := caiFuNonproductContractions_pairPrepared
      P original first second a b hab
      hfirst hsecond hfirstProduct hsecondProduct
      hnotProduct
  obtain ⟨_, hthirdNonzero, hfirstThird⟩ :=
    caiFuNonproductContractions_pairPrepared
      P original first third a c hac
      hfirst hthird hfirstProduct hthirdProduct
      hnotProduct
  obtain ⟨_, _, hsecondThird⟩ :=
    caiFuNonproductContractions_pairPrepared
      P original second third b c hbc
      hsecond hthird hsecondProduct hthirdProduct
      hnotProduct
  refine ⟨hfirstNonzero, hsecondNonzero,
    hthirdNonzero, hfirstSecond, hfirstThird,
    hsecondThird, ?_⟩
  intro bits
  rw [hfirst bits, hsecond bits, hthird bits]
  ring

end SymPlGH.Bridge
