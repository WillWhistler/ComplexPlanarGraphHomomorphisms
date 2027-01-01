module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreePortGeometryShrink

/-!
# Uniform incompatible-type shrink from tail arity three

The three-port whole-versus-discrete proof closes the only boundary
excluded by the former high-arity theorem. In the compatible-geometry
case the earlier support argument already works from three ports;
above three ports the extra-port geometry proof applies.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- For every tail arity at least three, one of three distinct unary
weights preserves both nonzero signatures and their incompatible
Cai–Fu primitive type after deleting a shared port. -/
theorem CaiFuCompatibleType.failure_tailAtLeastThree_threeWeightShrink
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable)
    (hcard : 2 < Fintype.card Port)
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
  by_cases hlarge : 3 < Fintype.card Port
  · exact CaiFuCompatibleType.failure_highArity_threeWeightShrink
      firstP secondP hfirstNonzero hsecondNonzero
      hfailure hlarge first second third
      hfirstSecond hfirstThird hsecondThird
  have hthree : Fintype.card Port = 3 := by omega
  by_cases hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition
  · exact CaiFuCompatibleType.failure_threeWeightShrink
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry hfailure hcard first second third
      hfirstSecond hfirstThird hsecondThird
  · exact caiFuIncompatibleGeometry_threePort_allWeightShrink
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry hthree first second third
      hfirstSecond hfirstThird hsecondThird

/-- The uniformly shrunken pair remains the two prescribed
normalized contractions of one reduced original signature. -/
theorem caiFuIncompatibleContractions_tailAtLeastThree_square
    {K Port : Type} [Field K] [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → K)
    (firstTable secondTable : (Port → Fin 2) → K)
    (firstWeight secondWeight : K)
    (hfirst : ∀ bits, firstTable bits =
      original 0 bits + firstWeight * original 1 bits)
    (hsecond : ∀ bits, secondTable bits =
      original 0 bits + secondWeight * original 1 bits)
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType firstTable secondTable)
    (hcard : 2 < Fintype.card Port)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ removed : Port, ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      let reduced : Fin 2 →
          ({port : Port // port ≠ removed} → Fin 2) → K :=
        fun state => caiFuDeletePortUnary
          (original state) removed weight
      let reducedFirst :=
        caiFuDeletePortUnary firstTable removed weight
      let reducedSecond :=
        caiFuDeletePortUnary secondTable removed weight
      (∃ bits, reducedFirst bits ≠ 0) ∧
      (∃ bits, reducedSecond bits ≠ 0) ∧
      ¬ CaiFuCompatibleType reducedFirst reducedSecond ∧
      (∀ bits, reducedFirst bits =
        reduced 0 bits + firstWeight * reduced 1 bits) ∧
      (∀ bits, reducedSecond bits =
        reduced 0 bits + secondWeight * reduced 1 bits) := by
  obtain ⟨removed, weight, hchoice, hfirstValue,
    hsecondValue, hincompatible⟩ :=
    CaiFuCompatibleType.failure_tailAtLeastThree_threeWeightShrink
      firstP secondP hfirstNonzero hsecondNonzero
      hfailure hcard first second third
      hfirstSecond hfirstThird hsecondThird
  refine ⟨removed, weight, hchoice,
    hfirstValue, hsecondValue, hincompatible, ?_, ?_⟩
  · intro bits
    have htable : firstTable =
        (fun bits => original 0 bits +
          firstWeight * original 1 bits) := by
      funext assignment
      exact hfirst assignment
    rw [htable]
    exact caiFuDeletePortUnary_normalizedContraction
      original firstWeight weight removed bits
  · intro bits
    have htable : secondTable =
        (fun bits => original 0 bits +
          secondWeight * original 1 bits) := by
      funext assignment
      exact hsecond assignment
    rw [htable]
    exact caiFuDeletePortUnary_normalizedContraction
      original secondWeight weight removed bits

/-- The incompatible-type branch of Cai–Fu's arity induction now
includes the first high-arity case: original arity four, with a
three-port tail. Distinct original unary weights may include zero. -/
theorem caiFuIncompatibleContractions_tailAtLeastThree_allWeightShrink
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (firstTable secondTable : (Port → Fin 2) → P.K)
    (firstWeight secondWeight : P.K)
    (hdistinct : firstWeight ≠ secondWeight)
    (hfirst : ∀ bits, firstTable bits =
      original 0 bits + firstWeight * original 1 bits)
    (hsecond : ∀ bits, secondTable bits =
      original 0 bits + secondWeight * original 1 bits)
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable)
    (hcard : 2 < Fintype.card Port)
    (first second third : P.K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ removed : Port, ∃ weight : P.K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      (∃ bits, caiFuDeletePortUnary firstTable
        removed weight bits ≠ 0) ∧
      (∃ bits, caiFuDeletePortUnary secondTable
        removed weight bits ≠ 0) ∧
      ¬ CaiFuCompatibleType
        (caiFuDeletePortUnary firstTable removed weight)
        (caiFuDeletePortUnary secondTable removed weight) ∧
      ∀ {n : ℕ}
        (order : Fin n ≃
          Option {port : Port // port ≠ removed}),
        ¬ FixedLanguageProductType P
          (caiFuOneTableLanguage
            (fun bits : Fin n → Fin 2 =>
              caiFuDeletePortUnary
                (original
                  (bits (order.symm none)))
                removed weight
                (fun port => bits
                  (order.symm (some port))))) := by
  obtain ⟨removed, weight, hchoice,
    hfirstValue, hsecondValue, hincompatible,
    hfirstReduced, hsecondReduced⟩ :=
    caiFuIncompatibleContractions_tailAtLeastThree_square
      original firstTable secondTable
      firstWeight secondWeight hfirst hsecond
      firstP secondP hfirstNonzero hsecondNonzero
      hfailure hcard first second third
      hfirstSecond hfirstThird hsecondThird
  obtain ⟨firstReducedP⟩ :=
    firstP.deletePort_nonzero_hasPrimitivePresentation
      P removed weight hfirstValue
  obtain ⟨secondReducedP⟩ :=
    secondP.deletePort_nonzero_hasPrimitivePresentation
      P removed weight hsecondValue
  refine ⟨removed, weight, hchoice,
    hfirstValue, hsecondValue, hincompatible, ?_⟩
  intro n order
  exact caiFuCurriedIncompatibleAllWeights_notProductType
    P (fun state =>
      caiFuDeletePortUnary (original state)
        removed weight)
    (caiFuDeletePortUnary firstTable removed weight)
    (caiFuDeletePortUnary secondTable removed weight)
    firstWeight secondWeight hdistinct
    hfirstReduced hsecondReduced
    firstReducedP secondReducedP
    hfirstValue hsecondValue hincompatible order

end SymPlGH.Bridge
