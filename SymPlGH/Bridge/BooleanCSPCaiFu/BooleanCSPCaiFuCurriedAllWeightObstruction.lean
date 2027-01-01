module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedCompatibility

/-!
# Curried obstruction at arbitrary distinct unary weights

The first physical port is represented by `none`. The full
distinct-weight Lemma 3.4 applies after deleting this port even
if one normalized weight is zero. The checked retained-port
equivalence transports the incompatible tail types exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Incompatible nonzero tail contractions at distinct normalized
weights rule out a primitive presentation of the curried original,
including when one weight is zero. -/
theorem caiFuCurriedIncompatibleAllWeights_noPrimitivePresentation
    {K Port : Type} [Field K] [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → K)
    (first second : (Port → Fin 2) → K)
    (firstWeight secondWeight : K)
    (hdistinct : firstWeight ≠ secondWeight)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits +
        firstWeight * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits +
        secondWeight * original 1 bits)
    (firstP : CaiFuPrimitivePresentation first)
    (secondP : CaiFuPrimitivePresentation second)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType first second) :
    ¬ Nonempty (CaiFuPrimitivePresentation
      (fun bits : Option Port → Fin 2 =>
        original (bits none)
          (fun port => bits (some port)))) := by
  classical
  let curried : (Option Port → Fin 2) → K :=
    fun bits => original (bits none)
      (fun port => bits (some port))
  let retainedEquiv := caiFuOptionRemainingEquiv Port
  have hfirstTable : caiFuDeletePortUnary curried
      none firstWeight =
      (fun bits : {port : Option Port // port ≠ none} →
          Fin 2 =>
        first (fun port => bits
          (retainedEquiv.symm port))) :=
    caiFuCurriedDeleteNone_eq_reindexed
      original first firstWeight hfirstContraction
  have hsecondTable : caiFuDeletePortUnary curried
      none secondWeight =
      (fun bits : {port : Option Port // port ≠ none} →
          Fin 2 =>
        second (fun port => bits
          (retainedEquiv.symm port))) :=
    caiFuCurriedDeleteNone_eq_reindexed
      original second secondWeight hsecondContraction
  have hfirstValue : ∃ bits,
      caiFuDeletePortUnary curried none
        firstWeight bits ≠ 0 := by
    obtain ⟨bits, hbits⟩ := hfirstNonzero
    refine ⟨fun port => bits (retainedEquiv port), ?_⟩
    rw [hfirstTable]
    simpa [retainedEquiv, caiFuOptionRemainingEquiv]
      using hbits
  have hsecondValue : ∃ bits,
      caiFuDeletePortUnary curried none
        secondWeight bits ≠ 0 := by
    obtain ⟨bits, hbits⟩ := hsecondNonzero
    refine ⟨fun port => bits (retainedEquiv port), ?_⟩
    rw [hsecondTable]
    simpa [retainedEquiv, caiFuOptionRemainingEquiv]
      using hbits
  have hcurriedNonzero : ∃ bits, curried bits ≠ 0 :=
    caiFuDeletePortUnary_nonzero_original
      curried none firstWeight hfirstValue
  have hnewFailure : ¬ CaiFuCompatibleType
      (caiFuDeletePortUnary curried none firstWeight)
      (caiFuDeletePortUnary curried none secondWeight) := by
    rw [hfirstTable, hsecondTable]
    exact CaiFuCompatibleType.failure_reindex
      retainedEquiv firstP secondP
      hfirstNonzero hsecondNonzero hfailure
  rintro ⟨presentation⟩
  apply hnewFailure
  convert presentation.allWeights_compatibleType
    hcurriedNonzero none firstWeight secondWeight
    hdistinct hfirstValue hsecondValue using 1

/-- At any ordering of the curried physical ports, incompatible
nonzero tail contractions at distinct weights certify the original
signature is outside the official product-type class. -/
theorem caiFuCurriedIncompatibleAllWeights_notProductType
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    (original : Fin 2 → (Port → Fin 2) → P.K)
    (first second : (Port → Fin 2) → P.K)
    (firstWeight secondWeight : P.K)
    (hdistinct : firstWeight ≠ secondWeight)
    (hfirstContraction : ∀ bits,
      first bits = original 0 bits +
        firstWeight * original 1 bits)
    (hsecondContraction : ∀ bits,
      second bits = original 0 bits +
        secondWeight * original 1 bits)
    (firstP : CaiFuPrimitivePresentation first)
    (secondP : CaiFuPrimitivePresentation second)
    (hfirstNonzero : ∃ bits, first bits ≠ 0)
    (hsecondNonzero : ∃ bits, second bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType first second)
    {n : ℕ} (fullOrder : Fin n ≃ Option Port) :
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 =>
          original (bits (fullOrder.symm none))
            (fun port => bits
              (fullOrder.symm (some port))))) := by
  classical
  let curried : (Option Port → Fin 2) → P.K :=
    fun bits => original (bits none)
      (fun port => bits (some port))
  have hfirstTable := caiFuCurriedDeleteNone_eq_reindexed
    original first firstWeight hfirstContraction
  have hfirstValue : ∃ remaining,
      caiFuDeletePortUnary curried none
        firstWeight remaining ≠ 0 := by
    obtain ⟨bits, hbits⟩ := hfirstNonzero
    refine ⟨fun port => bits
      ((caiFuOptionRemainingEquiv Port) port), ?_⟩
    rw [hfirstTable]
    simpa [caiFuOptionRemainingEquiv] using hbits
  have hcurriedNonzero : ∃ bits, curried bits ≠ 0 :=
    caiFuDeletePortUnary_nonzero_original
      curried none firstWeight hfirstValue
  have hnoPresentation :=
    caiFuCurriedIncompatibleAllWeights_noPrimitivePresentation
      original first second firstWeight secondWeight
      hdistinct hfirstContraction hsecondContraction
      firstP secondP hfirstNonzero hsecondNonzero
      hfailure
  intro hproduct
  have hordered : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable fullOrder curried)) := by
    have htable :
        caiFuReindexedTable fullOrder curried =
          (fun bits : Fin n → Fin 2 =>
            original (bits (fullOrder.symm none))
              (fun port => bits
                (fullOrder.symm (some port)))) := by
      funext bits
      rfl
    rw [htable]
    exact hproduct
  exact hnoPresentation
    ((caiFuPortOrderProductType_iff_primitivePresentation
      P fullOrder curried hcurriedNonzero).mp hordered)

end SymPlGH.Bridge
