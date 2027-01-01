module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeContractionPreparation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatibleActualClosure
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleActualShrink
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernaryFromActual

/-!
# Iterating Cai–Fu's physical high-arity descent

The one-step theorem preserves actual planar realization and the
official non-product obstruction. Stronger arities therefore descend
to a non-product actual ternary table or an actual non-product binary
matrix after finitely many steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- The singleton language of the generated ternary tensor has the
same product-type predicate in both checked singleton encodings. -/
theorem caiFuBinaryTernary_oneTable_productType_iff
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K) :
    FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuBinaryTernarySignature matrix).table) ↔
      FixedLanguageProductType P
        (languageOfList
          [caiFuBinaryTernarySignature matrix]) := by
  simp [FixedLanguageProductType, caiFuOneTableLanguage,
    languageOfList, mul_assoc]
  rfl

end SymPlGH.Bridge
