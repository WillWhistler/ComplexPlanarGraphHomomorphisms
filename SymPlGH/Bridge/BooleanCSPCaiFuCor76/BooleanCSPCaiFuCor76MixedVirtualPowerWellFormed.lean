module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerLanguageRows

/-!
# Checked numeric rows after selective virtual unary replacement

All original fixed-language rows and the temporary ternary keep
their literal label and arity. The four virtual unaries have arity
one and are replaced by copies of one named original unary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- Rewriting the old source row preserves its ordered scope and
produces a valid row of the original language plus temporary ternary. -/
theorem caiFuCor76MixedPowerOldRow_wellFormed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (variableCount : ℕ) (row : RawConstraint)
    (hrow : row.WellFormed
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        ).toIndexedArityFamily variableCount) :
    (caiFuCor76MixedPowerOldRow
      P.palette.right.length right.label.val row).WellFormed
        (caiFuCor76MixedLanguage P table).toIndexedArityFamily
          variableCount := by
  by_cases hgt : P.palette.right.length < row.label
  · have hsourceOne := caiFuCor76MixedVirtual_arity_one_of_gt
      P table ω ⟨row.label, hrow.label_lt⟩ hgt
    have hscope : row.scope.length = 1 := by
      exact hrow.scopeLength.trans hsourceOne
    refine ⟨?_, ?_, ?_⟩
    · simp only [caiFuCor76MixedPowerOldRow, hgt,
        ite_eq_left]
      simp [caiFuCor76MixedLanguage,
        caiFuCor710NamedAmbientLanguage, languageOfList]
    · simp only [caiFuCor76MixedPowerOldRow, hgt,
        ite_eq_left]
      rw [hscope]
      exact (caiFuCor76MixedPowerTarget_namedUnary_arity
        P table ω right).symm
    · simpa [caiFuCor76MixedPowerOldRow, hgt] using
        hrow.variables_lt
  · have hle : row.label ≤ P.palette.right.length := Nat.not_lt.mp hgt
    have harity := caiFuCor76MixedVirtual_arity_target_of_le
      P table ω ⟨row.label, hrow.label_lt⟩ hle
    have hscope : row.scope.length =
        (caiFuCor76MixedLanguage P table).arity
          ⟨row.label, by
            simp [caiFuCor76MixedLanguage,
              caiFuCor710NamedAmbientLanguage, languageOfList]
            omega⟩ := hrow.scopeLength.trans harity
    simpa [caiFuCor76MixedPowerOldRow, hgt] using
      (show row.WellFormed
        (caiFuCor76MixedLanguage P table).toIndexedArityFamily
          variableCount from ⟨by
            simp [caiFuCor76MixedLanguage,
              caiFuCor710NamedAmbientLanguage, languageOfList]
            omega, hscope, hrow.variables_lt⟩)

/-- Every newly appended copy has the same singleton scope as its
source virtual unary and the named original right-unary label. -/
theorem caiFuCor76MixedPowerExtraRows_wellFormed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (variableCount : ℕ) (row : RawConstraint)
    (hrow : row.WellFormed
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        ).toIndexedArityFamily variableCount) :
    ∀ extra ∈ caiFuCor76MixedPowerExtraRows
        P.palette.right.length right.label.val row,
      extra.WellFormed
        (caiFuCor76MixedLanguage P table).toIndexedArityFamily
          variableCount := by
  intro extra hextra
  have hgt : P.palette.right.length < row.label := by
    by_contra h
    have hle := Nat.not_lt.mp h
    simp [caiFuCor76MixedPowerExtraRows_nil_of_le
      P.palette.right.length right.label.val row hle] at hextra
  have hsourceOne := caiFuCor76MixedVirtual_arity_one_of_gt
    P table ω ⟨row.label, hrow.label_lt⟩ hgt
  have hscope : row.scope.length = 1 := by
    exact hrow.scopeLength.trans hsourceOne
  have heq : extra =
      { label := right.label.val, scope := row.scope } :=
    (List.mem_replicate.mp hextra).2
  subst extra
  refine ⟨?_, ?_, hrow.variables_lt⟩
  · change right.label.val <
      (caiFuCor76MixedLanguage P table).signatureCount
    simp [caiFuCor76MixedLanguage,
      caiFuCor710NamedAmbientLanguage, languageOfList]
  · change row.scope.length =
      (caiFuCor76MixedLanguage P table).arity
        ⟨right.label.val, _⟩
    rw [hscope]
    exact (caiFuCor76MixedPowerTarget_namedUnary_arity
      P table ω right).symm

/-- The complete numeric power row word is certified against the
fixed original mixed language, including nullary and repeated scopes. -/
theorem caiFuCor76MixedVirtualPowerRewrite_wellFormed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (code : RawInstance)
    (hwell : code.WellFormed
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        ).toIndexedArityFamily) :
    (caiFuCor76MixedVirtualPowerRewrite
      P.palette.right.length right.label.val code).WellFormed
        (caiFuCor76MixedLanguage P table).toIndexedArityFamily := by
  constructor
  intro output hmem
  rcases List.mem_append.mp hmem with hold | hextra
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hold
    exact caiFuCor76MixedPowerOldRow_wellFormed
      P table ω right code.variableCount row
      (hwell.constraintWellFormed row hrow)
  · obtain ⟨row, hrow, hout⟩ := List.mem_flatMap.mp hextra
    exact caiFuCor76MixedPowerExtraRows_wellFormed
      P table ω right code.variableCount row
      (hwell.constraintWellFormed row hrow) output hout

end SymPlGH.Bridge
