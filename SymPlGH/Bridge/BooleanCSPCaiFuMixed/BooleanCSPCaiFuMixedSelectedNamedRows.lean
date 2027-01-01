module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedPlanarValid

/-!
# Named fixed-language labels for selective exceptional leaves

A named original ternary row replaces each exceptional ternary, and
three named original unary rows are appended at its ordered ports.
The proof retains every ordinary row, including nullary constraints
and repeated scope variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Only fixed arity data are needed to certify the printed target
language. Exact table values and scalar correction are separate. -/
structure CaiFuMixedSelectedNamedRows (P : Presentation 2) where
  ternary : Fin P.palette.right.length
  ternaryArity : (P.palette.right.get ternary).arity = 3
  unary : Fin 3 → Fin P.palette.right.length
  unaryArity : ∀ port, (P.palette.right.get (unary port)).arity = 1

/-- Every output numeric row uses an original right-language label
at exactly its stated arity and keeps all scope variables in bounds. -/
theorem CaiFuMixedSelectedNamedRows.rewrite_wellFormed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedSelectedRawRewrite P.palette.right.length
      resources.ternary.val (fun port => (resources.unary port).val)
      input.val.1).WellFormed
        (languageOfList P.palette.right).toIndexedArityFamily := by
  let source := input.val.1
  let checked : CheckedRawCSP (caiFuCor76MixedLanguage P table) :=
    ⟨source, input.property.wellFormed⟩
  constructor
  intro row hrow
  simp only [caiFuMixedSelectedRawRewrite, List.mem_append] at hrow
  rcases hrow with hold | hnew
  · obtain ⟨item, hitem, heq⟩ := List.mem_map.mp hold
    by_cases hselected : item.label = P.palette.right.length
    · have hw := (input.property.wellFormed.constraintWellFormed
        item hitem)
      have hscope := caiFuMixedSelected_sourceExceptionalArity
        P table input item hitem hselected
      subst row
      simp only [ite_eq_left hselected]
      refine ⟨by simpa [languageOfList] using
        resources.ternary.isLt, ?_, ?_⟩
      · simpa [languageOfList] using hscope.trans
          resources.ternaryArity.symm
      · intro value hvalue
        exact hw.variables_lt value hvalue
    · subst row
      simp only [ite_eq_right hselected]
      exact caiFuMixedRaw_ordinary_wellFormed P table checked
        item hitem hselected 0
  · obtain ⟨item, hitem, hrowBlock⟩ := List.mem_flatMap.mp hnew
    have hpair := List.mem_filter.mp hitem
    have hsource : item ∈ source.constraints := hpair.1
    have hselected : item.label = P.palette.right.length := by
      simpa using hpair.2
    have hw := input.property.wellFormed.constraintWellFormed
      item hsource
    have hthree := caiFuMixedSelected_sourceExceptionalArity
      P table input item hsource hselected
    obtain ⟨a, b, c, hscope⟩ := List.length_eq_three.mp hthree
    cases item with
    | mk label scope =>
        dsimp at hscope
        subst scope
        have ha : a < source.variableCount :=
          hw.variables_lt a (by simp)
        have hb : b < source.variableCount :=
          hw.variables_lt b (by simp)
        have hc : c < source.variableCount :=
          hw.variables_lt c (by simp)
        simp [caiFuMixedSelectedUnaryBlock] at hrowBlock
        rcases hrowBlock with hrow | hrow | hrow
        · subst row
          refine ⟨by simpa [languageOfList] using
            (resources.unary 0).isLt, ?_, ?_⟩
          · simpa [languageOfList] using
              (resources.unaryArity 0).symm
          · intro value hvalue
            simp only [List.mem_singleton] at hvalue
            subst value
            simpa [source] using ha
        · subst row
          refine ⟨by simpa [languageOfList] using
            (resources.unary 1).isLt, ?_, ?_⟩
          · simpa [languageOfList] using
              (resources.unaryArity 1).symm
          · intro value hvalue
            simp only [List.mem_singleton] at hvalue
            subst value
            simpa [source] using hb
        · subst row
          refine ⟨by simpa [languageOfList] using
            (resources.unary 2).isLt, ?_, ?_⟩
          · simpa [languageOfList] using
              (resources.unaryArity 2).symm
          · intro value hvalue
            simp only [List.mem_singleton] at hvalue
            subst value
            simpa [source] using hc

/-- Named original target rows make the paid selected-leaf output a
complete certified planar CSP incidence source. -/
theorem CaiFuMixedSelectedNamedRows.target_valid
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    RawPlanarIncidenceValid P (languageOfList P.palette.right)
      (caiFuMixedSelectedRawRewrite P.palette.right.length
          resources.ternary.val
          (fun port => (resources.unary port).val) input.val.1,
        caiFuMixedSelectedLeafCode input.val.1 input.val.2
          P.palette.right.length) :=
  caiFuMixedSelectedLeafCode_valid_of_wellFormed
    P table (languageOfList P.palette.right) input
    resources.ternary.val (fun port => (resources.unary port).val)
    (resources.rewrite_wellFormed P table input)

end SymPlGH.Bridge
