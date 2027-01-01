module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710SourceCast
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalRows

/-!
# Exact numeric value of the Cai–Fu Corollary 7.10 leaf query

The Corollary 7.6 printer is reused with parameter zero. This proof
identifies the numeric value against an arbitrary single ternary source
signature, including either symmetric parity signature.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K]

/-- One printed four-row block has the exact scaled source weight for
every assignment to the numeric variables. -/
theorem caiFuCor710RawBlock_weight
    (source table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (choice : Fin 3 → Fin 4) (scale : K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu imaginary (choice port)) =
          scale * source bits)
    (variableCount : ℕ) (item : RawConstraint)
    (hitem : item.WellFormed
      (caiFuOneTableLanguage source).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ((caiFuCor76RawBlock choice item).map fun output =>
      output.weightAt (caiFuCor76TargetLanguage table imaginary)
        variableCount assignment).prod =
      scale *
        item.weightAt (caiFuOneTableLanguage source)
          variableCount assignment := by
  have hlength : item.scope.length = 3 := by
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hitem.scopeLength
  obtain ⟨a, b, c, hscope⟩ := List.length_eq_three.mp hlength
  have hlabel : item.label = 0 := by
    have hlt := hitem.label_lt
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hlt
  cases item with
  | mk label scope =>
    dsimp at hscope hlabel
    subst label
    subst scope
    have ha : a < variableCount := hitem.variables_lt a (by simp)
    have hb : b < variableCount := hitem.variables_lt b (by simp)
    have hc : c < variableCount := hitem.variables_lt c (by simp)
    let target := caiFuCor76TargetLanguage table imaginary
    have hblock := caiFuCor76RawBlock_wellFormed
      table imaginary choice variableCount
      { label := 0, scope := [a, b, c] } hitem
    have h0 : (⟨0, [a, b, c]⟩ : RawConstraint).WellFormed
        target.toIndexedArityFamily variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    have h1 : (⟨caiFuCor76UnaryLabel (choice 0), [a]⟩ :
        RawConstraint).WellFormed target.toIndexedArityFamily
        variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    have h2 : (⟨caiFuCor76UnaryLabel (choice 1), [b]⟩ :
        RawConstraint).WellFormed target.toIndexedArityFamily
        variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    have h3 : (⟨caiFuCor76UnaryLabel (choice 2), [c]⟩ :
        RawConstraint).WellFormed target.toIndexedArityFamily
        variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    simp only [caiFuCor76RawBlock, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    dsimp only [List.take, List.drop]
    rw [RawConstraint.weightAt_checked target variableCount
        { label := 0, scope := [a, b, c] } h0 assignment,
      RawConstraint.weightAt_checked target variableCount
        { label := caiFuCor76UnaryLabel (choice 0), scope := [a] }
        h1 assignment,
      RawConstraint.weightAt_checked target variableCount
        { label := caiFuCor76UnaryLabel (choice 1), scope := [b] }
        h2 assignment,
      RawConstraint.weightAt_checked target variableCount
        { label := caiFuCor76UnaryLabel (choice 2), scope := [c] }
        h3 assignment,
      RawConstraint.weightAt_checked
        (caiFuOneTableLanguage source)
        variableCount { label := 0, scope := [a, b, c] }
        hitem assignment]
    dsimp only [RawConstraint.label, RawConstraint.scope] at *
    dsimp only [target] at *
    have hunary (ch : Fin 4) (site : ℕ)
        (hsite : site < variableCount)
        (hrow : (⟨caiFuCor76UnaryLabel ch, [site]⟩ :
          RawConstraint).WellFormed
            target.toIndexedArityFamily variableCount) :
        target.signature ⟨caiFuCor76UnaryLabel ch, hrow.label_lt⟩
            (fun port => assignment
              (Encoding.Table.boundedEntry [site]
                hrow.scopeLength hrow.variables_lt port)) =
          (if assignment ⟨site, hsite⟩ = 0 then 1 else
            caiFuCor76Menu imaginary ch) := by
      change (if assignment ⟨site, hsite⟩ = 0 then 1 else
        caiFuCor76Menu imaginary ch) = _
      rfl
    rw [hunary (choice 0) a ha h1,
      hunary (choice 1) b hb h2,
      hunary (choice 2) c hc h3]
    let bits : Fin 3 → Fin 2 :=
      ![assignment ⟨a, ha⟩, assignment ⟨b, hb⟩,
        assignment ⟨c, hc⟩]
    have htargetBits :
        (fun port : Fin 3 => assignment
          (Encoding.Table.boundedEntry [a, b, c]
            h0.scopeLength h0.variables_lt port)) = bits := by
      funext port
      fin_cases port <;>
        simp [bits, Encoding.Table.boundedEntry,
          Encoding.Table.entry]
    have hsourceBits :
        (fun port : Fin 3 => assignment
          (Encoding.Table.boundedEntry [a, b, c]
            hitem.scopeLength hitem.variables_lt port)) = bits := by
      funext port
      fin_cases port <;>
        simp [bits, Encoding.Table.boundedEntry,
          Encoding.Table.entry]
    change table (fun port : Fin 3 => assignment
        (Encoding.Table.boundedEntry [a, b, c]
          h0.scopeLength h0.variables_lt port)) *
        ((if assignment ⟨a, ha⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 0)) *
          ((if assignment ⟨b, hb⟩ = 0 then 1 else
              caiFuCor76Menu imaginary (choice 1)) *
            (if assignment ⟨c, hc⟩ = 0 then 1 else
              caiFuCor76Menu imaginary (choice 2)))) =
      scale * source
        (fun port : Fin 3 => assignment
          (Encoding.Table.boundedEntry [a, b, c]
            hitem.scopeLength hitem.variables_lt port))
    rw [htargetBits, hsourceBits]
    have hh := hscale bits
    rw [Fin.prod_univ_three] at hh
    change table bits *
        (((if assignment ⟨a, ha⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 0)) *
          (if assignment ⟨b, hb⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 1))) *
          (if assignment ⟨c, hc⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 2))) =
        scale * source bits at hh
    simpa only [mul_assoc] using hh

end SymPlGH.Bridge
