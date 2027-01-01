module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeProgram

/-!
# Recognizing a selected numeric right EQ₂ row

The two ordered ports of the selected row name the two variables to
fuse. The row's binary table is checked at the fixed language label,
so the general paid merge theorem needs no assignment-wise
semantic equality hypothesis from callers.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Problem

variable {K : Type} [CommSemiring K]

/-- A literal ordered `[first, second]` scope carrying the Boolean
EQ₂ table has exactly the semantic equality indicator. -/
theorem RawConstraint.weightAt_binaryEquality
    (L : WeightedLanguage K 2)
    (variableCount : ℕ) (item : RawConstraint)
    (first second : Fin variableCount)
    (hwell : item.WellFormed L.toIndexedArityFamily variableCount)
    (hscope : item.scope = [first.val, second.val])
    (hbinary : L.arity ⟨item.label, hwell.label_lt⟩ = 2)
    (htable : ∀ bits : Fin 2 → Fin 2,
      L.signature ⟨item.label, hwell.label_lt⟩
        (fun port => bits (Fin.cast hbinary port)) =
          (if bits 0 = bits 1 then 1 else 0 : K))
    (assignment : Fin variableCount → Fin 2) :
    item.weightAt L variableCount assignment =
      (if assignment first = assignment second then 1 else 0 : K) := by
  rw [RawConstraint.weightAt_checked L variableCount item hwell assignment]
  let bits : Fin 2 → Fin 2 := ![assignment first, assignment second]
  have hlocal :
      (fun port : Fin (L.arity ⟨item.label, hwell.label_lt⟩) =>
        assignment (Encoding.Table.boundedEntry item.scope
          hwell.scopeLength hwell.variables_lt port)) =
      (fun port => bits (Fin.cast hbinary port)) := by
    funext port
    have hport : port.val < 2 := by simpa only [hbinary] using port.isLt
    interval_cases h : port.val
    · have hc : Fin.cast hbinary port = 0 := Fin.ext h
      simp [Encoding.Table.boundedEntry, Encoding.Table.entry,
        hscope, bits, h, hc]
    · have hc : Fin.cast hbinary port = 1 := Fin.ext h
      simp [Encoding.Table.boundedEntry, Encoding.Table.entry,
        hscope, bits, h, hc]
  rw [hlocal, htable]
  rfl

end SymPlGH.Problem.CSP

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- A literal foreign EQ₂ row supplies the selected-factor premise
of the paid language-changing fusion theorem. The ordered row scope
determines the two numeric endpoint indices. -/
theorem rightEqualityRawMergeProgram_partitionFunction_literalRow
    {K : Type} [CommSemiring K]
    (foreign original : WeightedLanguage K 2)
    (code : RawInstance)
    (hforeign : code.WellFormed foreign.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hne : first ≠ second)
    (hsurvivor : ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed original.toIndexedArityFamily code.variableCount)
    (hsame : ∀ item ∈ code.constraints.eraseIdx selected.val,
      ∀ assignment : Fin code.variableCount → Fin 2,
        item.weightAt original code.variableCount assignment =
          item.weightAt foreign code.variableCount assignment)
    (hscope : (code.constraints.get selected).scope =
      [first.val, second.val])
    (hbinary : foreign.arity
      ⟨(code.constraints.get selected).label,
        (code.constraint_at_well_formed hforeign selected).label_lt⟩ = 2)
    (htable : ∀ bits : Fin 2 → Fin 2,
      foreign.signature
        ⟨(code.constraints.get selected).label,
          (code.constraint_at_well_formed hforeign selected).label_lt⟩
        (fun port => bits (Fin.cast hbinary port)) =
          (if bits 0 = bits 1 then 1 else 0 : K)) :
    ((rightEqualityRawMergeProgram.run
        ((selected.val, (first.val, second.val)), code)).denoteWeighted original
      (by
        rw [rightEqualityRawMergeProgram_checked]
        exact code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected first second hsurvivor)).partitionFunction =
      (2 : K) * (code.denoteWeighted foreign hforeign).partitionFunction := by
  apply rightEqualityRawMergeProgram_partitionFunction_changeLanguage
    foreign original code hforeign selected first second hne
    hsurvivor hsame
  intro assignment
  exact RawConstraint.weightAt_binaryEquality foreign
    code.variableCount (code.constraints.get selected)
      first second (code.constraint_at_well_formed hforeign selected)
        hscope hbinary htable assignment

end SymPlGH.Bridge
