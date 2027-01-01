module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFirstRawScanProgram
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeSelf

/-!
# Exact value of one selected EQ₂ row

The numeric scanner keeps every variable slot. A distinct-endpoint
fusion consequently creates one isolated Boolean slot and multiplies
the partition value by two. Erasing a self-equality row has factor
one. Both laws hold with nullary and repeated surviving rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type}

/-- At a successful first-label scan, the selected physical right row
has exactly the requested numeric language label. -/
theorem rightEqualityFirstRawIndex_selectedLabel
    (code : RawInstance) (equalityLabel : ℕ)
    (hfound : rightEqualityFirstRawIndex equalityLabel code <
      code.constraints.length) :
    (code.constraints.get
      ⟨rightEqualityFirstRawIndex equalityLabel code, hfound⟩).label =
        equalityLabel := by
  have hmember : equalityLabel ∈
      code.constraints.map RawConstraint.label := by
    apply List.idxOf_lt_length_iff.mp
    simpa [rightEqualityFirstRawIndex] using hfound
  have hfound' :
      (code.constraints.map RawConstraint.label).idxOf equalityLabel <
        (code.constraints.map RawConstraint.label).length := by
    simpa [rightEqualityFirstRawIndex] using hfound
  have hread := List.getElem_idxOf
    (x := equalityLabel) (xs := code.constraints.map RawConstraint.label)
      hfound'
  rw [List.getElem_map] at hread
  exact hread

/-- The literal binary label determines two in-range ordered source
variables, even when both ports name the same variable. -/
theorem rightEqualityFirstRawIndex_binaryScope
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (equalityLabel : Fin L.signatureCount)
    (hbinary : L.arity equalityLabel = 2)
    (hfound : rightEqualityFirstRawIndex equalityLabel.val code <
      code.constraints.length) :
    ∃ first second : Fin code.variableCount,
      (code.constraints.get
        ⟨rightEqualityFirstRawIndex equalityLabel.val code,
          hfound⟩).scope = [first.val, second.val] ∧
      rightEqualitySelectedEndpoints
        (rightEqualityFirstRawIndex equalityLabel.val code) code =
          (first.val, second.val) := by
  let selected : Fin code.constraints.length :=
    ⟨rightEqualityFirstRawIndex equalityLabel.val code, hfound⟩
  have hlabel := rightEqualityFirstRawIndex_selectedLabel code
    equalityLabel.val hfound
  have htyped : code.labelAt hwell selected = equalityLabel :=
    Fin.ext hlabel
  have hlocal := code.constraint_at_well_formed hwell selected
  have hlength : (code.constraints.get selected).scope.length = 2 := by
    calc
      _ = L.arity (code.labelAt hwell selected) := hlocal.scopeLength
      _ = L.arity equalityLabel := by rw [htyped]
      _ = 2 := hbinary
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlength
  have hab' : code.constraints[selected.val].scope = [a, b] := by
    simpa [List.get_eq_getElem] using hab
  have ha : a < code.variableCount :=
    hlocal.variables_lt a (by
      change a ∈ (code.constraints.get selected).scope
      change a ∈ code.constraints[selected.val].scope
      simp [hab'])
  have hb : b < code.variableCount :=
    hlocal.variables_lt b (by
      change b ∈ (code.constraints.get selected).scope
      change b ∈ code.constraints[selected.val].scope
      simp [hab'])
  let first : Fin code.variableCount := ⟨a, ha⟩
  let second : Fin code.variableCount := ⟨b, hb⟩
  exact ⟨first, second, hab,
    rightEqualitySelectedEndpoints_checked code selected
      first second hab⟩

/-- Surviving rows of one well-formed raw CSP remain well-formed before
their variable names are redirected. -/
theorem rightEquality_survivors_wellFormed
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (selected : Fin code.constraints.length) :
    ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed L.toIndexedArityFamily code.variableCount := by
  intro item hitem
  exact hwell.constraintWellFormed item
    (List.mem_of_mem_eraseIdx hitem)

variable [CommSemiring K]

/-- A fixed right language symbol with the literal ordered unit EQ₂
table. Its numeric label is scanned without reading this certificate. -/
structure RightEqualityLiteralData (L : WeightedLanguage K 2) where
  label : Fin L.signatureCount
  binary : L.arity label = 2
  table : ∀ bits : Fin 2 → Fin 2,
    L.signature label (fun port => bits (Fin.cast binary port)) =
      (if bits 0 = bits 1 then 1 else 0 : K)

/-- A source-language-preserving numeric EQ₂ deletion has the exact
factor two when the ordered endpoints are distinct. -/
theorem rightEqualityRawMergeProgram_literalDistinct_value
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hne : first ≠ second)
    (hscope : (code.constraints.get selected).scope =
      [first.val, second.val])
    (hbinary : L.arity
      ⟨(code.constraints.get selected).label,
        (code.constraint_at_well_formed hwell selected).label_lt⟩ = 2)
    (htable : ∀ bits : Fin 2 → Fin 2,
      L.signature
        ⟨(code.constraints.get selected).label,
          (code.constraint_at_well_formed hwell selected).label_lt⟩
        (fun port => bits (Fin.cast hbinary port)) =
          (if bits 0 = bits 1 then 1 else 0 : K)) :
    ((rightEqualityRawMergeProgram.run
        ((selected.val, (first.val, second.val)), code)).denoteWeighted L
      (by rw [rightEqualityRawMergeProgram_checked]
          exact code.eraseEqualityKeepSlot_wellFormed
            L.toIndexedArityFamily selected first second
            (rightEquality_survivors_wellFormed L code hwell selected))).partitionFunction =
      (2 : K) * (code.denoteWeighted L hwell).partitionFunction := by
  exact rightEqualityRawMergeProgram_partitionFunction_literalRow
    L L code hwell selected first second hne
    (rightEquality_survivors_wellFormed L code hwell selected)
    (by intro _ _ _; rfl) hscope hbinary htable

/-- A selected self-equality is a unit local factor; erasing it does
not create an additional free Boolean variable. -/
theorem rightEqualityRawMergeProgram_literalSelf_value
    (L : WeightedLanguage K 2) (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (vertex : Fin code.variableCount)
    (hscope : (code.constraints.get selected).scope =
      [vertex.val, vertex.val])
    (hbinary : L.arity
      ⟨(code.constraints.get selected).label,
        (code.constraint_at_well_formed hwell selected).label_lt⟩ = 2)
    (htable : ∀ bits : Fin 2 → Fin 2,
      L.signature
        ⟨(code.constraints.get selected).label,
          (code.constraint_at_well_formed hwell selected).label_lt⟩
        (fun port => bits (Fin.cast hbinary port)) =
          (if bits 0 = bits 1 then 1 else 0 : K)) :
    ((rightEqualityRawMergeProgram.run
        ((selected.val, (vertex.val, vertex.val)), code)).denoteWeighted L
      (by rw [rightEqualityRawMergeProgram_checked]
          exact code.eraseEqualityKeepSlot_wellFormed
            L.toIndexedArityFamily selected vertex vertex
            (rightEquality_survivors_wellFormed L code hwell selected))).partitionFunction =
      (code.denoteWeighted L hwell).partitionFunction := by
  exact rightEqualityRawMergeProgram_partitionFunction_literalSelf
    L L code hwell selected vertex
    (rightEquality_survivors_wellFormed L code hwell selected)
    (by intro _ _ _; rfl) hscope hbinary htable

/-- Every successful first-label scan has an exact one-step
partition-value law. The Boolean marker is true only for two distinct
numeric variables, when the retained slot contributes a factor two. -/
theorem rightEqualityFirstRawNumericStep_value
    (L : WeightedLanguage K 2) (data : RightEqualityLiteralData L)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (hfound : rightEqualityFirstRawIndex data.label.val code <
      code.constraints.length) :
    let result := rightEqualityFirstRawNumericStep data.label.val code
    ∃ hresult : result.1.WellFormed L.toIndexedArityFamily,
      (result.1.denoteWeighted L hresult).partitionFunction =
        (if result.2 then (2 : K) else 1) *
          (code.denoteWeighted L hwell).partitionFunction := by
  obtain ⟨first, second, hscope, hread⟩ :=
    rightEqualityFirstRawIndex_binaryScope L code hwell
      data.label data.binary hfound
  let selected : Fin code.constraints.length :=
    ⟨rightEqualityFirstRawIndex data.label.val code, hfound⟩
  have hlabel : code.labelAt hwell selected = data.label :=
    Fin.ext (rightEqualityFirstRawIndex_selectedLabel code
      data.label.val hfound)
  have hbinary : L.arity
      ⟨(code.constraints.get selected).label,
        (code.constraint_at_well_formed hwell selected).label_lt⟩ = 2 := by
    change L.arity (code.labelAt hwell selected) = 2
    rw [hlabel]
    exact data.binary
  have htable : ∀ bits : Fin 2 → Fin 2,
      L.signature
        ⟨(code.constraints.get selected).label,
          (code.constraint_at_well_formed hwell selected).label_lt⟩
        (fun port => bits (Fin.cast hbinary port)) =
          (if bits 0 = bits 1 then 1 else 0 : K) := by
    intro bits
    have hsource : ∀ hb : L.arity data.label = 2,
        L.signature data.label
          (fun port => bits (Fin.cast hb port)) =
            (if bits 0 = bits 1 then 1 else 0 : K) := by
      intro hb
      exact data.table bits
    have htarget : ∀ hb : L.arity (code.labelAt hwell selected) = 2,
        L.signature (code.labelAt hwell selected)
          (fun port => bits (Fin.cast hb port)) =
            (if bits 0 = bits 1 then 1 else 0 : K) :=
      hlabel.symm ▸ hsource
    exact htarget hbinary
  have hstep : rightEqualityFirstRawNumericStep data.label.val code =
      (code.eraseEqualityKeepSlot selected first second,
        decide (first ≠ second)) := by
    simp [rightEqualityFirstRawNumericStep, hfound,
      hread, rightEqualityRawMerge, RawInstance.eraseEqualityKeepSlot,
      selected, Fin.val_inj]
  let hnew := code.eraseEqualityKeepSlot_wellFormed
    L.toIndexedArityFamily selected first second
      (rightEquality_survivors_wellFormed L code hwell selected)
  by_cases hne : first = second
  · subst second
    refine ⟨hstep ▸ hnew, ?_⟩
    simp only [hstep, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, one_mul]
    simpa only [rightEqualityRawMergeProgram_checked] using
      rightEqualityRawMergeProgram_literalSelf_value L code hwell
        selected first hscope hbinary htable
  · refine ⟨hstep ▸ hnew, ?_⟩
    simp only [hstep, ne_eq, hne, not_false_eq_true, decide_true,
      ↓reduceIte]
    simpa only [rightEqualityRawMergeProgram_checked] using
      rightEqualityRawMergeProgram_literalDistinct_value L code hwell
        selected first second hne hscope hbinary htable

end SymPlGH.Bridge
