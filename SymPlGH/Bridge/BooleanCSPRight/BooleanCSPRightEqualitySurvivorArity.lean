module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySurvivorRange
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity

/-!
# Arity of surviving right rows after EQ₂ deletion

The selected right row contains the only occurrences of its two
physical edge IDs. Hence filtering those IDs from every other right
row changes no row length, including nullary rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem filterMap_length_of_all_some
    {α β : Type*} (ports : List α) (f : α → Option β)
    (h : ∀ edge ∈ ports, f edge ≠ none) :
    (ports.filterMap f).length = ports.length := by
  induction ports with
  | nil => rfl
  | cons edge rest ih =>
      have hedge := h edge (by simp)
      have hrest : ∀ e ∈ rest, f e ≠ none := by
        intro e he
        exact h e (by simp [he])
      cases hf : f edge with
      | none => exact False.elim (hedge hf)
      | some value =>
          simp only [List.filterMap_cons, hf, List.length_cons]
          exact congrArg (· + 1) (ih hrest)

/-- Two different right rows of a right-major code cannot share any
physical edge. This statement tracks row positions, so equal row
labels and repeated CSP variables cause no ambiguity. -/
theorem rawRightRows_disjoint_of_rightMajor
    (base : RawCode)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (first second : Fin base.right.length)
    (hne : first ≠ second) :
    List.Disjoint (base.right.get first).ports
      (base.right.get second).ports := by
  have hnodup : (sidePorts base.right).Nodup := by
    apply List.Nodup.of_map Fin.val
    rw [hword]
    exact List.nodup_range
  have hpair : (base.right.map Row.ports).Pairwise List.Disjoint := by
    have h := (List.nodup_flatten).mp
      (show (base.right.map Row.ports).flatten.Nodup by
        simpa [sidePorts, List.flatMap_def] using hnodup)
    exact h.2
  have hfirst : first.val < (base.right.map Row.ports).length := by
    simp
  have hsecond : second.val < (base.right.map Row.ports).length := by
    simp
  by_cases hlt : first.val < second.val
  · have hdis := hpair.rel_get_of_lt
      (a := (⟨first.val, hfirst⟩ : Fin (base.right.map Row.ports).length))
      (b := (⟨second.val, hsecond⟩ : Fin (base.right.map Row.ports).length))
      (show (⟨first.val, hfirst⟩ : Fin (base.right.map Row.ports).length) <
        ⟨second.val, hsecond⟩ by simpa using hlt)
    simpa [List.get_eq_getElem] using hdis
  · have hlt' : second.val < first.val := by
      have hv : first.val ≠ second.val := fun heq => hne (Fin.ext heq)
      omega
    have hdis := hpair.rel_get_of_lt
      (a := (⟨second.val, hsecond⟩ : Fin (base.right.map Row.ports).length))
      (b := (⟨first.val, hfirst⟩ : Fin (base.right.map Row.ports).length))
      (show (⟨second.val, hsecond⟩ : Fin (base.right.map Row.ports).length) <
        ⟨first.val, hfirst⟩ by simpa using hlt')
    simpa [List.get_eq_getElem] using hdis.symm

/-- Every row except the selected right EQ₂ row keeps its original
arity under the canonical two-edge survivor renaming. -/
theorem rightEqualityOtherRightRow_arity
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected other : Fin base.right.length)
    (hne : other ≠ selected)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hports : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1]) :
    (rightEqualitySurvivingPorts base.edgeCount blockStart hbinary
      (base.right.get other).ports).length =
        (base.right.get other).ports.length := by
  have hdis := rawRightRows_disjoint_of_rightMajor base
    hword other selected hne
  have hfirst : (⟨blockStart, by omega⟩ : Fin base.edgeCount) ∈
      (base.right.get selected).ports := by
    have hval : blockStart ∈
        (base.right.get selected).ports.map Fin.val := by
      rw [hports]
      simp
    obtain ⟨edge, he, hv⟩ := List.mem_map.mp hval
    have heq : edge = ⟨blockStart, by omega⟩ := Fin.ext hv
    simpa only [heq] using he
  have hsecond : (⟨blockStart + 1, hbinary⟩ : Fin base.edgeCount) ∈
      (base.right.get selected).ports := by
    have hval : blockStart + 1 ∈
        (base.right.get selected).ports.map Fin.val := by
      rw [hports]
      simp
    obtain ⟨edge, he, hv⟩ := List.mem_map.mp hval
    have heq : edge = ⟨blockStart + 1, hbinary⟩ := Fin.ext hv
    simpa only [heq] using he
  apply filterMap_length_of_all_some
  intro edge hedge
  have hneFirst : edge.val ≠ blockStart := by
    intro hv
    have heq : edge = ⟨blockStart, by omega⟩ := Fin.ext hv
    exact (List.disjoint_left.mp hdis) hedge (heq ▸ hfirst)
  have hneSecond : edge.val ≠ blockStart + 1 := by
    intro hv
    have heq : edge = ⟨blockStart + 1, hbinary⟩ := Fin.ext hv
    exact (List.disjoint_left.mp hdis) hedge (heq ▸ hsecond)
  simp [rightEqualitySurvivingPort, hneFirst, hneSecond]

/-- The right-row arity list of the physical splice is exactly the
old arity list with the selected equality row removed. -/
theorem rightEqualitySpliceRightRows_arity
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (hword : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (hports : (base.right.get selected).ports.map Fin.val =
      [blockStart, blockStart + 1]) :
    (rightEqualitySpliceRightRows base blockStart hbinary selected).map
      (fun row => row.ports.length) =
    (base.right.eraseIdx selected.val).map
      (fun row => row.ports.length) := by
  simp only [rightEqualitySpliceRightRows, List.map_map]
  apply List.map_congr_left
  intro row hmem
  obtain ⟨index, hi, hne, hrow⟩ :=
    List.mem_eraseIdx_iff_getElem.mp hmem
  let other : Fin base.right.length := ⟨index, hi⟩
  have hother : other ≠ selected := by
    intro heq
    exact hne (congrArg Fin.val heq)
  simpa [rightEqualitySurvivingRow, other, hrow] using
    rightEqualityOtherRightRow_arity base blockStart hbinary
      selected other hother hword hports

/-- Both physical output branches have exactly the corresponding
numeric CSP's ordered constraint arities, even with nullary or
repeated-variable rows. -/
theorem FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_rightArity
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (first second : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [first.val, second.val]) :
    (input.spliceEqualityCode P language selected first second hscope).right.map
      (fun row => row.ports.length) =
    (input.val.1.eraseEqualityKeepSlot selected first second).constraints.map
      (fun item => item.scope.length) := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  have hword : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount := by
    simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using
      input.source_right_port_word P language
  have hphysical := rightEqualitySpliceRightRows_arity raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected first second hscope) row hword
    (input.selected_equality_right_ports P language
      selected first second hscope)
  have hsource := input.rightPortCounts_eq_scopeLengths P language
  change (rightEqualitySpliceRightRows raw
      (input.val.1.scopePrefixCount selected)
      (input.selectedEquality_secondEdgeBound P language
        selected first second hscope) row).map
      (fun row => row.ports.length) = _
  rw [hphysical]
  have hsource' := congrArg
    (fun xs : List ℕ => xs.eraseIdx selected.val) hsource
  simp only [List.eraseIdx_map] at hsource'
  simpa [raw, row, RawInstance.eraseEqualityKeepSlot, List.map_map,
    Function.comp_def,
    RawConstraint.redirectVariable_scope_length] using
    hsource'

/-- The right rows of the self-erase code have the scope lengths of the constraints of the instance
    with the equality erased. -/
theorem FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_rightArity
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language)
    (selected : Fin input.val.1.constraints.length)
    (vertex : Fin input.val.1.variableCount)
    (hscope : (input.val.1.constraints.get selected).scope =
      [vertex.val, vertex.val]) :
    (input.selfEraseEqualityCode P language selected vertex hscope).right.map
      (fun row => row.ports.length) =
    (input.val.1.eraseEqualityKeepSlot selected vertex vertex).constraints.map
      (fun item => item.scope.length) := by
  let raw := input.val.2
  let row : Fin raw.right.length :=
    ⟨selected.val, by rw [(input.rowCounts P language).2]; exact selected.isLt⟩
  have hword : (sidePorts raw.right).map Fin.val =
      List.range raw.edgeCount := by
    simpa [sidePorts, List.flatMap_def, List.map_flatten,
      List.map_map, Function.comp_def] using
      input.source_right_port_word P language
  have hphysical := rightEqualitySpliceRightRows_arity raw
    (input.val.1.scopePrefixCount selected)
    (input.selectedEquality_secondEdgeBound P language
      selected vertex vertex hscope) row hword
    (input.selected_equality_right_ports P language
      selected vertex vertex hscope)
  change (rightEqualitySpliceRightRows raw
      (input.val.1.scopePrefixCount selected)
      (input.selectedEquality_secondEdgeBound P language
        selected vertex vertex hscope) row).map
      (fun row => row.ports.length) = _
  rw [hphysical]
  have hsource := input.rightPortCounts_eq_scopeLengths P language
  have hsource' := congrArg
    (fun xs : List ℕ => xs.eraseIdx selected.val) hsource
  simp only [List.eraseIdx_map] at hsource'
  simpa [raw, row, RawInstance.eraseEqualityKeepSlot, List.map_map,
    Function.comp_def,
    RawConstraint.redirectVariable_scope_length] using
    hsource'

end SymPlGH.Bridge
