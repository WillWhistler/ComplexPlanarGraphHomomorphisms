module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafPlanar
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalRows

/-!
# Numeric rows for a selective exceptional-ternary leaf rewrite

Ordinary rows retain their labels and ordered scopes. Every exceptional
row gets a replacement label at its original position and contributes
three appended unary rows. The three scopes are the original ordered
scope entries, including repeated variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- One unary per ordered port of an exceptional ternary row. -/
def caiFuMixedSelectedUnaryBlock
    (unaryLabels : Fin 3 → ℕ) (item : RawConstraint) :
    List RawConstraint :=
  [{ label := unaryLabels 0, scope := item.scope.take 1 },
   { label := unaryLabels 1, scope := (item.scope.drop 1).take 1 },
   { label := unaryLabels 2, scope := (item.scope.drop 2).take 1 }]

/-- Each selected unary block has three rows. -/
@[simp] theorem caiFuMixedSelectedUnaryBlock_length
    (unaryLabels : Fin 3 → ℕ) (item : RawConstraint) :
    (caiFuMixedSelectedUnaryBlock unaryLabels item).length = 3 := rfl

/-- The scopes of the unary block of a ternary constraint concatenate to its scope. -/
theorem caiFuMixedSelectedUnaryBlock_scopeWord
    (unaryLabels : Fin 3 → ℕ) (item : RawConstraint)
    (hthree : item.scope.length = 3) :
    (caiFuMixedSelectedUnaryBlock unaryLabels item).flatMap
      RawConstraint.scope = item.scope := by
  obtain ⟨a, b, c, heq⟩ := List.length_eq_three.mp hthree
  cases item with
  | mk label scope =>
      dsimp at heq
      subst scope
      rfl

/-- The unary block of a ternary constraint has three unary scopes. -/
theorem caiFuMixedSelectedUnaryBlock_scopeLengths
    (unaryLabels : Fin 3 → ℕ) (item : RawConstraint)
    (hthree : item.scope.length = 3) :
    (caiFuMixedSelectedUnaryBlock unaryLabels item).map
      (fun row => row.scope.length) = [1, 1, 1] := by
  obtain ⟨a, b, c, heq⟩ := List.length_eq_three.mp hthree
  cases item with
  | mk label scope =>
      dsimp at heq
      subst scope
      rfl

/-- A fixed-label numeric rewrite with unchanged ordinary rows and
append-only exceptional unary leaves. -/
def caiFuMixedSelectedRawRewrite
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) (code : RawInstance) : RawInstance where
  variableCount := code.variableCount
  constraints :=
    code.constraints.map (fun item =>
      if item.label = exceptionalLabel then
        { item with label := replacementLabel }
      else item) ++
    (code.constraints.filter fun item =>
      item.label = exceptionalLabel).flatMap
        (caiFuMixedSelectedUnaryBlock unaryLabels)

/-- The selected raw rewrite keeps the number of variables. -/
@[simp] theorem caiFuMixedSelectedRawRewrite_variableCount
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) (code : RawInstance) :
    (caiFuMixedSelectedRawRewrite exceptionalLabel
      replacementLabel unaryLabels code).variableCount =
        code.variableCount := rfl

private theorem caiFuMixedSelectedUnaryBlocks_scopeWord
    (unaryLabels : Fin 3 → ℕ) (items : List RawConstraint)
    (hthree : ∀ item ∈ items, item.scope.length = 3) :
    (items.flatMap (caiFuMixedSelectedUnaryBlock unaryLabels)).flatMap
      RawConstraint.scope = items.flatMap RawConstraint.scope := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have hhead := hthree item (by simp)
      have htail : ∀ row ∈ rest, row.scope.length = 3 := by
        intro row hmem
        exact hthree row (by simp [hmem])
      simp [List.flatMap_cons, List.flatMap_append,
        caiFuMixedSelectedUnaryBlock_scopeWord unaryLabels item hhead,
        ih htail]

private theorem caiFuMixedSelectedUnaryBlocks_scopeLengths
    (unaryLabels : Fin 3 → ℕ) (items : List RawConstraint)
    (hthree : ∀ item ∈ items, item.scope.length = 3) :
    (items.flatMap (caiFuMixedSelectedUnaryBlock unaryLabels)).map
      (fun row => row.scope.length) =
        List.replicate (items.flatMap RawConstraint.scope).length 1 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have hhead := hthree item (by simp)
      have htail : ∀ row ∈ rest, row.scope.length = 3 := by
        intro row hmem
        exact hthree row (by simp [hmem])
      simp [List.flatMap_cons, List.map_append,
        caiFuMixedSelectedUnaryBlock_scopeLengths
          unaryLabels item hhead,
        hhead, List.replicate_add, ih htail]

/-- The output occurrence word is the original word followed by the
selected exceptional occurrences in their original ordered ports. -/
theorem caiFuMixedSelectedRawRewrite_scopeOccurrenceRow
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) (code : RawInstance)
    (hthree : ∀ item ∈ code.constraints,
      item.label = exceptionalLabel → item.scope.length = 3) :
    (caiFuMixedSelectedRawRewrite exceptionalLabel
      replacementLabel unaryLabels code).scopeOccurrenceRow =
      code.scopeOccurrenceRow ++
        ((code.constraints.filter fun item =>
          item.label = exceptionalLabel).flatMap
            RawConstraint.scope) := by
  have hfiltered : ∀ item ∈
      code.constraints.filter (fun item => item.label = exceptionalLabel),
      item.scope.length = 3 := by
    intro item hmem
    have hpair := List.mem_filter.mp hmem
    exact hthree item hpair.1 (by simpa using hpair.2)
  have hscope (item : RawConstraint) :
      (if item.label = exceptionalLabel then
        { item with label := replacementLabel }
      else item).scope = item.scope := by
    split_ifs <;> rfl
  simp [RawInstance.scopeOccurrenceRow,
    caiFuMixedSelectedRawRewrite, List.flatMap_append,
    caiFuMixedSelectedUnaryBlocks_scopeWord unaryLabels _ hfiltered,
    List.flatMap_map, hscope]

/-- Old right arities remain fixed and every new row is unary. -/
theorem caiFuMixedSelectedRawRewrite_scopeLengths
    (exceptionalLabel replacementLabel : ℕ)
    (unaryLabels : Fin 3 → ℕ) (code : RawInstance)
    (hthree : ∀ item ∈ code.constraints,
      item.label = exceptionalLabel → item.scope.length = 3) :
    (caiFuMixedSelectedRawRewrite exceptionalLabel
      replacementLabel unaryLabels code).constraints.map
        (fun row => row.scope.length) =
      code.constraints.map (fun row => row.scope.length) ++
        List.replicate
          ((code.constraints.filter fun item =>
            item.label = exceptionalLabel).flatMap
              RawConstraint.scope).length 1 := by
  have hfiltered : ∀ item ∈
      code.constraints.filter (fun item => item.label = exceptionalLabel),
      item.scope.length = 3 := by
    intro item hmem
    have hpair := List.mem_filter.mp hmem
    exact hthree item hpair.1 (by simpa using hpair.2)
  have hscope (item : RawConstraint) :
      (if item.label = exceptionalLabel then
        { item with label := replacementLabel }
      else item).scope.length = item.scope.length := by
    split_ifs <;> rfl
  simp [caiFuMixedSelectedRawRewrite, List.map_append,
    caiFuMixedSelectedUnaryBlocks_scopeLengths
      unaryLabels _ hfiltered,
    List.map_map, hscope]

/-- The unique adjoined mixed-language symbol has ordered arity three
on every checked source occurrence. -/
theorem caiFuMixedSelected_sourceExceptionalArity
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (item : RawConstraint) (hmem : item ∈ input.val.1.constraints)
    (hlabel : item.label = P.palette.right.length) :
    item.scope.length = 3 := by
  have hw := caiFuMixedRaw_selected_wellFormed P table
    ⟨input.val.1, input.property.wellFormed⟩
    item hmem hlabel
  simpa [fixedTableFamily, CaiChen.poweredPairTableFamily] using
    hw.scopeLength

/-- The literal selected-leaf incidence code and the fixed-label
numeric rewrite have exactly the same ordered right-row arities. -/
theorem caiFuMixedSelected_sourceRightPortLengths
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length).right.map
        (fun row => row.ports.length) =
    (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels input.val.1).constraints.map
        (fun row => row.scope.length) := by
  rw [caiFuMixedSelectedLeafCode_rightPortLengths]
  rw [caiFuMixedSelectedRawRewrite_scopeLengths
    P.palette.right.length replacementLabel unaryLabels input.val.1
    (fun item hmem hlabel =>
      caiFuMixedSelected_sourceExceptionalArity
        P table input item hmem hlabel)]
  rw [input.rightPortCounts_eq_scopeLengths P
    (caiFuCor76MixedLanguage P table)]
  rw [caiFuMixedSelectedLeafSites_sourceLength]
  simp [RawInstance.scopeEntryCount,
    caiFuMixedRawSelectedCode_val,
    Function.comp_def]

/-- The enlarged code has exactly one edge for each target numeric
scope occurrence, including all ordinary and exceptional rows. -/
theorem caiFuMixedSelected_sourceScopeEntryCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (replacementLabel : ℕ) (unaryLabels : Fin 3 → ℕ) :
    (caiFuMixedSelectedRawRewrite P.palette.right.length
      replacementLabel unaryLabels input.val.1).scopeEntryCount =
    (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length).edgeCount := by
  let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
    P.palette.right.length
  let printed := caiFuMixedSelectedRawRewrite P.palette.right.length
    replacementLabel unaryLabels input.val.1
  let rightRows := target.right.map fun row => row.ports.map Fin.val
  have hmajor := (caiFuMixedSelectedLeafCode_sourceIncidence
    P table input).2.2
  change (sidePorts target.right).map Fin.val =
    List.range target.edgeCount at hmajor
  have hflat : rightRows.flatten = List.range target.edgeCount := by
    simpa [rightRows, sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using hmajor
  have harities := caiFuMixedSelected_sourceRightPortLengths
    P table input replacementLabel unaryLabels
  change target.right.map (fun row => row.ports.length) =
    printed.constraints.map (fun row => row.scope.length) at harities
  rw [RawInstance.scopeEntryCount, ← harities]
  calc
    _ = (rightRows.map List.length).sum := by
      simp [rightRows, List.map_map, Function.comp_def]
    _ = rightRows.flatten.length := by simp
    _ = target.edgeCount := by rw [hflat]; simp

/-- Source dummy geometry labels stay zero on both shores after
selective insertion; numeric signature labels live only in the CSP
constraint word. -/
theorem caiFuMixedSelectedLeafCode_sourceZeroLabels
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (∀ row ∈ (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length).left, row.label = 0) ∧
    (∀ row ∈ (caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length).right, row.label = 0) := by
  constructor
  · intro row hmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
    exact input.leftLabels_zero P
      (caiFuCor76MixedLanguage P table) old hold
  · intro row hmem
    rcases List.mem_append.mp hmem with hold | hleaf
    · obtain ⟨old, holdOld, rfl⟩ := List.mem_map.mp hold
      exact input.rightLabels_zero P
        (caiFuCor76MixedLanguage P table) old holdOld
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hleaf
      rfl

end SymPlGH.Bridge
