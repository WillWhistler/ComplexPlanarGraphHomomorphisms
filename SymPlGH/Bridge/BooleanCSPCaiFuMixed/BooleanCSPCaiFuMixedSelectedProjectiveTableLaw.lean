module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedRowScaleWeight

/-!
# Projective named tables for selected mixed leaves

The original right unary rows can carry fixed nonzero scalars.
Each selected exceptional ternary receives exactly three such leaves,
so their scalar product is fixed and is paid once per selected source
occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped BigOperators

/-- Exact named ternary and projectively scaled named unary rows for
one fixed three-port choice. -/
structure CaiFuMixedSelectedProjectiveTables
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4) where
  rows : CaiFuMixedSelectedNamedRows P
  ternaryTable : ∀ bits : Fin 3 → Fin 2,
    (P.palette.right.get rows.ternary).table
      (bits ∘ Fin.cast rows.ternaryArity) = table bits
  unaryScalar : Fin 3 → P.K
  unaryScalar_ne_zero : ∀ port, unaryScalar port ≠ 0
  unaryTable : ∀ port : Fin 3, ∀ bits : Fin 1 → Fin 2,
    (P.palette.right.get (rows.unary port)).table
      (bits ∘ Fin.cast (rows.unaryArity port)) =
        unaryScalar port *
          (if bits 0 = 0 then 1 else
            caiFuCor76Menu ω (choice port))

/-- A selected named ternary has its exact normalized fixed-menu
weight on the same ordered scope. -/
private theorem CaiFuMixedSelectedProjectiveTables.ternaryWeight_eq_fixed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (variableCount : ℕ) (scope : List ℕ)
    (hrow : ({ label := 0, scope := scope } : RawConstraint).WellFormed
      (caiFuOneTableLanguage table).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ({ label := resources.rows.ternary.val, scope := scope } :
      RawConstraint).weightAt (languageOfList P.palette.right)
        variableCount assignment =
      ({ label := 0, scope := scope } : RawConstraint).weightAt
        (caiFuCor76TargetLanguage table ω)
        variableCount assignment := by
  have hnamed := caiFuNamedScaledRow_weightAt P 3 table
    resources.rows.ternary resources.rows.ternaryArity 1
    (by intro bits; simpa only [one_mul] using
      resources.ternaryTable bits)
    variableCount scope hrow assignment
  have hfixed := (caiFuMixedSelectedFixedTernaryEmbedding table ω
    ).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hrow assignment
  calc
    _ = ({ label := 0, scope := scope } : RawConstraint).weightAt
        (caiFuOneTableLanguage table) variableCount assignment := by
      simpa only [one_mul] using hnamed
    _ = _ := by
      simpa [CSPFixedLabelEmbedding.mapConstraint,
        CSPFixedLabelEmbedding.numericLabel,
        caiFuOneTableLanguage,
        caiFuMixedSelectedFixedTernaryEmbedding] using hfixed.symm

/-- Each projective unary leaf contributes its named scalar times
the corresponding normalized fixed-menu local weight. -/
private theorem CaiFuMixedSelectedProjectiveTables.unaryWeight_eq_fixed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (port : Fin 3)
    (variableCount : ℕ) (scope : List ℕ)
    (hrow : ({ label := 0, scope := scope } : RawConstraint).WellFormed
      (caiFuOneTableLanguage
        (fun bits : Fin 1 → Fin 2 =>
          if bits 0 = 0 then 1 else
            caiFuCor76Menu ω (choice port))).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ({ label := (resources.rows.unary port).val, scope := scope } :
      RawConstraint).weightAt (languageOfList P.palette.right)
        variableCount assignment =
      resources.unaryScalar port *
        ({ label := caiFuCor76UnaryLabel (choice port), scope := scope } :
          RawConstraint).weightAt
          (caiFuCor76TargetLanguage table ω)
          variableCount assignment := by
  let base : (Fin 1 → Fin 2) → P.K := fun bits =>
    if bits 0 = 0 then 1 else caiFuCor76Menu ω (choice port)
  have hnamed := caiFuNamedScaledRow_weightAt P 1 base
    (resources.rows.unary port) (resources.rows.unaryArity port)
    (resources.unaryScalar port)
    (resources.unaryTable port)
    variableCount scope hrow assignment
  have hfixed := (caiFuMixedSelectedFixedUnaryEmbedding
    table ω choice port).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hrow assignment
  calc
    _ = resources.unaryScalar port *
          ({ label := 0, scope := scope } : RawConstraint).weightAt
            (caiFuOneTableLanguage base)
            variableCount assignment := hnamed
    _ = _ := by
      rw [show ({ label := 0, scope := scope } : RawConstraint).weightAt
          (caiFuOneTableLanguage base)
          variableCount assignment =
        ({ label := caiFuCor76UnaryLabel (choice port),
            scope := scope } : RawConstraint).weightAt
          (caiFuCor76TargetLanguage table ω)
          variableCount assignment from by
        simpa [CSPFixedLabelEmbedding.mapConstraint,
          CSPFixedLabelEmbedding.numericLabel,
          caiFuOneTableLanguage,
          caiFuMixedSelectedFixedUnaryEmbedding,
          caiFuCor76UnaryLabel, base] using hfixed.symm]

/-- The four literal named target rows have the same local product as
the published fixed menu block, with every old ordered port kept. -/
theorem CaiFuMixedSelectedProjectiveTables.selectedBlockWeight_eq_fixed_scaled
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (variableCount : ℕ) (item : RawConstraint)
    (hitem : ({ item with label := 0 } : RawConstraint).WellFormed
      (caiFuCor76ExceptionalLanguage (K := P.K)).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ({ item with label := resources.rows.ternary.val } :
      RawConstraint).weightAt (languageOfList P.palette.right)
        variableCount assignment *
      ((caiFuMixedSelectedUnaryBlock
        (fun port => (resources.rows.unary port).val) item).map
          (fun row => row.weightAt
            (languageOfList P.palette.right)
            variableCount assignment)).prod =
      (∏ port : Fin 3, resources.unaryScalar port) *
      ((caiFuCor76RawBlock choice { item with label := 0 }).map
        (fun row => row.weightAt
          (caiFuCor76TargetLanguage table ω)
          variableCount assignment)).prod := by
  have hthree : item.scope.length = 3 := by
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hitem.scopeLength
  obtain ⟨a, b, c, hscope⟩ := List.length_eq_three.mp hthree
  cases item with
  | mk label scope =>
      dsimp at hscope
      subst scope
      have ha : a < variableCount := hitem.variables_lt a (by simp)
      have hb : b < variableCount := hitem.variables_lt b (by simp)
      have hc : c < variableCount := hitem.variables_lt c (by simp)
      have htable : ({ label := 0, scope := [a, b, c] } :
          RawConstraint).WellFormed
            (caiFuOneTableLanguage table).toIndexedArityFamily
            variableCount := by
        refine ⟨by simp [caiFuOneTableLanguage], ?_, hitem.variables_lt⟩
        simpa [caiFuOneTableLanguage,
          caiFuCor76ExceptionalLanguage] using hitem.scopeLength
      have hunary (port : Fin 3) (site : ℕ)
          (hsite : site < variableCount) :
          ({ label := 0, scope := [site] } : RawConstraint).WellFormed
            (caiFuOneTableLanguage
              (fun bits : Fin 1 → Fin 2 =>
                if bits 0 = 0 then 1 else
                  caiFuCor76Menu ω (choice port))).toIndexedArityFamily
              variableCount := by
        refine ⟨by simp [caiFuOneTableLanguage], ?_, ?_⟩
        · simp [caiFuOneTableLanguage]
        · intro value hvalue
          simp only [List.mem_singleton] at hvalue
          subst value
          exact hsite
      have h0 := resources.unaryWeight_eq_fixed P table ω choice
        0 variableCount [a] (hunary 0 a ha) assignment
      have h1 := resources.unaryWeight_eq_fixed P table ω choice
        1 variableCount [b] (hunary 1 b hb) assignment
      have h2 := resources.unaryWeight_eq_fixed P table ω choice
        2 variableCount [c] (hunary 2 c hc) assignment
      have ht := resources.ternaryWeight_eq_fixed P table ω choice
        variableCount [a, b, c] htable assignment
      simp only [caiFuMixedSelectedUnaryBlock,
        caiFuCor76RawBlock,
        List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil,
        List.take, List.drop, mul_one]
      rw [ht, h0, h1, h2]
      simp only [Fin.prod_univ_three]
      ring


/-- On a selected exceptional source occurrence, the literal named
ternary and its three unary leaves have one exact scalar multiple of
the original exceptional table. -/
theorem CaiFuMixedSelectedProjectiveTables.selectedLocalWeight
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable))
    (item : RawConstraint) (hitem : item ∈ input.val.1.constraints)
    (hselected : item.label = P.palette.right.length)
    (assignment : Fin input.val.1.variableCount → Fin 2) :
    ({ item with label := resources.rows.ternary.val } :
      RawConstraint).weightAt (languageOfList P.palette.right)
        input.val.1.variableCount assignment *
      ((caiFuMixedSelectedUnaryBlock
        (fun port => (resources.rows.unary port).val) item).map
          (fun row => row.weightAt
            (languageOfList P.palette.right)
            input.val.1.variableCount assignment)).prod =
      ((∏ port : Fin 3, resources.unaryScalar port) * scale) *
        item.weightAt
        (caiFuCor76MixedLanguage P sourceTable)
        input.val.1.variableCount assignment := by
  let checked : CheckedRawCSP
      (caiFuCor76MixedLanguage P sourceTable) :=
    ⟨input.val.1, input.property.wellFormed⟩
  have hsource := input.property.wellFormed.constraintWellFormed
    item hitem
  have hthree := caiFuMixedSelected_sourceExceptionalArity P
    sourceTable input item hitem hselected
  have hzero : ({ item with label := 0 } : RawConstraint).WellFormed
      (caiFuCor76ExceptionalLanguage (K := P.K)).toIndexedArityFamily
      input.val.1.variableCount := by
    refine ⟨by simp [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage], ?_, hsource.variables_lt⟩
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hthree
  have hblock := resources.selectedBlockWeight_eq_fixed_scaled P table ω choice
    input.val.1.variableCount item hzero assignment
  have hfixed := caiFuCor710RawBlock_weight sourceTable table ω choice scale hscale
    input.val.1.variableCount { item with label := 0 } hzero assignment
  have hsourceEq := caiFuMixedRaw_selectedItem_weightEq P
    sourceTable checked item hitem hselected assignment
  have hweight :
      ({ item with label := 0 } : RawConstraint).weightAt
        (caiFuOneTableLanguage sourceTable)
        input.val.1.variableCount assignment =
      item.weightAt (caiFuCor76MixedLanguage P sourceTable)
        input.val.1.variableCount assignment := by
    simpa [checked, caiFuOneTableLanguage, fixedTableLanguage] using
      hsourceEq.symm
  calc
    _ = (∏ port : Fin 3, resources.unaryScalar port) *
        ((caiFuCor76RawBlock choice { item with label := 0 }).map
          (fun row => row.weightAt
            (caiFuCor76TargetLanguage table ω)
            input.val.1.variableCount assignment)).prod := hblock
    _ = (∏ port : Fin 3, resources.unaryScalar port) *
        (scale * ({ item with label := 0 } : RawConstraint).weightAt
          (caiFuOneTableLanguage sourceTable)
          input.val.1.variableCount assignment) := by rw [hfixed]
    _ = _ := by rw [hweight]; ring


/-- Ordinary source rows retain their original table; selected rows
use the exact named four-probe local law. -/
theorem CaiFuMixedSelectedProjectiveTables.localWeight
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable))
    (assignment : Fin input.val.1.variableCount → Fin 2)
    (item : RawConstraint) (hitem : item ∈ input.val.1.constraints) :
    (if item.label = P.palette.right.length then
        ({ item with label := resources.rows.ternary.val } : RawConstraint)
      else item).weightAt (languageOfList P.palette.right)
        input.val.1.variableCount assignment *
      (if item.label = P.palette.right.length then
        ((caiFuMixedSelectedUnaryBlock
          (fun port => (resources.rows.unary port).val) item).map
            (fun row => row.weightAt
              (languageOfList P.palette.right)
              input.val.1.variableCount assignment)).prod
        else 1) =
      (if item.label = P.palette.right.length then ((∏ port : Fin 3, resources.unaryScalar port) * scale) else 1) *
        item.weightAt
          (caiFuCor76MixedLanguage P sourceTable)
          input.val.1.variableCount assignment := by
  by_cases hselected : item.label = P.palette.right.length
  · simp only [ite_eq_left hselected]
    exact resources.selectedLocalWeight P sourceTable table ω choice scale hscale
      input item hitem hselected assignment
  · simp only [ite_eq_right hselected, mul_one, one_mul]
    let checked : CheckedRawCSP
        (caiFuCor76MixedLanguage P sourceTable) :=
      ⟨input.val.1, input.property.wellFormed⟩
    exact caiFuMixedRaw_ordinaryItem_weightEq P
      sourceTable checked item hitem hselected assignment

/-- Exact source-level partition law for the literal named mixed
rewrite. Its exponent counts only exceptional source records, while
every ordinary fixed-language row keeps its original table. -/
theorem CaiFuMixedSelectedProjectiveTables.rawPartitionFunction
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable)) :
    ((caiFuMixedSelectedRawRewrite P.palette.right.length
      resources.rows.ternary.val
      (fun port => (resources.rows.unary port).val)
      input.val.1).denoteWeighted
        (languageOfList P.palette.right)
        (resources.rows.rewrite_wellFormed P
          sourceTable input)).partitionFunction =
      ((∏ port : Fin 3, resources.unaryScalar port) * scale) ^
        Fintype.card (CaiFuMixedRawExceptional P
        sourceTable
        ⟨input.val.1, input.property.wellFormed⟩) *
        (input.val.1.denoteWeighted
          (caiFuCor76MixedLanguage P sourceTable)
          input.property.wellFormed).partitionFunction := by
  rw [caiFuMixedSelectedRawRewrite_partitionFunction_of_local_general
    P sourceTable resources.rows input
      ((∏ port : Fin 3, resources.unaryScalar port) * scale) (by
      intro assignment item hitem
      exact resources.localWeight P sourceTable table ω choice scale hscale
        input assignment item hitem)]
  rw [caiFuMixedRawExceptional_card_eq_filter_length P
    sourceTable
    ⟨input.val.1, input.property.wellFormed⟩]

/-- The paid selected-leaf printer has the same exact scaled value at
the certified planar CSP source type. -/
theorem CaiFuMixedSelectedProjectiveTables.planarSourceValue
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedProjectiveTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * sourceTable bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable)) :
    fixedLanguageRawPlanarIncidenceCSPValue P
      (languageOfList P.palette.right)
      ((caiFuMixedSelectedNamedPlanarSourceProgram P
        sourceTable resources.rows).run input) =
      ((∏ port : Fin 3, resources.unaryScalar port) * scale) ^
        Fintype.card (CaiFuMixedRawExceptional P
        sourceTable
        ⟨input.val.1, input.property.wellFormed⟩) *
      fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P sourceTable)
        input := by
  let output := (caiFuMixedSelectedNamedPlanarSourceProgram P
    sourceTable resources.rows).run input
  have hcode : output.val.1 =
      caiFuMixedSelectedRawRewrite P.palette.right.length
        resources.rows.ternary.val
        (fun port => (resources.rows.unary port).val)
        input.val.1 := by
    exact congrArg Prod.fst
      (caiFuMixedSelectedNamedPlanarSourceProgram_run_val P
        sourceTable resources.rows input)
  change (output.val.1.denoteWeighted
      (languageOfList P.palette.right)
      output.property.wellFormed).partitionFunction = _
  clear_value output
  cases output with
  | mk pair hpair =>
    cases pair with
    | mk numeric geometry =>
      dsimp only [Subtype.val] at hcode ⊢
      subst numeric
      exact resources.rawPartitionFunction P sourceTable table ω choice scale
        hscale input

end SymPlGH.Bridge
