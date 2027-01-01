module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedNumericValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbedding
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRawValue
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedExceptionalCount
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NumericValue

/-!
# Exact named table laws for selective ternary leaves

The selected numeric printer has fixed labels. This module records
literal table identities for those labels, then uses one-symbol
label embeddings to compare their local raw weights.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped BigOperators

/-- A named original ternary and three named original unary rows with
the exact tables selected by Corollary 7.6. -/
structure CaiFuMixedSelectedNamedTables
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4) where
  rows : CaiFuMixedSelectedNamedRows P
  ternaryTable : ∀ bits : Fin 3 → Fin 2,
    (P.palette.right.get rows.ternary).table
      (bits ∘ Fin.cast rows.ternaryArity) = table bits
  unaryTable : ∀ port : Fin 3, ∀ bits : Fin 1 → Fin 2,
    (P.palette.right.get (rows.unary port)).table
      (bits ∘ Fin.cast (rows.unaryArity port)) =
        (if bits 0 = 0 then 1 else caiFuCor76Menu ω (choice port))

/-- The selected ternary's literal named label embeds its exact
one-symbol table without altering any ordered port. -/
def CaiFuMixedSelectedNamedTables.ternaryEmbedding
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice) :
    CSPFixedLabelEmbedding
      (caiFuOneTableLanguage table)
      (languageOfList P.palette.right) where
  label := fun _ => resources.rows.ternary
  arity_eq := by
    intro index
    fin_cases index
    exact resources.rows.ternaryArity
  table_eq := by
    intro index bits
    fin_cases index
    exact resources.ternaryTable bits

/-- Each chosen original unary row embeds its normalized one-symbol
table; repeated use of the same named label is allowed. -/
def CaiFuMixedSelectedNamedTables.unaryEmbedding
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (port : Fin 3) :
    CSPFixedLabelEmbedding
      (caiFuOneTableLanguage
        (fun bits : Fin 1 → Fin 2 =>
          if bits 0 = 0 then 1 else
            caiFuCor76Menu ω (choice port)))
      (languageOfList P.palette.right) where
  label := fun _ => resources.rows.unary port
  arity_eq := by
    intro index
    fin_cases index
    exact resources.rows.unaryArity port
  table_eq := by
    intro index bits
    fin_cases index
    exact resources.unaryTable port bits

/-- The fixed label embedding of the selected ternary table. -/
def caiFuMixedSelectedFixedTernaryEmbedding
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K) (ω : K) :
    CSPFixedLabelEmbedding (caiFuOneTableLanguage table)
      (caiFuCor76TargetLanguage table ω) where
  label := fun _ => ⟨0, by simp [caiFuCor76TargetLanguage]⟩
  arity_eq := by intro index; fin_cases index; rfl
  table_eq := by intro index bits; fin_cases index; rfl

/-- The fixed label embedding of the selected unary leaf at a port. -/
def caiFuMixedSelectedFixedUnaryEmbedding
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K) (ω : K)
    (choice : Fin 3 → Fin 4) (port : Fin 3) :
    CSPFixedLabelEmbedding
      (caiFuOneTableLanguage
        (fun bits : Fin 1 → Fin 2 =>
          if bits 0 = 0 then 1 else
            caiFuCor76Menu ω (choice port)))
      (caiFuCor76TargetLanguage table ω) where
  label := fun _ => (choice port).succ
  arity_eq := by intro index; fin_cases index; rfl
  table_eq := by intro index bits; fin_cases index; rfl

/-- A literal named ternary row has exactly the local weight of the
fixed five-symbol Corollary 7.6 ternary row on the same ordered scope. -/
private theorem CaiFuMixedSelectedNamedTables.ternaryWeight_eq_fixed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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
  have hnamed := (resources.ternaryEmbedding P table ω choice
    ).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hrow assignment
  have hfixed := (caiFuMixedSelectedFixedTernaryEmbedding table ω
    ).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hrow assignment
  simpa [CSPFixedLabelEmbedding.mapConstraint,
    CSPFixedLabelEmbedding.numericLabel,
    caiFuOneTableLanguage,
    CaiFuMixedSelectedNamedTables.ternaryEmbedding,
    caiFuMixedSelectedFixedTernaryEmbedding] using hnamed.trans hfixed.symm

/-- Each selected named unary row has the exact weight of its chosen
four-probe label on the same singleton scope. -/
private theorem CaiFuMixedSelectedNamedTables.unaryWeight_eq_fixed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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
      ({ label := caiFuCor76UnaryLabel (choice port), scope := scope } :
        RawConstraint).weightAt
        (caiFuCor76TargetLanguage table ω)
        variableCount assignment := by
  have hnamed := (resources.unaryEmbedding P table ω choice port
    ).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hrow assignment
  have hfixed := (caiFuMixedSelectedFixedUnaryEmbedding
    table ω choice port).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hrow assignment
  simpa [CSPFixedLabelEmbedding.mapConstraint,
    CSPFixedLabelEmbedding.numericLabel,
    caiFuOneTableLanguage,
    CaiFuMixedSelectedNamedTables.unaryEmbedding,
    caiFuMixedSelectedFixedUnaryEmbedding,
    caiFuCor76UnaryLabel] using hnamed.trans hfixed.symm

/-- The four literal named target rows have the same local product as
the published fixed menu block, with every old ordered port kept. -/
theorem CaiFuMixedSelectedNamedTables.selectedBlockWeight_eq_fixed
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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

/-- On a selected exceptional source occurrence, the literal named
ternary and its three unary leaves have one exact scalar multiple of
the original exceptional table. -/
theorem CaiFuMixedSelectedNamedTables.selectedLocalWeight
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * caiFuFourProbeExceptional bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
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
      scale * item.weightAt
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
        input.val.1.variableCount assignment := by
  let checked : CheckedRawCSP
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional) :=
    ⟨input.val.1, input.property.wellFormed⟩
  have hsource := input.property.wellFormed.constraintWellFormed
    item hitem
  have hthree := caiFuMixedSelected_sourceExceptionalArity P
    caiFuFourProbeExceptional input item hitem hselected
  have hzero : ({ item with label := 0 } : RawConstraint).WellFormed
      (caiFuCor76ExceptionalLanguage (K := P.K)).toIndexedArityFamily
      input.val.1.variableCount := by
    refine ⟨by simp [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage], ?_, hsource.variables_lt⟩
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hthree
  have hblock := resources.selectedBlockWeight_eq_fixed P table ω choice
    input.val.1.variableCount item hzero assignment
  have hfixed := caiFuCor76RawBlock_weight table ω choice scale hscale
    input.val.1.variableCount { item with label := 0 } hzero assignment
  have hsourceEq := caiFuMixedRaw_selectedItem_weightEq P
    caiFuFourProbeExceptional checked item hitem hselected assignment
  calc
    _ = ((caiFuCor76RawBlock choice { item with label := 0 }).map
          (fun row => row.weightAt
            (caiFuCor76TargetLanguage table ω)
            input.val.1.variableCount assignment)).prod := hblock
    _ = scale * ({ item with label := 0 } : RawConstraint).weightAt
          (caiFuCor76ExceptionalLanguage (K := P.K))
          input.val.1.variableCount assignment := hfixed
    _ = _ := by
      simpa [checked, caiFuCor76ExceptionalLanguage,
        caiFuOneTableLanguage, fixedTableLanguage] using
        congrArg (fun weight : P.K => scale * weight) hsourceEq.symm

/-- Ordinary source rows retain their original table; selected rows
use the exact named four-probe local law. -/
theorem CaiFuMixedSelectedNamedTables.localWeight
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * caiFuFourProbeExceptional bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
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
      (if item.label = P.palette.right.length then scale else 1) *
        item.weightAt
          (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
          input.val.1.variableCount assignment := by
  by_cases hselected : item.label = P.palette.right.length
  · simp only [ite_eq_left hselected]
    exact resources.selectedLocalWeight P table ω choice scale hscale
      input item hitem hselected assignment
  · simp only [ite_eq_right hselected, mul_one, one_mul]
    let checked : CheckedRawCSP
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional) :=
      ⟨input.val.1, input.property.wellFormed⟩
    exact caiFuMixedRaw_ordinaryItem_weightEq P
      caiFuFourProbeExceptional checked item hitem hselected assignment

/-- Exact source-level partition law for the literal named mixed
rewrite. Its exponent counts only exceptional source records, while
every ordinary fixed-language row keeps its original table. -/
theorem CaiFuMixedSelectedNamedTables.rawPartitionFunction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * caiFuFourProbeExceptional bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)) :
    ((caiFuMixedSelectedRawRewrite P.palette.right.length
      resources.rows.ternary.val
      (fun port => (resources.rows.unary port).val)
      input.val.1).denoteWeighted
        (languageOfList P.palette.right)
        (resources.rows.rewrite_wellFormed P
          caiFuFourProbeExceptional input)).partitionFunction =
      scale ^ Fintype.card (CaiFuMixedRawExceptional P
        caiFuFourProbeExceptional
        ⟨input.val.1, input.property.wellFormed⟩) *
        (input.val.1.denoteWeighted
          (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
          input.property.wellFormed).partitionFunction := by
  rw [caiFuMixedSelectedRawRewrite_partitionFunction_of_local
    P resources.rows input scale (by
      intro assignment item hitem
      exact resources.localWeight P table ω choice scale hscale
        input assignment item hitem)]
  rw [caiFuMixedRawExceptional_card_eq_filter_length P
    caiFuFourProbeExceptional
    ⟨input.val.1, input.property.wellFormed⟩]

/-- The paid selected-leaf printer has the same exact scaled value at
the certified planar CSP source type. -/
theorem CaiFuMixedSelectedNamedTables.planarSourceValue
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
    (scale : P.K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu ω (choice port)) =
          scale * caiFuFourProbeExceptional bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)) :
    fixedLanguageRawPlanarIncidenceCSPValue P
      (languageOfList P.palette.right)
      ((caiFuMixedSelectedNamedPlanarSourceProgram P
        caiFuFourProbeExceptional resources.rows).run input) =
      scale ^ Fintype.card (CaiFuMixedRawExceptional P
        caiFuFourProbeExceptional
        ⟨input.val.1, input.property.wellFormed⟩) *
      fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
        input := by
  let output := (caiFuMixedSelectedNamedPlanarSourceProgram P
    caiFuFourProbeExceptional resources.rows).run input
  have hcode : output.val.1 =
      caiFuMixedSelectedRawRewrite P.palette.right.length
        resources.rows.ternary.val
        (fun port => (resources.rows.unary port).val)
        input.val.1 := by
    exact congrArg Prod.fst
      (caiFuMixedSelectedNamedPlanarSourceProgram_run_val P
        caiFuFourProbeExceptional resources.rows input)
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
      exact resources.rawPartitionFunction P table ω choice scale
        hscale input


/-- On a selected exceptional source occurrence, the literal named
ternary and its three unary leaves have one exact scalar multiple of
the original exceptional table. -/
theorem CaiFuMixedSelectedNamedTables.selectedLocalWeight_general
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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
      scale * item.weightAt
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
  have hblock := resources.selectedBlockWeight_eq_fixed P table ω choice
    input.val.1.variableCount item hzero assignment
  have hfixed := caiFuCor710RawBlock_weight sourceTable table ω choice scale hscale
    input.val.1.variableCount { item with label := 0 } hzero assignment
  have hsourceEq := caiFuMixedRaw_selectedItem_weightEq P
    sourceTable checked item hitem hselected assignment
  calc
    _ = ((caiFuCor76RawBlock choice { item with label := 0 }).map
          (fun row => row.weightAt
            (caiFuCor76TargetLanguage table ω)
            input.val.1.variableCount assignment)).prod := hblock
    _ = scale * ({ item with label := 0 } : RawConstraint).weightAt
          (caiFuOneTableLanguage sourceTable)
          input.val.1.variableCount assignment := hfixed
    _ = _ := by
      simpa [checked, caiFuOneTableLanguage, fixedTableLanguage] using
        congrArg (fun weight : P.K => scale * weight) hsourceEq.symm

/-- Ordinary source rows retain their original table; selected rows
use the exact named four-probe local law. -/
theorem CaiFuMixedSelectedNamedTables.localWeight_general
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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
      (if item.label = P.palette.right.length then scale else 1) *
        item.weightAt
          (caiFuCor76MixedLanguage P sourceTable)
          input.val.1.variableCount assignment := by
  by_cases hselected : item.label = P.palette.right.length
  · simp only [ite_eq_left hselected]
    exact resources.selectedLocalWeight_general P sourceTable table ω choice scale hscale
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
theorem CaiFuMixedSelectedNamedTables.rawPartitionFunction_general
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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
      scale ^ Fintype.card (CaiFuMixedRawExceptional P
        sourceTable
        ⟨input.val.1, input.property.wellFormed⟩) *
        (input.val.1.denoteWeighted
          (caiFuCor76MixedLanguage P sourceTable)
          input.property.wellFormed).partitionFunction := by
  rw [caiFuMixedSelectedRawRewrite_partitionFunction_of_local_general
    P sourceTable resources.rows input scale (by
      intro assignment item hitem
      exact resources.localWeight_general P sourceTable table ω choice scale hscale
        input assignment item hitem)]
  rw [caiFuMixedRawExceptional_card_eq_filter_length P
    sourceTable
    ⟨input.val.1, input.property.wellFormed⟩]

/-- The paid selected-leaf printer has the same exact scaled value at
the certified planar CSP source type. -/
theorem CaiFuMixedSelectedNamedTables.planarSourceValue_general
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (table : (Fin 3 → Fin 2) → P.K)
    (ω : P.K) (choice : Fin 3 → Fin 4)
    (resources : CaiFuMixedSelectedNamedTables P table ω choice)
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
      scale ^ Fintype.card (CaiFuMixedRawExceptional P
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
      exact resources.rawPartitionFunction_general P sourceTable table ω choice scale
        hscale input

end SymPlGH.Bridge
