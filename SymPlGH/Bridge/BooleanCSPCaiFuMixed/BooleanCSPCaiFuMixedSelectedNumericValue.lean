module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedNamedSourceProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedSelectiveSemantic

/-!
# Numeric value of selected exceptional-row leaves

The selective printer keeps all old rows in order and appends three
unary rows for each exceptional row. Products ignore the row order,
so a local scaled identity at each selected row gives the global
scalar power. This list lemma is independent of CSP port numbering.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

private theorem selectiveAppendedBlocks_prod
    {A K : Type*} [CommSemiring K]
    (items : List A) (selected : A → Prop) [DecidablePred selected]
    (old : A → A) (block : A → List A)
    (sourceWeight targetWeight : A → K) (scale : K)
    (hlocal : ∀ item ∈ items,
      targetWeight (old item) *
        (if selected item then (block item).map targetWeight |>.prod
          else 1) =
        (if selected item then scale else 1) * sourceWeight item) :
    (((items.map old) ++ (items.filter selected).flatMap block).map
        targetWeight).prod =
      scale ^ (items.filter selected).length *
        (items.map sourceWeight).prod := by
  induction items with
  | nil => simp
  | cons item rest ih =>
      have hhead := hlocal item (by simp)
      have htail : ∀ next ∈ rest,
          targetWeight (old next) *
            (if selected next then
              (block next).map targetWeight |>.prod else 1) =
            (if selected next then scale else 1) *
              sourceWeight next := by
        intro next hnext
        exact hlocal next (by simp [hnext])
      have hrest := ih htail
      by_cases hselected : selected item
      · simp only [hselected, ite_true] at hhead
        have hfactor :
            (((List.cons item rest).map old ++
                ((List.cons item rest).filter selected).flatMap block).map
                targetWeight).prod =
              (targetWeight (old item) *
                ((block item).map targetWeight).prod) *
              (((rest.map old) ++ (rest.filter selected).flatMap block).map
                targetWeight).prod := by
          simp [hselected, List.map_append, List.prod_append]
          ring
        rw [hfactor, hhead, hrest]
        simp [hselected, pow_succ]
        ring
      · simp only [hselected, ite_false, mul_one, one_mul] at hhead
        have hfactor :
            (((List.cons item rest).map old ++
                ((List.cons item rest).filter selected).flatMap block).map
                targetWeight).prod =
              targetWeight (old item) *
              (((rest.map old) ++ (rest.filter selected).flatMap block).map
                targetWeight).prod := by
          simp [hselected, List.map_append, List.prod_append]
        rw [hfactor, hhead, hrest]
        simp [hselected]
        ring

/-- Once each printed selected block has its exact local table law,
the source-paid numeric rewrite has the corresponding scalar power
on every old-variable assignment. -/
theorem caiFuMixedSelectedRawRewrite_assignmentWeight_of_local
    (P : Presentation 2)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
    (scale : P.K)
    (hlocal : ∀ (assignment : Fin input.val.1.variableCount → Fin 2)
      (item : RawConstraint), item ∈ input.val.1.constraints →
      (if item.label = P.palette.right.length then
          ({ item with label := resources.ternary.val } : RawConstraint)
        else item).weightAt (languageOfList P.palette.right)
          input.val.1.variableCount assignment *
        (if item.label = P.palette.right.length then
          ((caiFuMixedSelectedUnaryBlock
            (fun port => (resources.unary port).val) item).map
              (fun row => row.weightAt
                (languageOfList P.palette.right)
                input.val.1.variableCount assignment)).prod
          else 1) =
        (if item.label = P.palette.right.length then scale else 1) *
          item.weightAt
            (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
            input.val.1.variableCount assignment) :
    ∀ assignment : Fin input.val.1.variableCount → Fin 2,
      ((caiFuMixedSelectedRawRewrite P.palette.right.length
        resources.ternary.val (fun port => (resources.unary port).val)
        input.val.1).denoteWeighted
          (languageOfList P.palette.right)
          (resources.rewrite_wellFormed P caiFuFourProbeExceptional
            input)).assignmentWeight assignment =
        scale ^ (input.val.1.constraints.filter fun item =>
          item.label = P.palette.right.length).length *
          (input.val.1.denoteWeighted
            (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
            input.property.wellFormed).assignmentWeight assignment := by
  intro assignment
  let source := input.val.1
  let target := caiFuMixedSelectedRawRewrite P.palette.right.length
    resources.ternary.val (fun port => (resources.unary port).val)
    source
  let old : RawConstraint → RawConstraint := fun item =>
    if item.label = P.palette.right.length then
      { item with label := resources.ternary.val }
    else item
  let block := caiFuMixedSelectedUnaryBlock
    (fun port => (resources.unary port).val)
  let sourceWeight : RawConstraint → P.K := fun item =>
    item.weightAt
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
      source.variableCount assignment
  let targetWeight : RawConstraint → P.K := fun item =>
    item.weightAt (languageOfList P.palette.right)
      source.variableCount assignment
  have htarget := RawInstance.assignmentWeight_eq_rawProduct
    (languageOfList P.palette.right) target
    (resources.rewrite_wellFormed P caiFuFourProbeExceptional input)
    assignment
  have hsource := RawInstance.assignmentWeight_eq_rawProduct
    (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
    source input.property.wellFormed assignment
  calc
    _ = ((source.constraints.map old ++
          (source.constraints.filter fun item =>
            item.label = P.palette.right.length).flatMap block).map
            targetWeight).prod := htarget
    _ = scale ^ (source.constraints.filter fun item =>
          item.label = P.palette.right.length).length *
        (source.constraints.map sourceWeight).prod := by
      exact selectiveAppendedBlocks_prod source.constraints
        (fun item => item.label = P.palette.right.length)
        old block sourceWeight targetWeight scale
        (by intro item hitem; exact hlocal assignment item hitem)
    _ = _ := by rw [hsource]

/-- The same local table identity yields the exact numeric partition
law with one scalar for every selected exceptional row. -/
theorem caiFuMixedSelectedRawRewrite_partitionFunction_of_local
    (P : Presentation 2)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P caiFuFourProbeExceptional))
    (scale : P.K)
    (hlocal : ∀ (assignment : Fin input.val.1.variableCount → Fin 2)
      (item : RawConstraint), item ∈ input.val.1.constraints →
      (if item.label = P.palette.right.length then
          ({ item with label := resources.ternary.val } : RawConstraint)
        else item).weightAt (languageOfList P.palette.right)
          input.val.1.variableCount assignment *
        (if item.label = P.palette.right.length then
          ((caiFuMixedSelectedUnaryBlock
            (fun port => (resources.unary port).val) item).map
              (fun row => row.weightAt
                (languageOfList P.palette.right)
                input.val.1.variableCount assignment)).prod
          else 1) =
        (if item.label = P.palette.right.length then scale else 1) *
          item.weightAt
            (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
            input.val.1.variableCount assignment) :
    ((caiFuMixedSelectedRawRewrite P.palette.right.length
      resources.ternary.val (fun port => (resources.unary port).val)
      input.val.1).denoteWeighted
        (languageOfList P.palette.right)
        (resources.rewrite_wellFormed P caiFuFourProbeExceptional
          input)).partitionFunction =
      scale ^ (input.val.1.constraints.filter fun item =>
        item.label = P.palette.right.length).length *
        (input.val.1.denoteWeighted
          (caiFuCor76MixedLanguage P caiFuFourProbeExceptional)
          input.property.wellFormed).partitionFunction := by
  unfold WeightedInstance.partitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  exact caiFuMixedSelectedRawRewrite_assignmentWeight_of_local
    P resources input scale hlocal assignment


/-- Once each printed selected block has its exact local table law,
the source-paid numeric rewrite for any fixed ternary has the corresponding scalar power
on every old-variable assignment. -/
theorem caiFuMixedSelectedRawRewrite_assignmentWeight_of_local_general
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable))
    (scale : P.K)
    (hlocal : ∀ (assignment : Fin input.val.1.variableCount → Fin 2)
      (item : RawConstraint), item ∈ input.val.1.constraints →
      (if item.label = P.palette.right.length then
          ({ item with label := resources.ternary.val } : RawConstraint)
        else item).weightAt (languageOfList P.palette.right)
          input.val.1.variableCount assignment *
        (if item.label = P.palette.right.length then
          ((caiFuMixedSelectedUnaryBlock
            (fun port => (resources.unary port).val) item).map
              (fun row => row.weightAt
                (languageOfList P.palette.right)
                input.val.1.variableCount assignment)).prod
          else 1) =
        (if item.label = P.palette.right.length then scale else 1) *
          item.weightAt
            (caiFuCor76MixedLanguage P sourceTable)
            input.val.1.variableCount assignment) :
    ∀ assignment : Fin input.val.1.variableCount → Fin 2,
      ((caiFuMixedSelectedRawRewrite P.palette.right.length
        resources.ternary.val (fun port => (resources.unary port).val)
        input.val.1).denoteWeighted
          (languageOfList P.palette.right)
          (resources.rewrite_wellFormed P sourceTable
            input)).assignmentWeight assignment =
        scale ^ (input.val.1.constraints.filter fun item =>
          item.label = P.palette.right.length).length *
          (input.val.1.denoteWeighted
            (caiFuCor76MixedLanguage P sourceTable)
            input.property.wellFormed).assignmentWeight assignment := by
  intro assignment
  let source := input.val.1
  let target := caiFuMixedSelectedRawRewrite P.palette.right.length
    resources.ternary.val (fun port => (resources.unary port).val)
    source
  let old : RawConstraint → RawConstraint := fun item =>
    if item.label = P.palette.right.length then
      { item with label := resources.ternary.val }
    else item
  let block := caiFuMixedSelectedUnaryBlock
    (fun port => (resources.unary port).val)
  let sourceWeight : RawConstraint → P.K := fun item =>
    item.weightAt
      (caiFuCor76MixedLanguage P sourceTable)
      source.variableCount assignment
  let targetWeight : RawConstraint → P.K := fun item =>
    item.weightAt (languageOfList P.palette.right)
      source.variableCount assignment
  have htarget := RawInstance.assignmentWeight_eq_rawProduct
    (languageOfList P.palette.right) target
    (resources.rewrite_wellFormed P sourceTable input)
    assignment
  have hsource := RawInstance.assignmentWeight_eq_rawProduct
    (caiFuCor76MixedLanguage P sourceTable)
    source input.property.wellFormed assignment
  calc
    _ = ((source.constraints.map old ++
          (source.constraints.filter fun item =>
            item.label = P.palette.right.length).flatMap block).map
            targetWeight).prod := htarget
    _ = scale ^ (source.constraints.filter fun item =>
          item.label = P.palette.right.length).length *
        (source.constraints.map sourceWeight).prod := by
      exact selectiveAppendedBlocks_prod source.constraints
        (fun item => item.label = P.palette.right.length)
        old block sourceWeight targetWeight scale
        (by intro item hitem; exact hlocal assignment item hitem)
    _ = _ := by rw [hsource]

/-- For any fixed ternary source, the same local table identity yields the exact numeric partition
law with one scalar for every selected exceptional row. -/
theorem caiFuMixedSelectedRawRewrite_partitionFunction_of_local_general
    (P : Presentation 2)
    (sourceTable : (Fin 3 → Fin 2) → P.K)
    (resources : CaiFuMixedSelectedNamedRows P)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P sourceTable))
    (scale : P.K)
    (hlocal : ∀ (assignment : Fin input.val.1.variableCount → Fin 2)
      (item : RawConstraint), item ∈ input.val.1.constraints →
      (if item.label = P.palette.right.length then
          ({ item with label := resources.ternary.val } : RawConstraint)
        else item).weightAt (languageOfList P.palette.right)
          input.val.1.variableCount assignment *
        (if item.label = P.palette.right.length then
          ((caiFuMixedSelectedUnaryBlock
            (fun port => (resources.unary port).val) item).map
              (fun row => row.weightAt
                (languageOfList P.palette.right)
                input.val.1.variableCount assignment)).prod
          else 1) =
        (if item.label = P.palette.right.length then scale else 1) *
          item.weightAt
            (caiFuCor76MixedLanguage P sourceTable)
            input.val.1.variableCount assignment) :
    ((caiFuMixedSelectedRawRewrite P.palette.right.length
      resources.ternary.val (fun port => (resources.unary port).val)
      input.val.1).denoteWeighted
        (languageOfList P.palette.right)
        (resources.rewrite_wellFormed P sourceTable
          input)).partitionFunction =
      scale ^ (input.val.1.constraints.filter fun item =>
        item.label = P.palette.right.length).length *
        (input.val.1.denoteWeighted
          (caiFuCor76MixedLanguage P sourceTable)
          input.property.wellFormed).partitionFunction := by
  unfold WeightedInstance.partitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  exact caiFuMixedSelectedRawRewrite_assignmentWeight_of_local_general
    P sourceTable resources input scale hlocal assignment

end SymPlGH.Bridge
