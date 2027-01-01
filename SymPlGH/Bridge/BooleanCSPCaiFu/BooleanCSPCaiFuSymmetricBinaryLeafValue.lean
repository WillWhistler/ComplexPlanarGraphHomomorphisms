module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafPoweredProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding

/-!
# Exact value of a selected unary-leaf pass

The physical printer appends numeric unary rows after all old rows.
This module factors that append-only product into one local identity
per selected old row. The result is independent of row arity and can
be used for both the binary and unary pass.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

private theorem binarySelectedAppendedBlocks_prod
    {A K : Type*} [CommSemiring K]
    (items : List A) (selected : A → Prop) [DecidablePred selected]
    (block : A → List A)
    (sourceWeight targetWeight : A → K) (scale : K)
    (hlocal : ∀ item ∈ items,
      targetWeight item *
        (if selected item then (block item).map targetWeight |>.prod
          else 1) =
        (if selected item then scale else 1) * sourceWeight item) :
    ((items ++ (items.filter selected).flatMap block).map
        targetWeight).prod =
      scale ^ (items.filter selected).length *
        (items.map sourceWeight).prod := by
  induction items with
  | nil => simp
  | cons item rest ih =>
      have hhead := hlocal item (by simp)
      have htail : ∀ next ∈ rest,
          targetWeight next *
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
            (((List.cons item rest) ++
                ((List.cons item rest).filter selected).flatMap block).map
                targetWeight).prod =
              (targetWeight item *
                ((block item).map targetWeight).prod) *
              (((rest ++ (rest.filter selected).flatMap block).map
                targetWeight).prod) := by
          simp [hselected, List.map_append, List.prod_append]
          ring
        rw [hfactor, hhead, hrest]
        simp [hselected, pow_succ]
        ring
      · simp only [hselected, ite_false, mul_one, one_mul] at hhead
        have hfactor :
            (((List.cons item rest) ++
                ((List.cons item rest).filter selected).flatMap block).map
                targetWeight).prod =
              targetWeight item *
              (((rest ++ (rest.filter selected).flatMap block).map
                targetWeight).prod) := by
          simp [hselected, List.map_append, List.prod_append]
        rw [hfactor, hhead, hrest]
        simp [hselected]
        ring

/-- A local factor identity for every old row gives the exact global
assignment-weight law of the paid numeric rewrite. -/
theorem caiFuBinarySelectedUnaryRawStep_assignmentWeight_of_local
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P sourceLanguage)
    (selectedLabel newLabel : ℕ)
    (hwell : (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).WellFormed targetLanguage.toIndexedArityFamily)
    (scale : P.K)
    (hlocal : ∀ (assignment : Fin input.val.1.variableCount → Fin 2)
      (item : RawConstraint), item ∈ input.val.1.constraints →
      item.weightAt targetLanguage input.val.1.variableCount assignment *
        (if item.label = selectedLabel then
          ((caiFuBinarySelectedUnaryRows newLabel item).map
            (fun row => row.weightAt targetLanguage
              input.val.1.variableCount assignment)).prod
          else 1) =
        (if item.label = selectedLabel then scale else 1) *
          item.weightAt sourceLanguage
            input.val.1.variableCount assignment) :
    ∀ assignment : Fin input.val.1.variableCount → Fin 2,
      ((caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
        input.val.1).denoteWeighted targetLanguage hwell).assignmentWeight
          assignment =
        scale ^ (input.val.1.constraints.filter fun item =>
          item.label = selectedLabel).length *
          (input.val.1.denoteWeighted sourceLanguage
            input.property.wellFormed).assignmentWeight assignment := by
  intro assignment
  let source := input.val.1
  let target := caiFuBinarySelectedUnaryRawStep
    selectedLabel newLabel source
  let sourceWeight : RawConstraint → P.K := fun item =>
    item.weightAt sourceLanguage source.variableCount assignment
  let targetWeight : RawConstraint → P.K := fun item =>
    item.weightAt targetLanguage source.variableCount assignment
  have htarget := RawInstance.assignmentWeight_eq_rawProduct
    targetLanguage target hwell assignment
  have hsource := RawInstance.assignmentWeight_eq_rawProduct
    sourceLanguage source input.property.wellFormed assignment
  calc
    _ = ((source.constraints ++
        (source.constraints.filter fun item =>
          item.label = selectedLabel).flatMap
            (caiFuBinarySelectedUnaryRows newLabel)).map
          targetWeight).prod := htarget
    _ = scale ^ (source.constraints.filter fun item =>
          item.label = selectedLabel).length *
        (source.constraints.map sourceWeight).prod := by
      exact binarySelectedAppendedBlocks_prod source.constraints
        (fun item => item.label = selectedLabel)
        (caiFuBinarySelectedUnaryRows newLabel)
        sourceWeight targetWeight scale
        (by intro item hitem; exact hlocal assignment item hitem)
    _ = _ := by rw [hsource]

/-- The same local identity yields the partition-function law with
one scalar per selected source row. -/
theorem caiFuBinarySelectedUnaryRawStep_partitionFunction_of_local
    (P : Presentation 2)
    (sourceLanguage targetLanguage : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P sourceLanguage)
    (selectedLabel newLabel : ℕ)
    (hwell : (caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).WellFormed targetLanguage.toIndexedArityFamily)
    (scale : P.K)
    (hlocal : ∀ (assignment : Fin input.val.1.variableCount → Fin 2)
      (item : RawConstraint), item ∈ input.val.1.constraints →
      item.weightAt targetLanguage input.val.1.variableCount assignment *
        (if item.label = selectedLabel then
          ((caiFuBinarySelectedUnaryRows newLabel item).map
            (fun row => row.weightAt targetLanguage
              input.val.1.variableCount assignment)).prod
          else 1) =
        (if item.label = selectedLabel then scale else 1) *
          item.weightAt sourceLanguage
            input.val.1.variableCount assignment) :
    ((caiFuBinarySelectedUnaryRawStep selectedLabel newLabel
      input.val.1).denoteWeighted targetLanguage hwell).partitionFunction =
      scale ^ (input.val.1.constraints.filter fun item =>
        item.label = selectedLabel).length *
        (input.val.1.denoteWeighted sourceLanguage
          input.property.wellFormed).partitionFunction := by
  unfold WeightedInstance.partitionFunction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  exact caiFuBinarySelectedUnaryRawStep_assignmentWeight_of_local
    P sourceLanguage targetLanguage input selectedLabel newLabel
    hwell scale hlocal assignment

end SymPlGH.Bridge
