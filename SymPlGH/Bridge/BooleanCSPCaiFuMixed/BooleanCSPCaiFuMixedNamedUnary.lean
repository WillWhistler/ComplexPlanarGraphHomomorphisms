module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityRightUnaryComplete
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57EncodedEven
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalProductType

/-!
# The named witnesses for mixed-parity hardness

The mixed row of the exact Hadamard roster determines a fixed
copy bound for its physical unary. A product-type obstruction
in the original roster occurs at arity at least two.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu

/-- The mixed named Hadamard presentation has a bounded right unary. -/
theorem caiFuNamedHadamardMixed_exists_boundedRightUnary
    (P : Presentation 2)
    (mixed : let Q := caiFuHadamardRightOnlyPresentation P
      ∃ label : Fin Q.palette.right.length, MixedParitySupport (Q.palette.right.get label).table) :
    let Q := caiFuHadamardRightOnlyPresentation P
    ∃ bound : ℕ, 3 ≤ bound ∧
      ∃ (unary : PaletteFormalBoundary (caiFuBoundedEQcPresentation Q bound).palette (fun _ : Fin 1 => false))
        (scale weight : P.K), scale ≠ 0 ∧ weight ≠ 0 ∧
        ∀ bit : Fin 2, unary.sourceValue ![bit] = scale * (if bit = 0 then 1 else weight) := by
  let Q := caiFuHadamardRightOnlyPresentation P
  obtain ⟨label, mixed⟩ := mixed
  let row := Q.palette.right.get label
  let bound := max 3 row.arity
  let B := caiFuBoundedEQcPresentation Q bound
  let source := caiFuActualRightSourceBoundary B.palette label row.arity rfl
  let resources : CaiFuEQcResourcesUpTo B.palette row.arity :=
    ⟨caiFuBoundedEQcZeroPin Q.palette.right bound, fun n h =>
      caiFuBoundedEQcEvenParity Q.palette.right bound n (h.trans (le_max_right _ _))⟩
  have read : source.sourceValue = row.table := caiFuNamedRightBoundary_value_of_lookup B label row rfl
  have support : MixedParitySupport source.sourceValue := read.symm ▸ mixed
  obtain ⟨unary, scale, weight, scaleNe, weightNe, table⟩ :=
    resources.actualMixedRightUnary_of_mixedRight source support
  refine ⟨bound, le_max_left _ _, unary, scale, weight, scaleNe, weightNe, ?_⟩
  intro bit
  change unary.sourceValue ![bit] = scale * (if bit = 0 then (1 : B.K) else weight)
  rw [table]
  split_ifs
  · exact (mul_one scale).symm
  · rfl

/-- A language of one table of arity at most one is of product type. -/
theorem caiFuOneTableLanguage_product_of_arity_le_one
    (P : Presentation 2) {arity : ℕ} (table : (Fin arity → Fin 2) → P.K) (small : arity ≤ 1) :
    FixedLanguageProductType P (caiFuOneTableLanguage table) := by
  classical
  cases arity with
  | zero =>
    intro label
    refine ⟨table Fin.elim0, fun _ _ => 1, [], ?_⟩
    intro word
    change Fin 0 → Fin 2 at word
    change table word = _
    have wordEq : word = Fin.elim0 := Subsingleton.elim _ _
    rw [wordEq]
    simp
  | succ arity =>
    have zero : arity = 0 := by omega
    subst arity
    intro label
    refine ⟨1, fun _ bit => table (fun _ => bit), [], ?_⟩
    intro word
    change Fin 1 → Fin 2 at word
    change table word = 1 * (∏ port : Fin 1, table (fun _ : Fin 1 => word port)) * _
    simp
    congr 1
    funext port
    fin_cases port
    rfl

/-- A language not of product type gives a named nonproduct signature. -/
theorem caiFuNamedNonproduct_of_languageNotProduct
    (P : Presentation 2) (outside : ¬ FixedLanguageProductType P (languageOfList P.palette.right)) :
    ∃ label : Fin P.palette.right.length, 2 ≤ (P.palette.right.get label).arity ∧
      ¬ FixedLanguageProductType P (caiFuOneTableLanguage (P.palette.right.get label).table) := by
  classical
  obtain ⟨label, bad⟩ := not_forall.mp outside
  let row := P.palette.right.get label
  have witness : ¬ FixedLanguageProductType P (caiFuOneTableLanguage row.table) := fun yes =>
    bad (yes ⟨0, by change 0 < 1; decide⟩)
  refine ⟨label, ?_, witness⟩
  by_contra! short
  have small : row.arity ≤ 1 := by
    change (P.palette.right.get label).arity ≤ 1
    omega
  exact witness (caiFuOneTableLanguage_product_of_arity_le_one P row.table small)

/-- Any right extension retains an original nonproduct table at the
same numeric label and in the same port order. -/
theorem caiFuNamedNonproduct_after_rightExtension
    (P : Presentation 2) (rows : List (SymPlGH.Statement.Signature P.K 2))
    (index : Fin P.palette.right.length) (large : 2 ≤ (P.palette.right.get index).arity)
    (outside : ¬ FixedLanguageProductType P (caiFuOneTableLanguage (P.palette.right.get index).table)) :
    let Q := P.extend [] rows
    ∃ label : Fin Q.palette.right.length, 2 ≤ (Q.palette.right.get label).arity ∧
      ¬ FixedLanguageProductType Q (caiFuOneTableLanguage (Q.palette.right.get label).table) := by
  let Q := P.extend [] rows
  let label : Fin Q.palette.right.length := ⟨index.val, by
    change index.val < (P.palette.right ++ rows).length
    simp only [List.length_append]
    omega⟩
  have same : Q.palette.right.get label = P.palette.right.get index := by
    change (P.palette.right ++ rows)[index.val] = P.palette.right[index.val]
    rw [List.getElem_append_left index.isLt]
  refine ⟨label, ?_, ?_⟩
  · rw [same]
    exact large
  · change ¬ FixedLanguageProductType P (caiFuOneTableLanguage (Q.palette.right.get label).table)
    rw [same]
    exact outside

end SymPlGH.Bridge
