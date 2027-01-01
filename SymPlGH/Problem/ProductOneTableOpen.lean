module

public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Expand finite product-table labels on the same ordered boundary
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical

variable {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
  (roots : ProductRootResources P)

abbrev ProductPalette := productOneTablePresentation P R roots
abbrev ProductGrades := productOneTableResiduePalette P R roots

set_option backward.isDefEq.respectTransparency false in
/-- Each finite product label has an original representative word
of its declared grade and value. -/
theorem exists_productOneTableWords :
    ∃ (leftWord : Fin (ProductPalette P R roots).leftFields.length → List (Fin P.leftFields.length))
      (rightWord : Fin (ProductPalette P R roots).rightFields.length → List (Fin P.rightFields.length)),
      (∀ label, ((leftWord label).map R.left_grade).sum ≡ (ProductGrades P R roots).left_grade label [MOD R.leftOrder]) ∧
      (∀ label, ((rightWord label).map R.right_grade).sum ≡
          (ProductGrades P R roots).right_grade label [MOD R.rightOrder]) ∧
      (∀ label, gradedProductTable P.leftFields (leftWord label) = (ProductPalette P R roots).leftFields.get label) ∧
      ∀ label, gradedProductTable P.rightFields (rightWord label) =
          (ProductPalette P R roots).rightFields.get label := by
  have left (label : Fin (ProductPalette P R roots).leftFields.length) :=
    (mem_gradedProductTableFinset_iff P.leftFields R.leftOrder R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩) roots.leftOrder roots.leftPositive roots.leftRootOrZero _
          _).mp
      (framedTableField_grade_mem (productLeftFamilies P R roots) label)
  have right (label : Fin (ProductPalette P R roots).rightFields.length) :=
    (mem_gradedProductTableFinset_iff P.rightFields R.rightOrder R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩) roots.rightOrder roots.rightPositive roots.rightRootOrZero
          _ _).mp
      (framedTableField_grade_mem (productRightFamilies P R roots) label)
  choose leftWord left_grade leftValue using left
  choose rightWord right_grade rightValue using right
  refine ⟨leftWord,rightWord,?_,?_,leftValue,rightValue⟩
  · intro label
    unfold Nat.ModEq
    have gradeBound : (ProductGrades P R roots).left_grade label < R.leftOrder :=
      (ProductGrades P R roots).leftGrade_lt label
    rw [Nat.mod_eq_of_lt gradeBound]
    exact congrArg Fin.val (left_grade label)
  · intro label
    unfold Nat.ModEq
    have gradeBound : (ProductGrades P R roots).right_grade label < R.rightOrder :=
      (ProductGrades P R roots).rightGrade_lt label
    rw [Nat.mod_eq_of_lt gradeBound]
    exact congrArg Fin.val (right_grade label)

private theorem expandedWord_grade {A B : Type}
    (grade : A → ℕ) (productGrade : B → ℕ) (order : ℕ)
    (expand : B → List A) (compatible : ∀ label, ((expand label).map grade).sum ≡ productGrade label [MOD order])
    (labels : List B) : ((labels.flatMap expand).map grade).sum ≡ (labels.map productGrade).sum [MOD order] := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact (compatible label).add ih

private theorem expandedWord_value {A K : Type} [Field K] (fields product : List (A → K))
    (expand : Fin product.length → List (Fin fields.length))
    (compatible : ∀ label, gradedProductTable fields (expand label) = product.get label)
    (labels : List (Fin product.length)) :
    gradedProductTable fields (labels.flatMap expand) = gradedProductTable product labels := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    rw [List.flatMap_cons,gradedProductTable_append,compatible label,ih]
    rfl

variable {n : ℕ} (word : Fin n → Bool)

set_option maxRecDepth 2850 in
/-- Expand the product-table marks at their original vertices.
The same graph and terminal order realize the original tensor. -/
theorem exists_originalBoundary_of_productOneTable
    (G : ResidueBoundaryGadget (ProductGrades P R roots) word) :
    ∃ H : ResidueBoundaryGadget R word, H.input.graph = G.input.graph ∧ H.tensor = G.tensor ∧
      (G.UnmarkedTerminals → H.UnmarkedTerminals) := by
  obtain ⟨leftWord,rightWord,left_grade,right_grade,leftValue,rightValue⟩ := exists_productOneTableWords P R roots
  let expanded : FieldedInput P :=
    ⟨G.input.graph,fun v => (G.input.leftMarks v).flatMap leftWord,fun v => (G.input.rightMarks v).flatMap rightWord⟩
  have legal : R.LawOffBoundary expanded (Set.range G.ports) := by
    constructor
    · intro v privateSite
      exact (expandedWord_grade R.left_grade _ R.leftOrder leftWord left_grade (G.input.leftMarks v)).trans
        (G.legal.1 v privateSite)
    · intro v privateSite
      exact (expandedWord_grade R.right_grade _ R.rightOrder rightWord right_grade (G.input.rightMarks v)).trans
        (G.legal.2 v privateSite)
  let H : ResidueBoundaryGadget R word := ⟨expanded,G.ports,G.typed,G.ordered,legal⟩
  refine ⟨H,rfl,funext ?_,?_⟩
  · intro pins
    rw [ResidueBoundaryGadget.tensor_eq_weightedRead,ResidueBoundaryGadget.tensor_eq_weightedRead]
    have left (v : Fin G.input.graph.val.leftVertices) :
        gradedProductTable P.leftFields (H.input.leftMarks v) =
          gradedProductTable (ProductPalette P R roots).leftFields (G.input.leftMarks v) :=
      expandedWord_value P.leftFields _ leftWord leftValue (G.input.leftMarks v)
    have right (v : Fin G.input.graph.val.rightVertices) :
        gradedProductTable P.rightFields (H.input.rightMarks v) =
          gradedProductTable (ProductPalette P R roots).rightFields (G.input.rightMarks v) :=
      expandedWord_value P.rightFields _ rightWord rightValue (G.input.rightMarks v)
    change G.weightedRead P.block _ _ pins = G.weightedRead P.block _ _ pins
    exact congrArg₂ (fun f g => G.weightedRead P.block f g pins) (funext left) (funext right)
  · intro bare
    constructor
    · intro v on
      change (G.input.leftMarks v).flatMap leftWord = []
      rw [bare.1 v on,List.flatMap_nil]
    · intro v on
      change (G.input.rightMarks v).flatMap rightWord = []
      rw [bare.2 v on,List.flatMap_nil]

set_option backward.isDefEq.respectTransparency false in
/-- The singleton-table completion cannot add new unmarked rays. -/
theorem unmarkedRays_productOneTable_subset :
    ResidueBoundaryGadget.unmarkedRays (ProductGrades P R roots) word ⊆
      ResidueBoundaryGadget.unmarkedRays (P := P) R word := by
  rintro _ ⟨_,⟨G,bare,live,rfl⟩,rfl⟩
  obtain ⟨H,_,read,unmarked⟩ := exists_originalBoundary_of_productOneTable P R roots word G
  exact ⟨H.tensor,⟨H,unmarked bare,read ▸ live,rfl⟩,congrArg (projectiveRay P.field.K) read⟩

end SymPlGH.TwoSorted
