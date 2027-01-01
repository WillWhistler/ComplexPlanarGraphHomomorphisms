module

public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductWordProgram
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductWordWitness

/-!
# The finite one-table product palette

Compress every legal word of original unary marks to one official
label in the finite graded product family. The graph, block, and exact
value are unchanged, including parallel edges and isolated vertices.
The label fold has a source-paid standard-TM2 program; a whole-input
writer is treated separately.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- Fixed root-or-zero bounds on the two original unary palettes. -/
structure ProductRootResources {l r : ℕ}
    (P : Presentation l r) where
  leftOrder : ℕ
  leftPositive : 0 < leftOrder
  leftRootOrZero : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
    P.leftFields.get mark x = 0 ∨
      P.leftFields.get mark x ^ leftOrder = 1
  rightOrder : ℕ
  rightPositive : 0 < rightOrder
  rightRootOrZero : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
    P.rightFields.get mark y = 0 ∨
      P.rightFields.get mark y ^ rightOrder = 1

/-- Every product of left marks, indexed by its original grade. -/
def productLeftFamilies {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) :
    Fin R.leftOrder → Finset (Fin l → P.field.K) :=
  gradedProductTableFinset P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
    H.leftOrder H.leftPositive H.leftRootOrZero

/-- Every product of right marks, indexed by its original grade. -/
def productRightFamilies {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) :
    Fin R.rightOrder → Finset (Fin r → P.field.K) :=
  gradedProductTableFinset P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
    H.rightOrder H.rightPositive H.rightRootOrZero

/-- Give each table in each finite product family an official unary
label, retaining the original cross-shore block. -/
def productOneTablePresentation {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) : Presentation l r where
  field := P.field
  block := P.block
  leftFields := framedTableFieldList (productLeftFamilies P R H)
  rightFields := framedTableFieldList (productRightFamilies P R H)

/-- The official product labels retain their shore and grade. -/
def productOneTableResiduePalette {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) :
    ResiduePalette (productOneTablePresentation P R H) where
  leftOrder := R.leftOrder
  rightOrder := R.rightOrder
  leftPositive := R.leftPositive
  rightPositive := R.rightPositive
  left_grade := fun mark =>
    (framedTableFieldGrade (productLeftFamilies P R H) mark).val
  right_grade := fun mark =>
    (framedTableFieldGrade (productRightFamilies P R H) mark).val
  leftGrade_lt := fun mark =>
    (framedTableFieldGrade (productLeftFamilies P R H) mark).isLt
  rightGrade_lt := fun mark =>
    (framedTableFieldGrade (productRightFamilies P R H) mark).isLt

/-- The one label representing a left word. -/
def productLeftLabel {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P)
    (word : List (Fin P.leftFields.length)) :
    Fin (productOneTablePresentation P R H).leftFields.length :=
  (gradedProductWordFieldLabelProgram P.leftFields R.leftOrder
    R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
    H.leftOrder H.leftPositive H.leftRootOrZero).run word

/-- The one label representing a right word. -/
def productRightLabel {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P)
    (word : List (Fin P.rightFields.length)) :
    Fin (productOneTablePresentation P R H).rightFields.length :=
  (gradedProductWordFieldLabelProgram P.rightFields R.rightOrder
    R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
    H.rightOrder H.rightPositive H.rightRootOrZero).run word

/-- Replace each vertex's word by its single product-table label,
without editing the plane multigraph. -/
def productOneTableFieldedInput {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) (input : FieldedInput P) :
    FieldedInput (productOneTablePresentation P R H) where
  graph := input.graph
  leftMarks := fun v => [productLeftLabel P R H (input.leftMarks v)]
  rightMarks := fun v => [productRightLabel P R H (input.rightMarks v)]

/-- A legal original mark word becomes exactly one table at the
correct degree residue on each shore. -/
theorem productOneTableFieldedInput_singleLaw {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) (input : ResidueInput R) :
    (productOneTableResiduePalette P R H).SingleLaw
      (productOneTableFieldedInput P R H input.val) := by
  constructor
  · intro v
    refine ⟨productLeftLabel P R H (input.val.leftMarks v), rfl, ?_⟩
    have h := (gradedProductWordFieldLabelProgram_spec P.leftFields
      R.leftOrder R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
      H.leftOrder H.leftPositive H.leftRootOrZero
      (input.val.leftMarks v)).1
    have hv := input.property.1 v
    simpa [productOneTableFieldedInput,
      productOneTableResiduePalette, productLeftLabel,
      productLeftFamilies, gradedProductResidue] using
      congrArg Fin.val h |>.trans hv
  · intro v
    refine ⟨productRightLabel P R H (input.val.rightMarks v), rfl, ?_⟩
    have h := (gradedProductWordFieldLabelProgram_spec P.rightFields
      R.rightOrder R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
      H.rightOrder H.rightPositive H.rightRootOrZero
      (input.val.rightMarks v)).1
    have hv := input.property.2 v
    simpa [productOneTableFieldedInput,
      productOneTableResiduePalette, productRightLabel,
      productRightFamilies, gradedProductResidue] using
      congrArg Fin.val h |>.trans hv

/-- Compression as a proof-erased official one-table input. -/
def productOneTableInput {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) (input : ResidueInput R) :
    SingleResidueInput (productOneTableResiduePalette P R H) :=
  ⟨productOneTableFieldedInput P R H input.val,
    productOneTableFieldedInput_singleLaw P R H input⟩

/-- Word compression preserves the exact fixed-field value. -/
theorem productOneTableInput_value {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P) (input : ResidueInput R) :
    singleResidueValue (productOneTableResiduePalette P R H)
      (productOneTableInput P R H input) = residueValue R input := by
  unfold singleResidueValue residueValue
  rw [fieldedValue_eq_weightedBaseValue,
    fieldedValue_eq_weightedBaseValue]
  change input.val.graph.val.weightedBaseValue
      (Classical.choose input.val.graph.property) P.block
      (fun v x => ([(productLeftLabel P R H
        (input.val.leftMarks v))].map
          (fun label => (productOneTablePresentation P R H).leftFields.get
            label x)).prod)
      (fun v y => ([(productRightLabel P R H
        (input.val.rightMarks v))].map
          (fun label => (productOneTablePresentation P R H).rightFields.get
            label y)).prod) =
    input.val.graph.val.weightedBaseValue
      (Classical.choose input.val.graph.property) P.block
      (fun v x => ((input.val.leftMarks v).map
        (fun label => P.leftFields.get label x)).prod)
      (fun v y => ((input.val.rightMarks v).map
        (fun label => P.rightFields.get label y)).prod)
  congr 1
  · funext v x
    simp only [List.map_singleton, List.prod_cons,
      List.prod_nil, mul_one]
    have h := (gradedProductWordFieldLabelProgram_spec P.leftFields
      R.leftOrder R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
      H.leftOrder H.leftPositive H.leftRootOrZero
      (input.val.leftMarks v)).2
    simpa [productOneTablePresentation, productLeftLabel,
      List.map_singleton, List.prod_singleton,
      productLeftFamilies, gradedProductTable_apply] using
      congrArg (fun table : Fin l → P.field.K => table x) h
  · funext v y
    simp only [List.map_singleton, List.prod_cons,
      List.prod_nil, mul_one]
    have h := (gradedProductWordFieldLabelProgram_spec P.rightFields
      R.rightOrder R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
      H.rightOrder H.rightPositive H.rightRootOrZero
      (input.val.rightMarks v)).2
    simpa [productOneTablePresentation, productRightLabel,
      List.map_singleton, List.prod_singleton,
      productRightFamilies, gradedProductTable_apply] using
      congrArg (fun table : Fin r → P.field.K => table y) h

/-- Each original left mark is an official one-letter product label
at the same grade. -/
theorem productOneTable_leftBase {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P)
    (original : Fin P.leftFields.length) :
    ∃ mark : Fin (productOneTablePresentation P R H).leftFields.length,
      (productOneTableResiduePalette P R H).left_grade mark =
        R.left_grade original ∧
      (productOneTablePresentation P R H).leftFields.get mark =
        P.leftFields.get original := by
  have hbase : P.leftFields.get original ∈ productLeftFamilies P R H
      ⟨R.left_grade original, R.leftGrade_lt original⟩ :=
    base_mem_gradedProductTableFinset P.leftFields R.leftOrder
      R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
      H.leftOrder H.leftPositive H.leftRootOrZero original
  obtain ⟨mark, hgrade, htable⟩ :=
    exists_framedTableFieldLabel (productLeftFamilies P R H)
      ⟨R.left_grade original, R.leftGrade_lt original⟩
      (P.leftFields.get original) hbase
  exact ⟨mark, congrArg Fin.val hgrade, htable⟩

/-- Each original right mark is an official one-letter product label
at the same grade. -/
theorem productOneTable_rightBase {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P)
    (H : ProductRootResources P)
    (original : Fin P.rightFields.length) :
    ∃ mark : Fin (productOneTablePresentation P R H).rightFields.length,
      (productOneTableResiduePalette P R H).right_grade mark =
        R.right_grade original ∧
      (productOneTablePresentation P R H).rightFields.get mark =
        P.rightFields.get original := by
  have hbase : P.rightFields.get original ∈ productRightFamilies P R H
      ⟨R.right_grade original, R.rightGrade_lt original⟩ :=
    base_mem_gradedProductTableFinset P.rightFields R.rightOrder
      R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
      H.rightOrder H.rightPositive H.rightRootOrZero original
  obtain ⟨mark, hgrade, htable⟩ :=
    exists_framedTableFieldLabel (productRightFamilies P R H)
      ⟨R.right_grade original, R.rightGrade_lt original⟩
      (P.rightFields.get original) hbase
  exact ⟨mark, congrArg Fin.val hgrade, htable⟩

end SymPlGH.TwoSorted
