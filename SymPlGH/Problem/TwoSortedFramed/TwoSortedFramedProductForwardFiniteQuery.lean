module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductGauge
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# Forward reduction for finite framed product palettes

Finite graded products and periodic diagonal gauges compile each legal
one-table source vertex to a label in the finite framed palette. The
one-query reduction uses the official plane-graph word and verifies
both the selected table identity and the framed residue promise.

This is the forward language translation. It assumes no shift gadgets
and makes no reverse simulation claim.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted
open scoped Classical BigOperators
open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The fielded value of the degree-mapped framed input is the original fielded value. -/
theorem fieldedValue_degreeMappedFramedInput
    {l r : ℕ} (P : Presentation l r)
    (leftGauge : Fin l → P.field.K)
    (rightGauge : Fin r → P.field.K)
    (leftFields : List (Fin l → P.field.K))
    (rightFields : List (Fin r → P.field.K))
    (leftMap : ℕ → Fin P.leftFields.length → Fin leftFields.length)
    (rightMap : ℕ → Fin P.rightFields.length → Fin rightFields.length)
    (input : FieldedInput P)
    (hleft : ∀ v x,
      (((input.leftMarks v).map
        (leftMap (input.graph.val.leftDegree v))).map
          (fun mark => leftFields.get mark x)).prod *
          leftGauge x ^ input.graph.val.leftDegree v =
        ((input.leftMarks v).map
          (fun mark => P.leftFields.get mark x)).prod)
    (hright : ∀ v y,
      (((input.rightMarks v).map
        (rightMap (input.graph.val.rightDegree v))).map
          (fun mark => rightFields.get mark y)).prod *
          rightGauge y ^ input.graph.val.rightDegree v =
        ((input.rightMarks v).map
          (fun mark => P.rightFields.get mark y)).prod) :
    fieldedValue (framedGaugePresentation P leftGauge rightGauge
      leftFields rightFields)
      (degreeMappedFieldedInput P
        (framedGaugePresentation P leftGauge rightGauge
          leftFields rightFields) leftMap rightMap input) =
      fieldedValue P input := by
  rw [fieldedValue_eq_weightedBaseValue,
    fieldedValue_eq_weightedBaseValue]
  change input.graph.val.weightedBaseValue
      (Classical.choose input.graph.property)
      (fun x y => leftGauge x * P.block x y * rightGauge y)
      (fun v x => (((input.leftMarks v).map
        (leftMap (input.graph.val.leftDegree v))).map
          (fun mark => leftFields.get mark x)).prod)
      (fun v y => (((input.rightMarks v).map
        (rightMap (input.graph.val.rightDegree v))).map
          (fun mark => rightFields.get mark y)).prod) =
    input.graph.val.weightedBaseValue
      (Classical.choose input.graph.property) P.block
      (fun v x => ((input.leftMarks v).map
        (fun mark => P.leftFields.get mark x)).prod)
      (fun v y => ((input.rightMarks v).map
        (fun mark => P.rightFields.get mark y)).prod)
  rw [GraphCode.weightedBaseValue_gauge]
  simp only [hleft, hright]

/-- Pointwise table identities suffice on the one-table-per-vertex
residue language, including isolated vertices. -/
theorem singleResidueValue_degreeMappedFramedInput
    {l r : ℕ} (P : Presentation l r)
    (leftGauge : Fin l → P.field.K)
    (rightGauge : Fin r → P.field.K)
    (leftFields : List (Fin l → P.field.K))
    (rightFields : List (Fin r → P.field.K))
    (R : ResiduePalette P)
    (leftMap : ℕ → Fin P.leftFields.length → Fin leftFields.length)
    (rightMap : ℕ → Fin P.rightFields.length → Fin rightFields.length)
    (hleftTable : ∀ degree mark x,
      R.left_grade mark = degree % R.leftOrder →
        leftFields.get (leftMap degree mark) x *
          leftGauge x ^ degree = P.leftFields.get mark x)
    (hrightTable : ∀ degree mark y,
      R.right_grade mark = degree % R.rightOrder →
        rightFields.get (rightMap degree mark) y *
          rightGauge y ^ degree = P.rightFields.get mark y)
    (input : SingleResidueInput R) :
    fieldedValue (framedGaugePresentation P leftGauge rightGauge
      leftFields rightFields)
      (degreeMappedFieldedInput P
        (framedGaugePresentation P leftGauge rightGauge
          leftFields rightFields) leftMap rightMap input.val) =
      singleResidueValue R input := by
  change fieldedValue (framedGaugePresentation P leftGauge rightGauge
    leftFields rightFields)
      (degreeMappedFieldedInput P
        (framedGaugePresentation P leftGauge rightGauge
          leftFields rightFields) leftMap rightMap input.val) =
      fieldedValue P input.val
  apply fieldedValue_degreeMappedFramedInput
  · intro v x
    obtain ⟨mark, hmarks, hgrade⟩ := input.property.1 v
    rw [hmarks]
    simp only [List.map_singleton, List.prod_singleton]
    exact hleftTable _ mark x hgrade
  · intro v y
    obtain ⟨mark, hmarks, hgrade⟩ := input.property.2 v
    rw [hmarks]
    simp only [List.map_singleton, List.prod_singleton]
    exact hrightTable _ mark y hgrade

/-- Exact algebraic data for both shores of a framed product
construction. The shift gadgets used for the reverse reduction are
separate resources. -/
structure FramedProductData {l r : ℕ}
    (P : Presentation l r) (R : ResiduePalette P) where
  leftRootOrder : ℕ
  leftRootPositive : 0 < leftRootOrder
  leftRootOrZero : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
    P.leftFields.get mark x = 0 ∨
      P.leftFields.get mark x ^ leftRootOrder = 1
  rightRootOrder : ℕ
  rightRootPositive : 0 < rightRootOrder
  rightRootOrZero : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
    P.rightFields.get mark y = 0 ∨
      P.rightFields.get mark y ^ rightRootOrder = 1
  leftGauge : Fin l → P.field.K
  rightGauge : Fin r → P.field.K
  leftPeriod : ℕ
  rightPeriod : ℕ
  leftPeriodPositive : 0 < leftPeriod
  rightPeriodPositive : 0 < rightPeriod
  leftOriginalPeriod : R.leftOrder ∣ leftPeriod
  rightOriginalPeriod : R.rightOrder ∣ rightPeriod
  leftGaugeOrder : ∀ x, leftGauge x ^ leftPeriod = 1
  rightGaugeOrder : ∀ y, rightGauge y ^ rightPeriod = 1
  leftFramedOrder : ℕ
  rightFramedOrder : ℕ
  leftFramedPositive : 0 < leftFramedOrder
  rightFramedPositive : 0 < rightFramedOrder
  leftFramedDivides : leftFramedOrder ∣ R.leftOrder
  rightFramedDivides : rightFramedOrder ∣ R.rightOrder

/-- Root-or-zero base tables and finite-order diagonal gauges supply
all periods required by the forward framed-product construction. -/
def FramedProductData.ofFiniteOrder
    {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
    (leftRootOrder : ℕ) (hleftRootPositive : 0 < leftRootOrder)
    (hleftRoots : ∀ mark : Fin P.leftFields.length, ∀ x : Fin l,
      P.leftFields.get mark x = 0 ∨
        P.leftFields.get mark x ^ leftRootOrder = 1)
    (rightRootOrder : ℕ) (hrightRootPositive : 0 < rightRootOrder)
    (hrightRoots : ∀ mark : Fin P.rightFields.length, ∀ y : Fin r,
      P.rightFields.get mark y = 0 ∨
        P.rightFields.get mark y ^ rightRootOrder = 1)
    (leftGauge : Fin l → P.field.K)
    (hleftGauge : ∀ x, IsOfFinOrder (leftGauge x))
    (rightGauge : Fin r → P.field.K)
    (hrightGauge : ∀ y, IsOfFinOrder (rightGauge y))
    (leftFramedOrder : ℕ) (hleftFramedPositive : 0 < leftFramedOrder)
    (hleftFramedDivides : leftFramedOrder ∣ R.leftOrder)
    (rightFramedOrder : ℕ) (hrightFramedPositive : 0 < rightFramedOrder)
    (hrightFramedDivides : rightFramedOrder ∣ R.rightOrder) :
    FramedProductData P R := by
  let hleftPeriod :=
    exists_framedGaugeGradedPeriod_of_finiteOrder leftGauge
      R.leftOrder leftFramedOrder R.leftPositive
      hleftFramedDivides hleftGauge
  let leftPeriod := Classical.choose hleftPeriod
  have ⟨hleftPeriodPositive, hleftOriginalPeriod,
      _, hleftGaugeOrder⟩ := Classical.choose_spec hleftPeriod
  let hrightPeriod :=
    exists_framedGaugeGradedPeriod_of_finiteOrder rightGauge
      R.rightOrder rightFramedOrder R.rightPositive
      hrightFramedDivides hrightGauge
  let rightPeriod := Classical.choose hrightPeriod
  have ⟨hrightPeriodPositive, hrightOriginalPeriod,
      _, hrightGaugeOrder⟩ := Classical.choose_spec hrightPeriod
  exact {
    leftRootOrder := leftRootOrder
    leftRootPositive := hleftRootPositive
    leftRootOrZero := hleftRoots
    rightRootOrder := rightRootOrder
    rightRootPositive := hrightRootPositive
    rightRootOrZero := hrightRoots
    leftGauge := leftGauge
    rightGauge := rightGauge
    leftPeriod := leftPeriod
    rightPeriod := rightPeriod
    leftPeriodPositive := hleftPeriodPositive
    rightPeriodPositive := hrightPeriodPositive
    leftOriginalPeriod := hleftOriginalPeriod
    rightOriginalPeriod := hrightOriginalPeriod
    leftGaugeOrder := hleftGaugeOrder
    rightGaugeOrder := hrightGaugeOrder
    leftFramedOrder := leftFramedOrder
    rightFramedOrder := rightFramedOrder
    leftFramedPositive := hleftFramedPositive
    rightFramedPositive := hrightFramedPositive
    leftFramedDivides := hleftFramedDivides
    rightFramedDivides := hrightFramedDivides }


/-- Normalized left product tables at every framed residue. -/
def FramedProductData.leftFamilies {l r : ℕ}
    {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R) :
    Fin D.leftFramedOrder → Finset (Fin l → P.field.K) :=
  framedProductTableFinset P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
    D.leftRootOrder D.leftRootPositive D.leftRootOrZero
    D.leftGauge D.leftPeriod D.leftFramedOrder

/-- Normalized right product tables at every framed residue. -/
def FramedProductData.rightFamilies {l r : ℕ}
    {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R) :
    Fin D.rightFramedOrder → Finset (Fin r → P.field.K) :=
  framedProductTableFinset P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
    D.rightRootOrder D.rightRootPositive D.rightRootOrZero
    D.rightGauge D.rightPeriod D.rightFramedOrder

/-- The finite two-sorted palette obtained from the framed families. -/
def FramedProductData.presentation {l r : ℕ}
    {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R) : Presentation l r :=
  framedFiniteFamilyPresentation P D.leftGauge D.rightGauge
    D.leftFamilies D.rightFamilies

/-- The output table labels retain their framed degree grades. -/
def FramedProductData.residuePalette {l r : ℕ}
    {P : Presentation l r} {R : ResiduePalette P}
    (D : FramedProductData P R) : ResiduePalette D.presentation :=
  framedFiniteFamilyResiduePalette P D.leftGauge D.rightGauge
    D.leftFramedPositive D.rightFramedPositive
    D.leftFamilies D.rightFamilies

/-- Degree-dependent relabelling preserves the one-table residue
promise when its label map preserves the required grade. -/
theorem degreeMappedSingleResidue_law
    {l r : ℕ} (Q P : Presentation l r)
    (RQ : ResiduePalette Q) (RP : ResiduePalette P)
    (leftMap : ℕ → Fin Q.leftFields.length → Fin P.leftFields.length)
    (rightMap : ℕ → Fin Q.rightFields.length → Fin P.rightFields.length)
    (hleftGrade : ∀ degree mark,
      RQ.left_grade mark = degree % RQ.leftOrder →
        RP.left_grade (leftMap degree mark) =
          degree % RP.leftOrder)
    (hrightGrade : ∀ degree mark,
      RQ.right_grade mark = degree % RQ.rightOrder →
        RP.right_grade (rightMap degree mark) =
          degree % RP.rightOrder)
    (input : SingleResidueInput RQ) :
    RP.SingleLaw (degreeMappedFieldedInput Q P leftMap rightMap
      input.val) := by
  constructor
  · intro v
    obtain ⟨mark, hmarks, hgrade⟩ := input.property.1 v
    refine ⟨leftMap (input.val.graph.val.leftDegree v) mark, ?_, ?_⟩
    · simp [degreeMappedFieldedInput, hmarks]
    · exact hleftGrade _ mark hgrade
  · intro v
    obtain ⟨mark, hmarks, hgrade⟩ := input.property.2 v
    refine ⟨rightMap (input.val.graph.val.rightDegree v) mark, ?_, ?_⟩
    · simp [degreeMappedFieldedInput, hmarks]
    · exact hrightGrade _ mark hgrade

set_option backward.isDefEq.respectTransparency false in
/-- The costed framed translation lands in the official one-table
residue language when its selected labels have the required grades. -/
def originalSingleResidueToFramedSingleResidueFiniteQuery
    {l r : ℕ} (P : Presentation l r)
    (leftGauge : Fin l → P.field.K)
    (rightGauge : Fin r → P.field.K)
    (leftFields : List (Fin l → P.field.K))
    (rightFields : List (Fin r → P.field.K))
    (R : ResiduePalette P)
    (Rframed : ResiduePalette
      (framedGaugePresentation P leftGauge rightGauge
        leftFields rightFields))
    (leftMap : ℕ → Fin P.leftFields.length → Fin leftFields.length)
    (rightMap : ℕ → Fin P.rightFields.length → Fin rightFields.length)
    (leftLabel rightLabel : ℕ → ℕ → ℕ)
    (hleftFP : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat (fun p => leftLabel p.1 p.2))
    (hrightFP : FP (BitEncoding.nat.prod BitEncoding.nat)
      BitEncoding.nat (fun p => rightLabel p.1 p.2))
    (hleftEq : ∀ degree mark,
      leftLabel degree mark.val = (leftMap degree mark).val)
    (hrightEq : ∀ degree mark,
      rightLabel degree mark.val = (rightMap degree mark).val)
    (hleftTable : ∀ degree mark x,
      R.left_grade mark = degree % R.leftOrder →
        leftFields.get (leftMap degree mark) x *
          leftGauge x ^ degree = P.leftFields.get mark x)
    (hrightTable : ∀ degree mark y,
      R.right_grade mark = degree % R.rightOrder →
        rightFields.get (rightMap degree mark) y *
          rightGauge y ^ degree = P.rightFields.get mark y)
    (hleftGrade : ∀ degree mark,
      R.left_grade mark = degree % R.leftOrder →
        Rframed.left_grade (leftMap degree mark) =
          degree % Rframed.leftOrder)
    (hrightGrade : ∀ degree mark,
      R.right_grade mark = degree % R.rightOrder →
        Rframed.right_grade (rightMap degree mark) =
          degree % Rframed.rightOrder) :
    StructuredFiniteQuery
      (singleResidueBits R) (singleResidueBits Rframed)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (singleResidueValue R) (singleResidueValue Rframed) :=
  ({ transformProgram := by
       let raw := (degreeMappedFieldedInputProgram P
         (framedGaugePresentation P leftGauge rightGauge
           leftFields rightFields) leftMap rightMap
         leftLabel rightLabel hleftFP hrightFP hleftEq hrightEq).restrictInput
           (predicate := R.SingleLaw)
       have hcert : ∀ input : SingleResidueInput R,
           Rframed.SingleLaw (raw.run input) := by
         intro input
         change Rframed.SingleLaw
           ((degreeMappedFieldedInputProgram P
             (framedGaugePresentation P leftGauge rightGauge
               leftFields rightFields) leftMap rightMap
             leftLabel rightLabel hleftFP hrightFP hleftEq hrightEq).run
               input.val)
         rw [degreeMappedFieldedInputProgram_run]
         exact degreeMappedSingleResidue_law P
           (framedGaugePresentation P leftGauge rightGauge
             leftFields rightFields) R Rframed leftMap rightMap
           hleftGrade hrightGrade input
       exact raw.certifyOutput hcert
     recoverProgram := projectSecond (singleResidueBits R)
       (SymPlGH.Bridge.valueBitEncoding
         P.field.toValueCodecPresentation)
     correct := by
       intro input
       change fieldedValue (framedGaugePresentation P leftGauge
         rightGauge leftFields rightFields)
         ((degreeMappedFieldedInputProgram P
           (framedGaugePresentation P leftGauge rightGauge
             leftFields rightFields) leftMap rightMap
           leftLabel rightLabel hleftFP hrightFP hleftEq hrightEq).run
             input.val) = singleResidueValue R input
       rw [degreeMappedFieldedInputProgram_run]
       exact singleResidueValue_degreeMappedFramedInput P
         leftGauge rightGauge leftFields rightFields R leftMap rightMap
         hleftTable hrightTable input } :
    ProgramRecovery
      (singleResidueBits R) (singleResidueBits Rframed)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (singleResidueValue R) (singleResidueValue Rframed)).toStructuredFiniteQuery 0

set_option backward.isDefEq.respectTransparency false in
/-- Translate each legal table to its framed counterpart on precisely
the same graph. -/
theorem FramedProductData.exists_forwardSingleResidueFiniteQuery_preservingGraph
    {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
    (D : FramedProductData P R) :
    ∃ reduction : StructuredFiniteQuery
      (singleResidueBits R)
      (singleResidueBits D.residuePalette)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (singleResidueValue R) (singleResidueValue D.residuePalette),
      ∀ input output, output ∈ reduction.queries input → output.val.graph = input.val.graph := by
  obtain ⟨leftTable, leftLabel, hleftFP, hleftEq, hleftLaw⟩ :=
    exists_costedFramedProductLabelSelector P.leftFields
      R.leftOrder R.leftPositive
      (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩)
      D.leftRootOrder D.leftRootPositive D.leftRootOrZero
      D.leftGauge D.leftPeriod D.leftFramedOrder
      D.leftPeriodPositive D.leftFramedPositive
      D.leftOriginalPeriod (D.leftFramedDivides.trans D.leftOriginalPeriod)
      D.leftGaugeOrder
  obtain ⟨rightTable, rightLabel, hrightFP, hrightEq, hrightLaw⟩ :=
    exists_costedFramedProductLabelSelector P.rightFields
      R.rightOrder R.rightPositive
      (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩)
      D.rightRootOrder D.rightRootPositive D.rightRootOrZero
      D.rightGauge D.rightPeriod D.rightFramedOrder
      D.rightPeriodPositive D.rightFramedPositive
      D.rightOriginalPeriod (D.rightFramedDivides.trans D.rightOriginalPeriod)
      D.rightGaugeOrder
  let leftMap : ℕ → Fin P.leftFields.length → Fin D.presentation.leftFields.length :=
    fun degree mark => leftTable
      ⟨degree % D.leftPeriod, Nat.mod_lt _ D.leftPeriodPositive⟩ mark
  let rightMap : ℕ → Fin P.rightFields.length → Fin D.presentation.rightFields.length :=
    fun degree mark => rightTable
      ⟨degree % D.rightPeriod, Nat.mod_lt _ D.rightPeriodPositive⟩ mark
  have hleftLabel : ∀ degree mark,
      leftLabel degree mark.val = (leftMap degree mark).val := by
    intro degree mark
    exact hleftEq degree mark
  have hrightLabel : ∀ degree mark,
      rightLabel degree mark.val = (rightMap degree mark).val := by
    intro degree mark
    exact hrightEq degree mark
  have hleftTable : ∀ degree mark x,
      R.left_grade mark = degree % R.leftOrder →
        (framedTableFieldList D.leftFamilies).get (leftMap degree mark) x *
          D.leftGauge x ^ degree = P.leftFields.get mark x := by
    intro degree mark x hgrade
    have hgradeFin :
        (⟨R.left_grade mark, R.leftGrade_lt mark⟩ : Fin R.leftOrder) =
          ⟨degree % R.leftOrder,
            Nat.mod_lt _ R.leftPositive⟩ := Fin.ext hgrade
    have htable := (hleftLaw degree mark hgradeFin).2
    change (framedTableFieldList D.leftFamilies).get
        (leftMap degree mark) =
      framedNormalizedTable D.leftGauge
        (P.leftFields.get mark) degree at htable
    change (framedTableFieldList D.leftFamilies).get
        (leftMap degree mark) x * D.leftGauge x ^ degree =
          P.leftFields.get mark x
    rw [htable]
    exact framedNormalizedTable_mul_gauge D.leftGauge
      (P.leftFields.get mark) D.leftPeriod degree
      D.leftPeriodPositive D.leftGaugeOrder x
  have hrightTable : ∀ degree mark y,
      R.right_grade mark = degree % R.rightOrder →
        (framedTableFieldList D.rightFamilies).get (rightMap degree mark) y *
          D.rightGauge y ^ degree = P.rightFields.get mark y := by
    intro degree mark y hgrade
    have hgradeFin :
        (⟨R.right_grade mark, R.rightGrade_lt mark⟩ : Fin R.rightOrder) =
          ⟨degree % R.rightOrder,
            Nat.mod_lt _ R.rightPositive⟩ := Fin.ext hgrade
    have htable := (hrightLaw degree mark hgradeFin).2
    change (framedTableFieldList D.rightFamilies).get
        (rightMap degree mark) =
      framedNormalizedTable D.rightGauge
        (P.rightFields.get mark) degree at htable
    change (framedTableFieldList D.rightFamilies).get
        (rightMap degree mark) y * D.rightGauge y ^ degree =
          P.rightFields.get mark y
    rw [htable]
    exact framedNormalizedTable_mul_gauge D.rightGauge
      (P.rightFields.get mark) D.rightPeriod degree
      D.rightPeriodPositive D.rightGaugeOrder y
  have hleftGrade : ∀ degree mark,
      R.left_grade mark = degree % R.leftOrder →
        D.residuePalette.left_grade (leftMap degree mark) =
          degree % D.residuePalette.leftOrder := by
    intro degree mark hgrade
    have hgradeFin :
        (⟨R.left_grade mark, R.leftGrade_lt mark⟩ : Fin R.leftOrder) =
          ⟨degree % R.leftOrder,
            Nat.mod_lt _ R.leftPositive⟩ := Fin.ext hgrade
    change (framedTableFieldGrade D.leftFamilies
      (leftMap degree mark)).val = degree % D.leftFramedOrder
    exact (hleftLaw degree mark hgradeFin).1
  have hrightGrade : ∀ degree mark,
      R.right_grade mark = degree % R.rightOrder →
        D.residuePalette.right_grade (rightMap degree mark) =
          degree % D.residuePalette.rightOrder := by
    intro degree mark hgrade
    have hgradeFin :
        (⟨R.right_grade mark, R.rightGrade_lt mark⟩ : Fin R.rightOrder) =
          ⟨degree % R.rightOrder,
            Nat.mod_lt _ R.rightPositive⟩ := Fin.ext hgrade
    change (framedTableFieldGrade D.rightFamilies
      (rightMap degree mark)).val = degree % D.rightFramedOrder
    exact (hrightLaw degree mark hgradeFin).1
  refine ⟨originalSingleResidueToFramedSingleResidueFiniteQuery P
    D.leftGauge D.rightGauge
    (framedTableFieldList D.leftFamilies)
    (framedTableFieldList D.rightFamilies) R D.residuePalette
    leftMap rightMap leftLabel rightLabel
    hleftFP hrightFP hleftLabel hrightLabel
    hleftTable hrightTable hleftGrade hrightGrade, ?_⟩
  intro input output member
  simp only [originalSingleResidueToFramedSingleResidueFiniteQuery,
    ProgramRecovery.toStructuredFiniteQuery_queries,List.mem_singleton] at member
  subst output
  change ((degreeMappedFieldedInputProgram P D.presentation leftMap rightMap leftLabel rightLabel
    hleftFP hrightFP hleftLabel hrightLabel).run input.val).graph = input.val.graph
  rw [degreeMappedFieldedInputProgram_run]
  rfl

/-- Finite graded product tables give an exact costed one-query translation
between the original and framed one-table residue languages. -/
theorem FramedProductData.exists_forwardSingleResidueFiniteQuery
    {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
    (D : FramedProductData P R) :
    Nonempty (StructuredFiniteQuery
      (singleResidueBits R)
      (singleResidueBits D.residuePalette)
      (SymPlGH.Bridge.valueBitEncoding P.field.toValueCodecPresentation)
      (SymPlGH.Bridge.valueBitEncoding P.field.toValueCodecPresentation)
      (singleResidueValue R) (singleResidueValue D.residuePalette)) := by
  obtain ⟨reduction,_⟩ := D.exists_forwardSingleResidueFiniteQuery_preservingGraph P R
  exact ⟨reduction⟩

end SymPlGH.TwoSorted
