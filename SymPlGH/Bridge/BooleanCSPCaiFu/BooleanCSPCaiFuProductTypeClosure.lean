module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOtherBlockProportionality

/-!
# Product-type closure for ordered Boolean tables

Cai–Fu's recovered full signature is a product of one retained
component and the other primitive components. At a fixed ordered
arity, multiplying two product-type tables multiplies their scalar
and unary witnesses and concatenates their lists of equality or
disequality constraints. This is the algebraic closure step needed
for recombining the compatible-type case of Theorem 3.5.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Product of two tables on the same ordered Boolean port set. -/
def caiFuTableMul
    {K : Type} [Mul K] {n : ℕ}
    (first second : (Fin n → Fin 2) → K)
    (bits : Fin n → Fin 2) : K :=
  first bits * second bits

/-- The product of two lists of parity indicators is the indicator
for the concatenation of their lists. -/
theorem caiFuParityIndicators_append
    {K : Type} [Field K] {n : ℕ}
    (first second :
      List (SymPlGH.Problem.CSP.BooleanPortParity n))
    (bits : Fin n → Fin 2) :
    (if ∀ relation ∈ first,
        relation.Holds bits then (1 : K) else 0) *
      (if ∀ relation ∈ second,
        relation.Holds bits then (1 : K) else 0) =
      if ∀ relation ∈ first ++ second,
        relation.Holds bits then 1 else 0 := by
  classical
  have happend :
      (∀ relation ∈ first ++ second,
        relation.Holds bits) ↔
      (∀ relation ∈ first,
        relation.Holds bits) ∧
      (∀ relation ∈ second,
        relation.Holds bits) := by
    constructor
    · intro hall
      constructor
      · intro relation hmem
        exact hall relation
          (List.mem_append.mpr (Or.inl hmem))
      · intro relation hmem
        exact hall relation
          (List.mem_append.mpr (Or.inr hmem))
    · rintro ⟨hfirst, hsecond⟩ relation hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hfirst relation hmem
      · exact hsecond relation hmem
  by_cases hfirst : ∀ relation ∈ first,
      relation.Holds bits
  · by_cases hsecond : ∀ relation ∈ second,
        relation.Holds bits
    · have hboth := happend.mpr ⟨hfirst, hsecond⟩
      simp only [ite_eq_left hfirst, ite_eq_left hsecond,
        ite_eq_left hboth, one_mul]
    · have hnot : ¬ ∀ relation ∈ first ++ second,
          relation.Holds bits := by
        intro hall
        exact hsecond (happend.mp hall).2
      simp only [ite_eq_left hfirst, ite_eq_right hsecond,
        ite_eq_right hnot, mul_zero]
  · have hnot : ¬ ∀ relation ∈ first ++ second,
        relation.Holds bits := by
      intro hall
      exact hfirst (happend.mp hall).1
    simp only [ite_eq_right hfirst, ite_eq_right hnot,
      zero_mul]

/-- Fixed-language product type is closed under pointwise
multiplication of two tables on the same ordered Boolean ports. -/
theorem caiFuOneTableProductType_mul
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ}
    (first second : (Fin n → Fin 2) → P.K)
    (hfirst : FixedLanguageProductType P
      (caiFuOneTableLanguage first))
    (hsecond : FixedLanguageProductType P
      (caiFuOneTableLanguage second)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTableMul first second)) := by
  classical
  dsimp [FixedLanguageProductType,
    caiFuOneTableLanguage] at hfirst hsecond ⊢
  intro label
  obtain ⟨scalarFirst, unaryFirst,
    relationsFirst, hvalueFirst⟩ := hfirst 0
  obtain ⟨scalarSecond, unarySecond,
    relationsSecond, hvalueSecond⟩ := hsecond 0
  refine ⟨scalarFirst * scalarSecond,
    (fun port state =>
      unaryFirst port state * unarySecond port state),
    relationsFirst ++ relationsSecond, ?_⟩
  intro bits
  have hfirstValue := hvalueFirst bits
  have hsecondValue := hvalueSecond bits
  change first bits = _ at hfirstValue
  change second bits = _ at hsecondValue
  change first bits * second bits = _
  rw [hfirstValue, hsecondValue]
  rw [Finset.prod_mul_distrib]
  rw [← caiFuParityIndicators_append
    relationsFirst relationsSecond bits]
  ring

/-- Pull a table back along an arbitrary ordered port map. Repeated
source ports are allowed and simply multiply their unary factors at
the same target port. -/
def caiFuTablePullback
    {K : Type} {m n : ℕ}
    (portMap : Fin m → Fin n)
    (table : (Fin m → Fin 2) → K)
    (bits : Fin n → Fin 2) : K :=
  table (fun port => bits (portMap port))

/-- Map the two endpoints of a parity relation to a larger ordered
port set, preserving its equality/disequality flag. -/
def caiFuParityRelationMap
    {m n : ℕ} (portMap : Fin m → Fin n)
    (relation :
      SymPlGH.Problem.CSP.BooleanPortParity m) :
    SymPlGH.Problem.CSP.BooleanPortParity n where
  left := portMap relation.left
  right := portMap relation.right
  unequal := relation.unequal

/-- The mapped parity relation holds exactly when the original holds on the mapped ports. -/
@[simp] theorem caiFuParityRelationMap_holds
    {m n : ℕ} (portMap : Fin m → Fin n)
    (relation :
      SymPlGH.Problem.CSP.BooleanPortParity m)
    (bits : Fin n → Fin 2) :
    (caiFuParityRelationMap portMap relation).Holds bits ↔
      relation.Holds (fun port => bits (portMap port)) := by
  rfl

/-- The product of all source unary factors equals the product of
the grouped target unary factors, even when `portMap` is not
injective. -/
theorem cai_fu_pulled_unary_product
    {K : Type} [Field K] {m n : ℕ}
    (portMap : Fin m → Fin n)
    (unary : Fin m → Fin 2 → K)
    (bits : Fin n → Fin 2) :
    (∏ target : Fin n,
      ∏ source : Fin m,
        if portMap source = target then
          unary source (bits target) else 1) =
      ∏ source : Fin m,
        unary source (bits (portMap source)) := by
  classical
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro source _
  simp

/-- Pulling a fixed product-type table back along any ordered port
map preserves the published product-type class. This transports
primitive block factors to their positions in the full signature. -/
theorem caiFuOneTableProductType_pullback
    (P : SymPlGH.Statement.Presentation 2)
    {m n : ℕ}
    (portMap : Fin m → Fin n)
    (table : (Fin m → Fin 2) → P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTablePullback portMap table)) := by
  classical
  dsimp [FixedLanguageProductType,
    caiFuOneTableLanguage] at hproduct ⊢
  intro label
  obtain ⟨scalar, unary, relations, hvalue⟩ :=
    hproduct 0
  let targetUnary : Fin n → Fin 2 → P.K :=
    fun target state =>
      ∏ source : Fin m,
        if portMap source = target then
          unary source state else 1
  let targetRelations :=
    relations.map (caiFuParityRelationMap portMap)
  refine ⟨scalar, targetUnary, targetRelations, ?_⟩
  intro bits
  have hrelation :
      (∀ relation ∈ targetRelations,
        relation.Holds bits) ↔
      ∀ relation ∈ relations,
        relation.Holds
          (fun port => bits (portMap port)) := by
    constructor
    · intro hall relation hmem
      exact (caiFuParityRelationMap_holds
        portMap relation bits).mp
        (hall (caiFuParityRelationMap portMap relation)
          (List.mem_map.mpr ⟨relation, hmem, rfl⟩))
    · intro hall relation hmem
      obtain ⟨sourceRelation, hsource, rfl⟩ :=
        List.mem_map.mp hmem
      exact (caiFuParityRelationMap_holds
        portMap sourceRelation bits).mpr
        (hall sourceRelation hsource)
  have hite :
      (if ∀ relation ∈ targetRelations,
        relation.Holds bits then (1 : P.K) else 0) =
      (if ∀ relation ∈ relations,
        relation.Holds
          (fun port => bits (portMap port)) then 1 else 0) := by
    by_cases hall : ∀ relation ∈ targetRelations,
        relation.Holds bits
    · simp only [ite_eq_left hall,
        ite_eq_left (hrelation.mp hall)]
    · have hnot : ¬ ∀ relation ∈ relations,
          relation.Holds
            (fun port => bits (portMap port)) := by
        intro hsource
        exact hall (hrelation.mpr hsource)
      simp only [ite_eq_right hall, ite_eq_right hnot]
  have htable := hvalue
    (fun port => bits (portMap port))
  change table (fun port => bits (portMap port)) = _
  rw [cai_fu_pulled_unary_product]
  rw [hite]
  exact htable

/-- The constant one table is product type with empty parity list. -/
theorem caiFuOneTableProductType_one
    (P : SymPlGH.Statement.Presentation 2)
    (n : ℕ) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun _ : Fin n → Fin 2 => (1 : P.K))) := by
  dsimp [FixedLanguageProductType,
    caiFuOneTableLanguage]
  intro label
  refine ⟨1, (fun _ _ => 1), [], ?_⟩
  intro bits
  simp

/-- A finite pointwise product of ordered product-type tables is
product type. This combines all lifted primitive block factors. -/
theorem caiFuOneTableProductType_finiteProduct
    (P : SymPlGH.Statement.Presentation 2)
    {n : ℕ} {Index : Type}
    [Fintype Index]
    (factor : Index → (Fin n → Fin 2) → P.K)
    (hfactor : ∀ index,
      FixedLanguageProductType P
        (caiFuOneTableLanguage (factor index))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun bits => ∏ index : Index,
          factor index bits)) := by
  classical
  have hfinite : ∀ indices : Finset Index,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (fun bits => ∏ index ∈ indices,
            factor index bits)) := by
    intro indices
    induction indices using Finset.induction_on with
    | empty =>
        simpa using caiFuOneTableProductType_one P n
    | @insert index indices hnot ih =>
        have hmul := caiFuOneTableProductType_mul
          P (factor index)
          (fun bits => ∏ other ∈ indices,
            factor other bits)
          (hfactor index) ih
        have htable :
            (fun bits : Fin n → Fin 2 =>
              ∏ other ∈ insert index indices,
                factor other bits) =
            caiFuTableMul (factor index)
              (fun bits => ∏ other ∈ indices,
                factor other bits) := by
          funext bits
          simp [caiFuTableMul, Finset.prod_insert,
            hnot]
        rw [htable]
        exact hmul
  simpa using hfinite Finset.univ

end SymPlGH.Bridge
