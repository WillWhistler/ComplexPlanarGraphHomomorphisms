module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductTables

/-!
# Finite framed families from graded product tables

The finite graded product families feed a periodic diagonal-gauge
construction. The framed unit and multiplication laws allow enumeration
of a framed label
for each degree-valid original table. A fixed periodic selector reads
that label in polynomial time on the public binary encoding.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open scoped Classical

/-- Graded product tables are closed under products with added degrees. -/
theorem productTableFinset_degree_mul_closed
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (firstDegree secondDegree : ℕ)
    (first second : α → K)
    (hfirst : first ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields
        ⟨firstDegree % order, Nat.mod_lt _ horder⟩)
    (hsecond : second ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields
        ⟨secondDegree % order, Nat.mod_lt _ horder⟩) :
    first * second ∈ gradedProductTableFinset fields order horder
      grade rootOrder hrootOrder hfields
        ⟨(firstDegree + secondDegree) % order,
          Nat.mod_lt _ horder⟩ := by
  have h := gradedProductTableFinset_mul_closed fields order horder
    grade rootOrder hrootOrder hfields
    ⟨firstDegree % order, Nat.mod_lt _ horder⟩
    ⟨secondDegree % order, Nat.mod_lt _ horder⟩
    first second hfirst hsecond
  simpa only [Nat.add_mod, Nat.mod_mod] using h

/-- The original product families normalized by a periodic gauge. -/
def framedProductTableFinset
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (residue : Fin framedOrder) : Finset (α → K) :=
  framedResidueTables gauge period originalOrder framedOrder horiginal
    (fun r => gradedProductTableFinset fields originalOrder horiginal
      grade rootOrder hrootOrder hfields r) residue

/-- The empty product is the unit of the framed family. -/
theorem one_mem_framedProductTableFinset
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (hperiod : 0 < period) (hframed : 0 < framedOrder) :
    (1 : α → K) ∈ framedProductTableFinset fields originalOrder
      horiginal grade rootOrder hrootOrder hfields gauge period
        framedOrder ⟨0, hframed⟩ := by
  exact one_mem_framedResidueTables gauge period originalOrder
    framedOrder hperiod horiginal hframed _
      (one_mem_gradedProductTableFinset fields originalOrder
        horiginal grade rootOrder hrootOrder hfields)

/-- The framed product families inherit graded multiplication. -/
theorem framedProductTableFinset_mul_closed
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (hperiod : 0 < period) (hframed : 0 < framedOrder)
    (horiginalPeriod : originalOrder ∣ period)
    (hframedPeriod : framedOrder ∣ period)
    (hgauge : ∀ x, gauge x ^ period = 1)
    (firstResidue secondResidue : Fin framedOrder)
    (first second : α → K)
    (hfirst : first ∈ framedProductTableFinset fields originalOrder
      horiginal grade rootOrder hrootOrder hfields gauge period
        framedOrder firstResidue)
    (hsecond : second ∈ framedProductTableFinset fields originalOrder
      horiginal grade rootOrder hrootOrder hfields gauge period
        framedOrder secondResidue) :
    first * second ∈ framedProductTableFinset fields originalOrder
      horiginal grade rootOrder hrootOrder hfields gauge period
        framedOrder
          ⟨(firstResidue.val + secondResidue.val) % framedOrder,
            Nat.mod_lt _ hframed⟩ := by
  exact framedResidueTables_mul_closed gauge period originalOrder
    framedOrder hperiod horiginal hframed horiginalPeriod
    hframedPeriod hgauge _
    (fun k j first second hf hs =>
      productTableFinset_degree_mul_closed fields originalOrder
        horiginal grade rootOrder hrootOrder hfields k j
        first second hf hs)
    firstResidue secondResidue first second hfirst hsecond

/-- A degree-valid original base label has a finite framed label
whose table is its exact diagonal-gauge normalization. -/
theorem exists_framedProductFieldLabel
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (hperiod : 0 < period) (hframed : 0 < framedOrder)
    (horiginalPeriod : originalOrder ∣ period)
    (hframedPeriod : framedOrder ∣ period)
    (hgauge : ∀ x, gauge x ^ period = 1)
    (degree : ℕ) (mark : Fin fields.length)
    (hgrade : grade mark =
      ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩) :
    ∃ target : Fin (framedTableFieldList
        (framedProductTableFinset fields originalOrder horiginal
          grade rootOrder hrootOrder hfields gauge period
          framedOrder)).length,
      (framedTableFieldGrade
        (framedProductTableFinset fields originalOrder horiginal
          grade rootOrder hrootOrder hfields gauge period
          framedOrder) target).val = degree % framedOrder ∧
      (framedTableFieldList
        (framedProductTableFinset fields originalOrder horiginal
          grade rootOrder hrootOrder hfields gauge period
          framedOrder)).get target =
        framedNormalizedTable gauge (fields.get mark) degree := by
  let family := fun r : Fin originalOrder =>
    gradedProductTableFinset fields originalOrder horiginal
      grade rootOrder hrootOrder hfields r
  let framed := fun r : Fin framedOrder =>
    framedResidueTables gauge period originalOrder framedOrder
      horiginal family r
  have hbase : fields.get mark ∈ family
      ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩ := by
    exact hgrade ▸ base_mem_gradedProductTableFinset fields
      originalOrder horiginal grade rootOrder hrootOrder hfields mark
  have hnormalized := framedNormalizedTable_mem_residue gauge
    period originalOrder framedOrder hperiod horiginal hframed
    horiginalPeriod hframedPeriod hgauge family degree
    (fields.get mark) hbase
  obtain ⟨target, htargetGrade, htargetTable⟩ :=
    exists_framedTableFieldLabel framed
      ⟨degree % framedOrder, Nat.mod_lt _ hframed⟩
      (framedNormalizedTable gauge (fields.get mark) degree)
      hnormalized
  exact ⟨target, congrArg Fin.val htargetGrade, htargetTable⟩

/-- A fixed degree-residue table chooses a finite framed label for
all legal original labels. Invalid grade pairs may use any label. -/
theorem exists_framedProductPeriodicLabelTable
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (hperiod : 0 < period) (hframed : 0 < framedOrder)
    (horiginalPeriod : originalOrder ∣ period)
    (hframedPeriod : framedOrder ∣ period)
    (hgauge : ∀ x, gauge x ^ period = 1) :
    ∃ table : Fin period → Fin fields.length →
        Fin (framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal
            grade rootOrder hrootOrder hfields gauge period
            framedOrder)).length,
      ∀ degree mark,
        grade mark =
          ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩ →
        (framedTableFieldGrade
          (framedProductTableFinset fields originalOrder horiginal
            grade rootOrder hrootOrder hfields gauge period
            framedOrder)
          (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark)).val =
            degree % framedOrder ∧
        (framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal
            grade rootOrder hrootOrder hfields gauge period
            framedOrder)).get
          (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark) =
            framedNormalizedTable gauge (fields.get mark) degree := by
  classical
  let framed := framedProductTableFinset fields originalOrder
    horiginal grade rootOrder hrootOrder hfields gauge period framedOrder
  have hone : (1 : α → K) ∈ framed ⟨0, hframed⟩ := by
    exact one_mem_framedProductTableFinset fields originalOrder
      horiginal grade rootOrder hrootOrder hfields gauge period
      framedOrder hperiod hframed
  obtain ⟨default, _, _⟩ :=
    exists_framedTableFieldLabel framed ⟨0, hframed⟩ 1 hone
  have hchoice (residue : Fin period) (mark : Fin fields.length) :
      ∃ target : Fin (framedTableFieldList framed).length,
        (grade mark =
          ⟨residue.val % originalOrder, Nat.mod_lt _ horiginal⟩ →
         (framedTableFieldGrade framed target).val =
             residue.val % framedOrder ∧
           (framedTableFieldList framed).get target =
             framedNormalizedTable gauge (fields.get mark)
               residue.val) := by
    by_cases hgrade : grade mark =
        ⟨residue.val % originalOrder, Nat.mod_lt _ horiginal⟩
    · obtain ⟨target, htargetGrade, htargetTable⟩ :=
        exists_framedProductFieldLabel fields originalOrder horiginal
          grade rootOrder hrootOrder hfields gauge period
          framedOrder hperiod hframed horiginalPeriod
          hframedPeriod hgauge residue.val mark hgrade
      exact ⟨target, fun _ => ⟨htargetGrade, htargetTable⟩⟩
    · exact ⟨default, fun h => False.elim (hgrade h)⟩
  choose table htable using hchoice
  refine ⟨table, ?_⟩
  intro degree mark hgrade
  have hgradeResidue : grade mark =
      ⟨(degree % period) % originalOrder,
        Nat.mod_lt _ horiginal⟩ := by
    apply Fin.ext
    simpa only [Nat.mod_mod_of_dvd degree horiginalPeriod]
      using congrArg Fin.val hgrade
  obtain ⟨htargetGrade, htargetTable⟩ :=
    htable ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark
      hgradeResidue
  constructor
  · simpa only [Nat.mod_mod_of_dvd degree hframedPeriod]
      using htargetGrade
  · simpa only [framedNormalizedTable_mod_period gauge
      (fields.get mark) period degree hgauge] using htargetTable

/-- The fixed label table has a standard polynomial-time binary
selector, with the same grade-matched table identity. -/
theorem exists_costedFramedProductLabelSelector
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period framedOrder : ℕ)
    (hperiod : 0 < period) (hframed : 0 < framedOrder)
    (horiginalPeriod : originalOrder ∣ period)
    (hframedPeriod : framedOrder ∣ period)
    (hgauge : ∀ x, gauge x ^ period = 1) :
    ∃ table : Fin period → Fin fields.length →
        Fin (framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal
            grade rootOrder hrootOrder hfields gauge period
            framedOrder)).length,
      ∃ label : ℕ → ℕ → ℕ,
        PlanarHom.Complexity.FP
          (PlanarHom.Complexity.BitEncoding.nat.prod
            PlanarHom.Complexity.BitEncoding.nat)
          PlanarHom.Complexity.BitEncoding.nat
          (fun p => label p.1 p.2) ∧
        (∀ degree (mark : Fin fields.length),
          label degree mark.val =
            (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark).val) ∧
        ∀ degree mark,
          grade mark =
            ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩ →
          (framedTableFieldGrade
            (framedProductTableFinset fields originalOrder horiginal
              grade rootOrder hrootOrder hfields gauge period
              framedOrder)
            (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark)).val =
              degree % framedOrder ∧
          (framedTableFieldList
            (framedProductTableFinset fields originalOrder horiginal
              grade rootOrder hrootOrder hfields gauge period
              framedOrder)).get
            (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark) =
              framedNormalizedTable gauge (fields.get mark) degree := by
  obtain ⟨table, htable⟩ := exists_framedProductPeriodicLabelTable
    fields originalOrder horiginal grade rootOrder hrootOrder hfields
    gauge period framedOrder hperiod hframed horiginalPeriod
    hframedPeriod hgauge
  obtain ⟨label, hfp, hlabel⟩ :=
    exists_periodicTypedFieldSelector period fields.length
      (framedTableFieldList
        (framedProductTableFinset fields originalOrder horiginal
          grade rootOrder hrootOrder hfields gauge period
          framedOrder)).length hperiod table
  exact ⟨table, label, hfp, hlabel, htable⟩

end SymPlGH.TwoSorted
