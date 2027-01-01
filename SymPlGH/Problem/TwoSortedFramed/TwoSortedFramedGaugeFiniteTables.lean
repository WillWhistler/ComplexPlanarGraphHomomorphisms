module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeFieldWriter
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugeTranslation
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugePeriodicSelector
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedExactPhase

/-!
# Finite table families under a periodic diagonal gauge

For a fixed palette, a diagonal gauge with root-of-unity entries has a
common positive period. Normalizing any table by the gauge to the
vertex degree therefore produces only finitely many tables. This is
the finite-table part of the framing construction.
The graded table families below retain their residue labels, including
when the two shores have different residue orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

/-- Normalize a unary table by the inverse diagonal gauge on each
incident edge. -/
def framedNormalizedTable {α K : Type*} [Field K]
    (gauge table : α → K) (degree : ℕ) : α → K :=
  fun x => (gauge x)⁻¹ ^ degree * table x

/-- A fixed finite coordinate set turns pointwise finite-order gauges
into one common period for the table construction. -/
theorem exists_framedGaugePeriod_of_finiteOrder
    {α K : Type*} [Fintype α] [Field K]
    (gauge : α → K) (horder : ∀ x, IsOfFinOrder (gauge x)) :
    ∃ period : ℕ, 0 < period ∧ ∀ x, gauge x ^ period = 1 :=
  finiteCommonRootOrder_of_finiteOrder gauge horder

/-- The common gauge period can also preserve the original grade and
every divisor grade used by a framed member. -/
theorem exists_framedGaugeGradedPeriod_of_finiteOrder
    {α K : Type*} [Fintype α] [Field K]
    (gauge : α → K) (originalOrder framedOrder : ℕ)
    (horiginal : 0 < originalOrder)
    (hdivisor : framedOrder ∣ originalOrder)
    (horder : ∀ x, IsOfFinOrder (gauge x)) :
    ∃ period : ℕ,
      0 < period ∧ originalOrder ∣ period ∧
        framedOrder ∣ period ∧
        ∀ x, gauge x ^ period = 1 := by
  obtain ⟨order, hpositive, hroot⟩ :=
    exists_framedGaugePeriod_of_finiteOrder gauge horder
  refine ⟨originalOrder * order, Nat.mul_pos horiginal hpositive,
    ⟨order, rfl⟩, hdivisor.trans ⟨order, rfl⟩, ?_⟩
  intro x
  rw [Nat.mul_comm originalOrder order, pow_mul, hroot x, one_pow]

/-- A common positive order for the gauge makes normalization periodic
in the vertex degree. -/
theorem framedNormalizedTable_mod_period {α K : Type*} [Field K]
    (gauge table : α → K) (period degree : ℕ)
    (horder : ∀ x, gauge x ^ period = 1) :
    framedNormalizedTable gauge table degree =
      framedNormalizedTable gauge table (degree % period) := by
  funext x
  have hinv : (gauge x)⁻¹ ^ period = 1 := by
    rw [inv_pow, horder x, inv_one]
  have hp (a : K) (h : a ^ period = 1) :
      a ^ degree = a ^ (degree % period) := by
    calc
      a ^ degree = a ^ (degree % period + period * (degree / period)) := by
        rw [Nat.mod_add_div]
      _ = a ^ (degree % period) * (a ^ period) ^ (degree / period) := by
        rw [pow_add, pow_mul]
      _ = a ^ (degree % period) := by simp [h]
  exact congrArg (fun a => a * table x) (hp _ hinv)

/-- Reattaching the gauge factor on each edge recovers the original
table. The common-order hypothesis ensures every gauge entry is a unit. -/
theorem framedNormalizedTable_mul_gauge {α K : Type*} [Field K]
    (gauge table : α → K) (period degree : ℕ)
    (hperiod : 0 < period)
    (horder : ∀ x, gauge x ^ period = 1) (x : α) :
    framedNormalizedTable gauge table degree x *
        gauge x ^ degree = table x := by
  have hunit : gauge x ≠ 0 := by
    intro hz
    have hp := horder x
    simp [hz, zero_pow (Nat.ne_of_gt hperiod)] at hp
  simp only [framedNormalizedTable]
  calc
    (gauge x)⁻¹ ^ degree * table x * gauge x ^ degree =
        ((gauge x)⁻¹ * gauge x) ^ degree * table x := by
      rw [mul_pow]
      ring
    _ = table x := by simp [hunit]

/-- Normalization respects pointwise multiplication and adds the two
degree labels. -/
theorem framedNormalizedTable_mul {α K : Type*} [Field K]
    (gauge first second : α → K) (firstDegree secondDegree : ℕ) :
    framedNormalizedTable gauge first firstDegree *
        framedNormalizedTable gauge second secondDegree =
      framedNormalizedTable gauge (first * second)
        (firstDegree + secondDegree) := by
  funext x
  simp only [framedNormalizedTable, Pi.mul_apply, pow_add]
  ring

/-- The finite framed family at one residue. A representative degree
is enough because the original grade and the gauge both repeat within
the common period. -/
def framedResidueTables {α K : Type*} [Field K]
    (gauge : α → K) (period originalOrder framedOrder : ℕ)
    (horiginal : 0 < originalOrder)
    (tables : Fin originalOrder → Finset (α → K))
    (residue : Fin framedOrder) : Finset (α → K) :=
  (Finset.univ : Finset (Fin period)).biUnion fun degree =>
    if degree.val % framedOrder = residue.val then
      (tables ⟨degree.val % originalOrder,
        Nat.mod_lt _ horiginal⟩).image
          (fun table => framedNormalizedTable gauge table degree.val)
    else ∅

/-- Membership in a framed residue family has a degree and original
table witness within the common finite period. -/
theorem mem_framedResidueTables_iff {α K : Type*} [Field K]
    (gauge : α → K) (period originalOrder framedOrder : ℕ)
    (horiginal : 0 < originalOrder)
    (tables : Fin originalOrder → Finset (α → K))
    (residue : Fin framedOrder) (table : α → K) :
    table ∈ framedResidueTables gauge period originalOrder
        framedOrder horiginal tables residue ↔
      ∃ degree : Fin period,
        degree.val % framedOrder = residue.val ∧
        ∃ original ∈ tables
          ⟨degree.val % originalOrder, Nat.mod_lt _ horiginal⟩,
          table = framedNormalizedTable gauge original degree.val := by
  constructor
  · intro h
    unfold framedResidueTables at h
    obtain ⟨degree, _, hdegree⟩ := Finset.mem_biUnion.mp h
    split_ifs at hdegree with hgrade
    · obtain ⟨original, horiginalMem, heq⟩ :=
        Finset.mem_image.mp hdegree
      exact ⟨degree, hgrade, original, horiginalMem, heq.symm⟩
    · simp at hdegree
  · rintro ⟨degree, hgrade, original, horiginalMem, rfl⟩
    unfold framedResidueTables
    apply Finset.mem_biUnion.mpr
    refine ⟨degree, Finset.mem_univ _, ?_⟩
    simp only [hgrade, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨original, horiginalMem, rfl⟩

/-- Every table at the original degree grade normalizes to a member
of the framed family at the corresponding framed degree grade. -/
theorem framedNormalizedTable_mem_residue {α K : Type*} [Field K]
    (gauge : α → K) (period originalOrder framedOrder : ℕ)
    (hperiod : 0 < period) (horiginal : 0 < originalOrder)
    (hframed : 0 < framedOrder)
    (horiginalPeriod : originalOrder ∣ period)
    (hframedPeriod : framedOrder ∣ period)
    (horder : ∀ x, gauge x ^ period = 1)
    (tables : Fin originalOrder → Finset (α → K))
    (degree : ℕ) (table : α → K)
    (htable : table ∈ tables
      ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩) :
    framedNormalizedTable gauge table degree ∈
      framedResidueTables gauge period originalOrder framedOrder
        horiginal tables
        ⟨degree % framedOrder, Nat.mod_lt _ hframed⟩ := by
  unfold framedResidueTables
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨degree % period, Nat.mod_lt _ hperiod⟩,
    Finset.mem_univ _, ?_⟩
  have hgrade := Nat.mod_mod_of_dvd degree horiginalPeriod
  have hresidue := Nat.mod_mod_of_dvd degree hframedPeriod
  simp only [hresidue, ↓reduceIte]
  apply Finset.mem_image.mpr
  refine ⟨table, ?_, ?_⟩
  · simpa only [hgrade] using htable
  · exact (framedNormalizedTable_mod_period gauge table
      period degree horder).symm

/-- The degree-zero unit table remains the unit of the finite framed
family. -/
theorem one_mem_framedResidueTables {α K : Type*} [Field K]
    (gauge : α → K) (period originalOrder framedOrder : ℕ)
    (hperiod : 0 < period) (horiginal : 0 < originalOrder)
    (hframed : 0 < framedOrder)
    (tables : Fin originalOrder → Finset (α → K))
    (hone : (1 : α → K) ∈ tables ⟨0, horiginal⟩) :
    (1 : α → K) ∈ framedResidueTables gauge period
      originalOrder framedOrder horiginal tables
        ⟨0, hframed⟩ := by
  apply (mem_framedResidueTables_iff gauge period originalOrder
    framedOrder horiginal tables ⟨0, hframed⟩ 1).mpr
  refine ⟨⟨0, hperiod⟩, by simp, 1, ?_, ?_⟩
  · simpa using hone
  · funext x
    simp [framedNormalizedTable]

/-- The finite framed families inherit graded multiplication from
the original degree-residue table families. -/
theorem framedResidueTables_mul_closed {α K : Type*} [Field K]
    (gauge : α → K) (period originalOrder framedOrder : ℕ)
    (hperiod : 0 < period) (horiginal : 0 < originalOrder)
    (hframed : 0 < framedOrder)
    (horiginalPeriod : originalOrder ∣ period)
    (hframedPeriod : framedOrder ∣ period)
    (horder : ∀ x, gauge x ^ period = 1)
    (tables : Fin originalOrder → Finset (α → K))
    (hclosed : ∀ k j (first second : α → K),
      first ∈ tables ⟨k % originalOrder, Nat.mod_lt _ horiginal⟩ →
      second ∈ tables ⟨j % originalOrder, Nat.mod_lt _ horiginal⟩ →
      first * second ∈ tables
        ⟨(k + j) % originalOrder, Nat.mod_lt _ horiginal⟩)
    (firstResidue secondResidue : Fin framedOrder)
    (first second : α → K)
    (hfirst : first ∈ framedResidueTables gauge period originalOrder
      framedOrder horiginal tables firstResidue)
    (hsecond : second ∈ framedResidueTables gauge period originalOrder
      framedOrder horiginal tables secondResidue) :
    first * second ∈ framedResidueTables gauge period originalOrder
      framedOrder horiginal tables
      ⟨(firstResidue.val + secondResidue.val) % framedOrder,
        Nat.mod_lt _ hframed⟩ := by
  obtain ⟨k, hk, originalFirst, hfirstTable, rfl⟩ :=
    (mem_framedResidueTables_iff gauge period originalOrder
      framedOrder horiginal tables firstResidue first).mp hfirst
  obtain ⟨j, hj, originalSecond, hsecondTable, rfl⟩ :=
    (mem_framedResidueTables_iff gauge period originalOrder
      framedOrder horiginal tables secondResidue second).mp hsecond
  rw [framedNormalizedTable_mul]
  have hresult := framedNormalizedTable_mem_residue gauge period
    originalOrder framedOrder hperiod horiginal hframed
    horiginalPeriod hframedPeriod horder tables
    (k.val + j.val) (originalFirst * originalSecond)
    (hclosed k.val j.val originalFirst originalSecond
      hfirstTable hsecondTable)
  have hresidue :
      (k.val + j.val) % framedOrder =
        (firstResidue.val + secondResidue.val) % framedOrder := by
    simp [Nat.add_mod, hk, hj,
      Nat.mod_eq_of_lt firstResidue.isLt,
      Nat.mod_eq_of_lt secondResidue.isLt]
  simpa only [hresidue] using hresult

/-- A label records both its residue and its actual table. The
membership proof is erased in every encoded input. -/
abbrev FramedTableLabel {α K : Type*} {order : ℕ}
    (families : Fin order → Finset (α → K)) :=
  Σ residue : Fin order, {table : α → K // table ∈ families residue}

/-- `FramedTableLabel families` is finite. -/
noncomputable instance framedTableLabelFintype
    {α K : Type*} {order : ℕ}
    (families : Fin order → Finset (α → K)) :
    Fintype (FramedTableLabel families) := Fintype.ofFinite _

/-- Enumerate every graded table as one finite field label. A table
appearing at two grades receives two distinct labels. -/
def framedTableFieldList {α K : Type*} {order : ℕ}
    (families : Fin order → Finset (α → K)) : List (α → K) := by
  classical
  exact List.ofFn fun index : Fin (Fintype.card (FramedTableLabel families)) =>
    ((Fintype.equivFin (FramedTableLabel families)).symm index).2.1

/-- Read the residue of an enumerated table label. -/
def framedTableFieldGrade {α K : Type*} {order : ℕ}
    (families : Fin order → Finset (α → K))
    (label : Fin (framedTableFieldList families).length) : Fin order := by
  classical
  let index : Fin (Fintype.card (FramedTableLabel families)) :=
    ⟨label.val, by simpa [framedTableFieldList] using label.isLt⟩
  exact ((Fintype.equivFin (FramedTableLabel families)).symm index).1

/-- Every table in a graded finite family has an official finite label
whose grade and table are exactly the supplied ones. -/
theorem exists_framedTableFieldLabel {α K : Type*} {order : ℕ}
    (families : Fin order → Finset (α → K))
    (residue : Fin order) (table : α → K)
    (htable : table ∈ families residue) :
    ∃ label : Fin (framedTableFieldList families).length,
      framedTableFieldGrade families label = residue ∧
      (framedTableFieldList families).get label = table := by
  classical
  let entry : FramedTableLabel families :=
    ⟨residue, ⟨table, htable⟩⟩
  let index : Fin (Fintype.card (FramedTableLabel families)) :=
    (Fintype.equivFin (FramedTableLabel families)) entry
  let label : Fin (framedTableFieldList families).length :=
    ⟨index.val, by simp [framedTableFieldList]⟩
  refine ⟨label, ?_, ?_⟩
  · simp [framedTableFieldGrade, label, index, entry]
  · have h :=
      (Fintype.equivFin (FramedTableLabel families)).symm_apply_apply entry
    simpa [framedTableFieldList, label, index, entry] using
      congrArg (fun e : FramedTableLabel families => e.2.1) h

end SymPlGH.TwoSorted
