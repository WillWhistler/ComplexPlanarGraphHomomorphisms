module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductWordWitness
public import Mathlib.Data.Nat.ModEq

/-!
# Periodic words for product-generated framing shifts

A supplied actual mark word whose product table is `gauge^sigma`
corrects every framed product-table witness to any degree of the same
framed residue. The correction is another word of actual marks. Its
original grade and exact table are proved, and finite periodic choice
turns the words into a costed selector for official fielded queries.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

/-- A nonnegative number of generator shifts reaches any degree
residue with the same framed grade. -/
theorem exists_periodic_positive_shift
    (period sigma : ℕ)
    (hdiv : sigma ∣ period)
    (representative : Fin period) (degree : ℕ)
    (hgrade : representative.val % sigma = degree % sigma) :
    ∃ k : ℕ,
      (representative.val + sigma * k) % period = degree % period := by
  have hle : representative.val ≤ degree % period + period := by
    omega
  have hmod : representative.val ≡ degree % period + period [MOD sigma] := by
    change representative.val % sigma = (degree % period + period) % sigma
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, add_zero,
      Nat.mod_mod_of_dvd degree hdiv]
    simpa using hgrade
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hmod
  refine ⟨k, ?_⟩
  calc
    (representative.val + sigma * k) % period =
        (degree % period + period) % period := by rw [hk]
    _ = degree % period := by simp

/-- Concatenate a fixed mark word `k` times. -/
def repeatMarkWord {n : ℕ} (word : List (Fin n)) (k : ℕ) :
    List (Fin n) := (List.replicate k word).flatten

/-- Repeating a mark word raises its pointwise table to a power. -/
theorem gradedProductTable_repeatMarkWord
    {α K : Type*} [Field K]
    (fields : List (α → K)) (word : List (Fin fields.length))
    (k : ℕ) :
    gradedProductTable fields (repeatMarkWord word k) =
      gradedProductTable fields word ^ k := by
  induction k with
  | zero => simp [repeatMarkWord, gradedProductTable]
  | succ k ih =>
      rw [show repeatMarkWord word (k+1) =
        word ++ repeatMarkWord word k by
          simp [repeatMarkWord, List.replicate_succ]]
      rw [gradedProductTable_append, ih]
      simp [pow_succ, mul_comm]

/-- Repeating a mark word multiplies its original grade. -/
theorem gradedProductResidue_repeatMarkWord
    {α K : Type*} (fields : List (α → K))
    (order : ℕ) (horder : 0 < order)
    (grade : Fin fields.length → Fin order)
    (word : List (Fin fields.length)) (k : ℕ) :
    gradedProductResidue fields order horder grade
      (repeatMarkWord word k) =
      ⟨(k * (gradedProductResidue fields order horder grade word).val) % order,
        Nat.mod_lt _ horder⟩ := by
  induction k with
  | zero =>
      apply Fin.ext
      simp [repeatMarkWord, gradedProductResidue]
  | succ k ih =>
      rw [show repeatMarkWord word (k+1) =
        word ++ repeatMarkWord word k by
          simp [repeatMarkWord, List.replicate_succ]]
      rw [gradedProductResidue_append, ih]
      apply Fin.ext
      change ((gradedProductResidue fields order horder grade word).val +
          k * (gradedProductResidue fields order horder grade word).val % order) %
        order = _
      rw [Nat.add_comm (gradedProductResidue fields order horder grade word).val,
        Nat.mod_add_mod]
      congr 1
      ring

/-- Powers of a periodic element depend only on the exponent residue. -/
theorem pow_eq_pow_of_mod_eq
    {K : Type*} [Monoid K] (a : K) (period m n : ℕ)
    (hperiod : a ^ period = 1) (hmod : m % period = n % period) :
    a ^ m = a ^ n := by
  have hpow (k : ℕ) : a ^ k = a ^ (k % period) := by
    calc
      a ^ k = a ^ (k % period + period * (k / period)) := by
        rw [Nat.mod_add_div]
      _ = a ^ (k % period) * (a ^ period) ^ (k / period) := by
        rw [pow_add, pow_mul]
      _ = a ^ (k % period) := by simp [hperiod]
  rw [hpow m, hpow n, hmod]

/-- A product-word generator realizing `gauge^sigma` corrects the
representative word of any framed label to every legal degree. -/
theorem framedProductFieldLabel_hasShiftWordAtDegree
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period sigma : ℕ)
    (hperiod : 0 < period) (hsigma : sigma ∣ period)
    (horiginalPeriod : originalOrder ∣ period)
    (hgauge : ∀ x, gauge x ^ period = 1)
    (shiftWord : List (Fin fields.length))
    (hshiftGrade : gradedProductResidue fields originalOrder horiginal
        grade shiftWord =
          ⟨sigma % originalOrder, Nat.mod_lt _ horiginal⟩)
    (hshift : ∀ x,
      gradedProductTable fields shiftWord x = gauge x ^ sigma)
    (label : Fin (framedTableFieldList
      (framedProductTableFinset fields originalOrder horiginal grade
        rootOrder hrootOrder hfields gauge period sigma)).length)
    (degree : ℕ)
    (hgrade : (framedTableFieldGrade
        (framedProductTableFinset fields originalOrder horiginal grade
          rootOrder hrootOrder hfields gauge period sigma)
        label).val = degree % sigma) :
    ∃ word : List (Fin fields.length),
      gradedProductResidue fields originalOrder horiginal grade word =
        ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩ ∧
      ∀ x, gradedProductTable fields word x =
        (framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal grade
            rootOrder hrootOrder hfields gauge period sigma)).get label x *
          gauge x ^ degree := by
  obtain ⟨representative, baseWord, hrepresentative, hbaseGrade, htable⟩ :=
    framedProductFieldLabel_hasWordWitness fields originalOrder horiginal
      grade rootOrder hrootOrder hfields gauge period sigma label
  obtain ⟨k, hk⟩ := exists_periodic_positive_shift period sigma
    hsigma representative degree (hrepresentative.trans hgrade)
  refine ⟨baseWord ++ repeatMarkWord shiftWord k, ?_, ?_⟩
  · rw [gradedProductResidue_append,
      gradedProductResidue_repeatMarkWord, hbaseGrade, hshiftGrade]
    apply Fin.ext
    have hmodg :
        (representative.val + sigma * k) % originalOrder =
          degree % originalOrder := by
      calc
        (representative.val + sigma * k) % originalOrder =
            ((representative.val + sigma * k) % period) %
              originalOrder := by
                rw [Nat.mod_mod_of_dvd _ horiginalPeriod]
        _ = (degree % period) % originalOrder := by rw [hk]
        _ = degree % originalOrder := Nat.mod_mod_of_dvd _ horiginalPeriod
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mul_comm] using hmodg
  intro x
  have hbase :
      (framedTableFieldList
        (framedProductTableFinset fields originalOrder horiginal grade
          rootOrder hrootOrder hfields gauge period sigma)).get label x *
        gauge x ^ representative.val =
        gradedProductTable fields baseWord x := by
    rw [htable]
    exact framedNormalizedTable_mul_gauge gauge
      (gradedProductTable fields baseWord) period representative.val
      hperiod hgauge x
  have hpow : gauge x ^ (representative.val + sigma * k) =
      gauge x ^ degree :=
    pow_eq_pow_of_mod_eq (gauge x) period _ _ (hgauge x) hk
  calc
    gradedProductTable fields
        (baseWord ++ repeatMarkWord shiftWord k) x =
      gradedProductTable fields baseWord x *
        (gradedProductTable fields shiftWord x) ^ k := by
      rw [gradedProductTable_append, gradedProductTable_repeatMarkWord]
      simp [Pi.mul_apply]
    _ = gradedProductTable fields baseWord x *
        (gauge x ^ sigma) ^ k := by rw [hshift x]
    _ = ((framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal grade
            rootOrder hrootOrder hfields gauge period sigma)).get label x *
          gauge x ^ representative.val) * gauge x ^ (sigma * k) := by
      rw [hbase, pow_mul]
    _ = (framedTableFieldList
          (framedProductTableFinset fields originalOrder horiginal grade
            rootOrder hrootOrder hfields gauge period sigma)).get label x *
          gauge x ^ degree := by
      rw [mul_assoc, ←pow_add, hpow]

/-- A generator word produces a finite periodic table of actual
words for every framed label, including the original grade law. -/
theorem exists_framedProductShiftWordTable
    {α K : Type*} [Finite α] [Field K]
    (fields : List (α → K))
    (originalOrder : ℕ) (horiginal : 0 < originalOrder)
    (grade : Fin fields.length → Fin originalOrder)
    (rootOrder : ℕ) (hrootOrder : 0 < rootOrder)
    (hfields : ∀ mark : Fin fields.length, ∀ x : α,
      fields.get mark x = 0 ∨ fields.get mark x ^ rootOrder = 1)
    (gauge : α → K) (period sigma : ℕ)
    (hperiod : 0 < period) (hsigma : sigma ∣ period)
    (horiginalPeriod : originalOrder ∣ period)
    (hgauge : ∀ x, gauge x ^ period = 1)
    (shiftWord : List (Fin fields.length))
    (hshiftGrade : gradedProductResidue fields originalOrder horiginal
        grade shiftWord =
          ⟨sigma % originalOrder, Nat.mod_lt _ horiginal⟩)
    (hshift : ∀ x,
      gradedProductTable fields shiftWord x = gauge x ^ sigma) :
    ∃ table : Fin period → Fin (framedTableFieldList
      (framedProductTableFinset fields originalOrder horiginal grade
        rootOrder hrootOrder hfields gauge period sigma)).length →
        List (Fin fields.length),
      ∀ degree mark,
        (framedTableFieldGrade
          (framedProductTableFinset fields originalOrder horiginal grade
            rootOrder hrootOrder hfields gauge period sigma)
          mark).val = degree % sigma →
        gradedProductResidue fields originalOrder horiginal grade
          (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark) =
          ⟨degree % originalOrder, Nat.mod_lt _ horiginal⟩ ∧
        ∀ x,
          gradedProductTable fields
            (table ⟨degree % period, Nat.mod_lt _ hperiod⟩ mark) x =
          (framedTableFieldList
            (framedProductTableFinset fields originalOrder horiginal grade
              rootOrder hrootOrder hfields gauge period sigma)).get mark x *
            gauge x ^ degree := by
  classical
  let family := framedProductTableFinset fields originalOrder horiginal
    grade rootOrder hrootOrder hfields gauge period sigma
  have hchoice (residue : Fin period)
      (mark : Fin (framedTableFieldList family).length) :
      ∃ word : List (Fin fields.length),
        (framedTableFieldGrade family mark).val =
            residue.val % sigma →
          gradedProductResidue fields originalOrder horiginal grade word =
            ⟨residue.val % originalOrder, Nat.mod_lt _ horiginal⟩ ∧
          ∀ x, gradedProductTable fields word x =
            (framedTableFieldList family).get mark x *
              gauge x ^ residue.val := by
    by_cases hgrade :
        (framedTableFieldGrade family mark).val =
          residue.val % sigma
    · obtain ⟨word, hwordGrade, hwordTable⟩ :=
        framedProductFieldLabel_hasShiftWordAtDegree fields
          originalOrder horiginal grade rootOrder hrootOrder hfields
          gauge period sigma hperiod hsigma horiginalPeriod hgauge
          shiftWord hshiftGrade hshift mark residue.val hgrade
      exact ⟨word, fun _ => ⟨hwordGrade, hwordTable⟩⟩
    · exact ⟨[], fun h => False.elim (hgrade h)⟩
  choose table htable using hchoice
  refine ⟨table, ?_⟩
  intro degree mark hgrade
  let residue : Fin period :=
    ⟨degree % period, Nat.mod_lt _ hperiod⟩
  have hgradeResidue :
      (framedTableFieldGrade family mark).val =
        residue.val % sigma := by
    simpa only [residue, Fin.val_mk,
      Nat.mod_mod_of_dvd degree hsigma] using hgrade
  obtain ⟨hwordGrade, hwordTable⟩ :=
    htable residue mark hgradeResidue
  constructor
  · simpa only [residue, Fin.val_mk,
      Nat.mod_mod_of_dvd degree horiginalPeriod] using hwordGrade
  · intro x
    have hpow : gauge x ^ residue.val = gauge x ^ degree := by
      apply pow_eq_pow_of_mod_eq (gauge x) period _ _ (hgauge x)
      simp [residue]
    simpa only [hpow] using hwordTable x

end SymPlGH.TwoSorted
