module

public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeSwappedRows
public import SymPlGH.Problem.CaiChenClass.CaiChenClassPartitionLabelTransfer
public import SymPlGH.Encoding.Table

/-!
# Prefix classes of a realized weighted function

The structural extension-count theorem uses typed front and suffix
assignments. The type-search interface uses physical list prefixes.
This module identifies the two exact sets of nonzero projective row
classes, before any choice of numeric class names.
-/

@[expose] public section

namespace SymPlGH.Problem

open CaiChen

/-- The structural prefix classes of a realized function are computed from its nonzero row-ray
    classes. -/
theorem nonplanarPrefixStructuralClasses_ofFn
    {d front suffix : ℕ}
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K)
    (pre : Fin front → Fin d) :
    prefixStructuralClasses
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (nonplanarRowRayClass P f)
        (List.ofFn pre) =
      {classId |
        0 < finiteClassCount
          (NonplanarExtensionActive f)
          (nonplanarExtensionClass P f)
          pre classId} := by
  ext classId
  change _ ↔ 0 < finiteClassCount (NonplanarExtensionActive f) (nonplanarExtensionClass P f) pre classId
  rw [finiteClassCount_pos_iff]
  constructor
  · rintro ⟨row, hactive, hprefix, hclass⟩
    let first : Fin front → Fin d :=
      fun i => row (Fin.castAdd suffix i)
    let tail : Fin suffix → Fin d :=
      fun i => row (Fin.natAdd front i)
    have hsplit : Fin.append first tail = row := by
      exact Fin.append_castAdd_natAdd
    have hfirst : first = pre := by
      apply List.ofFn_injective
      have hprefix' := hprefix
      rw [← hsplit, List.ofFn_fin_append] at hprefix'
      simpa [first, List.take_append] using hprefix'
    refine ⟨tail, ?_, ?_⟩
    · simpa only [NonplanarExtensionActive,
        ← hfirst, hsplit] using hactive
    · simpa only [nonplanarExtensionClass,
        ← hfirst, hsplit] using hclass
  · rintro ⟨tail, hactive, hclass⟩
    refine ⟨Fin.append pre tail, ?_, ?_, ?_⟩
    · exact hactive
    · simp [List.ofFn_fin_append]
    · exact hclass

/-- Every realizable weighted function has equal-or-disjoint
projective class sets at arbitrary physical prefixes of the same
length. The prefix may be longer than the row arity, in which case
both class sets are empty. -/
theorem FiniteTypeStructuralCertificate.prefixStructuralClasses_partition
    {d n : ℕ}
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (left right : List (Fin d))
    (hlength : left.length = right.length) :
    prefixStructuralClasses
        (fun row : Fin n → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (nonplanarRowRayClass P f) left =
      prefixStructuralClasses
        (fun row : Fin n → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (nonplanarRowRayClass P f) right ∨
      Disjoint
        (prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) left)
        (prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) right) := by
  have hempty (pre : List (Fin d))
      (hlarge : n < pre.length) :
      prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) pre = ∅ := by
    ext classId
    constructor
    · rintro ⟨row, _, hprefix, _⟩
      have hlen := congrArg List.length hprefix
      simp only [List.length_take, List.length_ofFn,
        Nat.min_eq_right (Nat.le_of_lt hlarge)] at hlen
      omega
    · simp
  by_cases hlarge : n < left.length
  · left
    rw [hempty left hlarge,
      hempty right (by omega)]
  · have hle : left.length ≤ n := by omega
    set front := left.length with hfront
    generalize hs : n - front = suffix at *
    have hn : n = front + suffix := by omega
    cases hn
    let a : Fin front → Fin d :=
      Encoding.Table.entry left hfront.symm
    let b : Fin front → Fin d :=
      Encoding.Table.entry right
        (hlength.symm.trans hfront.symm)
    have ha : List.ofFn a = left := by
      exact Encoding.Table.ofFn_entry _ _
    have hb : List.ofFn b = right := by
      exact Encoding.Table.ofFn_entry _ _
    have hstruct := certificate.typePartition
      front suffix f hf a b
    dsimp only at hstruct
    rw [← nonplanarPrefixStructuralClasses_ofFn
          P f a,
        ← nonplanarPrefixStructuralClasses_ofFn
          P f b] at hstruct
    simpa only [ha, hb] using hstruct

/-- Type Partition in the numeric-label interface follows from the
finite-type structural certificate when the supplied numeric labels
name exactly the nonzero projective row rays. -/
theorem FiniteTypeStructuralCertificate.isPrefixTypePartition_of_rayLabels
    {d n : ℕ}
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
        (label first = label second ↔
          nonplanarRowRayClass P f first =
            nonplanarRowRayClass P f second)) :
    CaiChen.IsPrefixTypePartition
      (fun row : Fin n → Fin d =>
        nonplanarRowVector f row ≠ 0)
      label := by
  exact CaiChen.isPrefixTypePartition_of_structuralClasses
    (fun row : Fin n → Fin d =>
      nonplanarRowVector f row ≠ 0)
    (nonplanarRowRayClass P f) label
    hlabel
    (fun left right hlength =>
      certificate.prefixStructuralClasses_partition
        P L f hf left right hlength)

end SymPlGH.Problem
