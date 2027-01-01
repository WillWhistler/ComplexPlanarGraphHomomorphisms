module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveGuardedPrefixQuery
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOAdaptiveMarginalQuery

/-!
# Exact adaptive cache hits from paper Block Orthogonality

An exact cached type can be reused after a row-ray registry update.
The cache-hit argument needs equal-or-disjoint prefix ray classes;
paper Block Orthogonality supplies this through its faithful numeric
label and Type Partition theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- Paper BO gives equal-or-disjoint structural row-ray class sets
for a realized table at any two same-length physical prefixes. -/
theorem prefixStructuralClasses_partition_of_paperBO
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (hd : 0 < d)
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
  obtain ⟨label, hlabel, hpartition⟩ :=
    hf.exists_rowRayTypePartition_of_paperBO
      P L hBO hd
  exact structuralClasses_partition_of_faithful_label
    (fun row : Fin n → Fin d =>
      nonplanarRowVector f row ≠ 0)
    (nonplanarRowRayClass P f) label
    hlabel hpartition left right hlength

/-- A paper-BO cache hit at a registered weighted ray returns the
exact complete type of the queried prefix. -/
theorem firstCachedTypeProgram_exact_adaptive_hit_of_paperBO
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (hpre : (List.ofFn tuple).take pre.length = pre)
    (name : Fin d)
    (hindex : name.val < registry.rows.length)
    (hray :
      projectiveRay P.K (nonplanarRowVector f tuple) =
        projectiveRay P.K
          (registry.rows[name.val]'hindex))
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f
      registry pre.length known)
    (names : List (Fin d))
    (hselected : (firstCachedTypeProgram d).run
      (name, known) = some names) :
    IsExactAdaptiveTypeRow P f registry
      pre names ∧ names.Nodup :=
  firstCachedTypeProgram_exact_adaptive_hit_of_partition
    P f (prefixStructuralClasses_partition_of_paperBO
      P L hBO (lt_of_le_of_lt (Nat.zero_le _) name.isLt) f hf)
    registry pre tuple hnonzero hpre name hindex hray
    known hknown names hselected

end SymPlGH.Problem.CaiChen
