module

public import SymPlGH.Problem.CaiChen.CaiChenDescendingMarginalFrame
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowBridge

/-!
# The descending frame relation is the next CSP marginal row support

One final-coordinate sum of the higher original marginal equals the
lower original marginal with one more suffix variable. The projected
support of that sum is the lower marginal's nonzero row-vector
support. This identifies the frame relation without any cancellation
assumption.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-- A nonzero row vector is exactly an existential final-coordinate
projection of the support of its underlying function. -/
theorem nonplanarRowVector_ne_zero_iff_lastProjection
    {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (pre : Fin n → Fin d) :
    nonplanarRowVector f pre ≠ 0 ↔
      lastCoordinateProjection (fun tuple => f tuple ≠ 0) pre := by
  change (fun colour : Fin d => f (Fin.snoc pre colour)) ≠ 0 ↔
    lastCoordinateProjection (fun tuple => f tuple ≠ 0) pre
  constructor
  · intro hrow
    obtain ⟨colour, hcolour⟩ := Function.ne_iff.mp hrow
    exact ⟨Fin.snoc pre colour, by simpa using hcolour,
      by intro index; simp⟩
  · rintro ⟨tuple, htuple, hpre⟩
    apply Function.ne_iff.mpr
    refine ⟨tuple (Fin.last _), ?_⟩
    have hinit : pre = Fin.init tuple := by
      funext index
      exact (hpre index).symm
    simpa [hinit, Fin.snoc_init_self] using htuple

/-- Summing the higher original marginal's final coordinate gives
the lower original marginal exactly, with all source field values
and variable indices retained. -/
theorem originalMarginal_sumLast_eq_next
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount)
    (pre : Fin (rowArity + 1) → Fin d) :
    sumLastRow P
      (input.val.nonplanarMarginal L input.property
        ((rowArity + 1) + 1) suffix hhigh) pre =
      input.val.nonplanarMarginal L input.property
        (rowArity + 1) (suffix + 1) hlow pre := by
  calc
    sumLastRow P
        (input.val.nonplanarMarginal L input.property
          ((rowArity + 1) + 1) suffix hhigh) pre =
      ∑ colour : Fin d,
        suffixMarginal (rawListWeight L input) suffix
          (List.ofFn (Fin.snoc pre colour)) := by
            unfold sumLastRow
            apply Finset.sum_congr rfl
            intro colour _
            exact (rawListWeight_suffixMarginal_eq_nonplanarMarginal
              L input ((rowArity + 1) + 1) suffix
                hhigh (Fin.snoc pre colour)).symm
    _ = ∑ colour : Fin d,
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]) := by
              apply Finset.sum_congr rfl
              intro colour _
              rw [List.ofFn_succ']
              simp
    _ = suffixMarginal (rawListWeight L input)
          (suffix + 1) (List.ofFn pre) := rfl
    _ = input.val.nonplanarMarginal L input.property
          (rowArity + 1) (suffix + 1) hlow pre :=
      rawListWeight_suffixMarginal_eq_nonplanarMarginal
        L input (rowArity + 1) (suffix + 1) hlow pre

/-- The relation framed by one descending step is exactly the
nonzero row-vector support of the next original CSP marginal. -/
theorem nextOriginalMarginalRowSupport_iff_projection
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount)
    (pre : Fin rowArity → Fin d) :
    nonplanarRowVector
        (input.val.nonplanarMarginal L input.property
          (rowArity + 1) (suffix + 1) hlow) pre ≠ 0 ↔
      lastCoordinateProjection
        (fun mid : Fin (rowArity + 1) → Fin d =>
          sumLastRow P
            (input.val.nonplanarMarginal L input.property
              ((rowArity + 1) + 1) suffix hhigh) mid ≠ 0)
        pre := by
  rw [nonplanarRowVector_ne_zero_iff_lastProjection]
  have heq :
      (fun mid : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh) mid ≠ 0) =
      (fun mid =>
        input.val.nonplanarMarginal L input.property
          (rowArity + 1) (suffix + 1) hlow mid ≠ 0) := by
    funext mid
    exact propext (by
      rw [originalMarginal_sumLast_eq_next
        P L input rowArity suffix hhigh hlow mid])
  rw [heq]

/-- The physical survivor filter, union expansion and coordinate
projection print a frame for the next original CSP marginal row.
The packet and constituent class frames belong to the higher
marginal; no frame or ray table for the next marginal is supplied. -/
theorem descendingOriginalMarginalRowFrame_of_higherPackets
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount)
    (packet : LocalHigherRowPacket P
      (input.val.nonplanarMarginal L input.property
        ((rowArity + 1) + 1) suffix hhigh))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh) pre ≠ 0))
    (classOf : (List Unit × List (List (Fin d))) → Fin d)
    (packets : List
      (List P.K × (List Unit × List (List (Fin d)))))
    (hpackets : ∀ entry ∈ packets,
      entry.1 = List.ofFn (packet.vector (classOf entry.2)) ∧
      entry.2.1.length = rowArity + 1 ∧
      (∀ row ∈ entry.2.2, row.length = rowArity + 1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre = some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => packet.label pre = some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2))
    (hcover : ∀ (pre : Fin (rowArity + 1) → Fin d)
        (j : Fin d), packet.label pre = some j →
      ∃ entry ∈ packets, classOf entry.2 = j)
    (markers : List Unit)
    (hlen : markers.length = rowArity + 1) :
    let selected :=
      (survivingClassStatesProgram P).run packets
    let functionRows :=
      (unionExpandedFrameProgram d fallback operation).run
        (markers, selected)
    let rowRows :=
      (malTsevDropLastFrameProgram d).run functionRows
    MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow) pre ≠ 0)
      (fun pre => List.ofFn pre ∈ rowRows) := by
  have hframe := descendingMarginalRowFrame_of_higherPackets
    P
    (input.val.nonplanarMarginal L input.property
      ((rowArity + 1) + 1) suffix hhigh)
    packet fallback operation hmalTsev hpreserves
    classOf packets hpackets hcover markers hlen
  have hrelation :
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow) pre ≠ 0) =
      (lastCoordinateProjection
        (fun mid : Fin (rowArity + 1) → Fin d =>
          sumLastRow P
            (input.val.nonplanarMarginal L input.property
              ((rowArity + 1) + 1) suffix hhigh) mid ≠ 0)) := by
    funext pre
    exact propext (nextOriginalMarginalRowSupport_iff_projection
      P L input rowArity suffix hhigh hlow pre)
  rw [hrelation]
  exact hframe

end SymPlGH.Problem.CaiChen
