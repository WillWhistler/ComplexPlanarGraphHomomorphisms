module

public import SymPlGH.Problem.CaiChen.CaiChenRecordClassHistory

/-!
# Certified entry readers and marginal structural hypotheses

The entry program and the physical prefix table use the same
original source. A mathematical history certificate licenses the
current row reader and has the original history's encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)

local notation "P" => F.toMatrixValuePresentation d
local notation "E" => F.toValueCodecPresentation.bitEncoding

/-- Structural resources of the original entry family at each
suffix depth. The support and same-ray preservation statements
are kept separate from the fixed-domain bound on row rays. -/
structure RecordMarginalStructure (arity : Context → ℕ) : Prop where
  supportPreserved : ∀ context (live suffix : ℕ), live + suffix = arity context →
    PreservesRelation operation (fun tuple : Fin live → Fin d =>
      entryMarginalFunction (fun a => entry.run (context, a)) suffix tuple ≠ 0)
  rayCount : ∀ context (rows suffix : ℕ), rows + 1 + suffix = arity context →
    (nonplanarNonzeroRowRaySet P
      (entryMarginalFunction (t := rows + 1) (fun a => entry.run (context, a)) suffix)).card ≤ d
  pairsPreserved : ∀ context (rows suffix : ℕ), rows + 1 + suffix = arity context →
    PreservesRelation operation (NonplanarNonzeroRowRayRelation P
      (entryMarginalFunction (t := rows + 1) (fun a => entry.run (context, a)) suffix))

/-- Record histories whose entries are certified. -/
abbrev CertifiedRecordHistory (F : ExactFieldPresentation) {Context : Type} {d : ℕ}
    (contextBits : BitEncoding Context) (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (entry : Program (RecordEntryQuery Context d) F.K
      (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding) :=
  {source : RecordHistoryContext Context F d //
    IsExactRecordClassHistory F contextBits fallback operation entry source}

/-- The bit encoding of `CertifiedRecordHistory F contextBits fallback operation entry`. -/
abbrev certifiedRecordHistoryBits :
    BitEncoding (CertifiedRecordHistory F contextBits fallback operation entry) :=
  BitEncoding.restrict (recordHistoryContextBits contextBits F d)
    (IsExactRecordClassHistory F contextBits fallback operation entry)

local notation "Host" => CertifiedRecordHistory F contextBits fallback operation entry
local notation "HostBits" => certifiedRecordHistoryBits F contextBits fallback operation entry

/-- The number of prefix coordinates at the next split. -/
def recordHistoryPrefixArity (source : RecordHistoryContext Context F d) : ℕ :=
  source.1.2.length - (source.2.length + 1)

/-- The exact current marginal as a typed function. The zero-arity
source never performs a row query. -/
def recordHistoryMarginal (source : RecordHistoryContext Context F d)
    (tuple : Fin (recordHistoryPrefixArity F source + 1) → Fin d) : F.K :=
  if source.1.2.length = 0 then 0
  else entryMarginalFunction (fun a => entry.run (source.1.1, a)) source.2.length tuple

/-- For an exact record class history with positive prefix arity, the prefix arity counts the
    recorded classes. -/
theorem recordHistoryPrefixArity_count (source : RecordHistoryContext Context F d)
    (valid : IsExactRecordClassHistory F contextBits fallback operation entry source)
    (positive : 0 < source.1.2.length) :
    recordHistoryPrefixArity F source + 1 + source.2.length = source.1.2.length := by
  have depth := valid.1
  unfold recordHistoryPrefixArity
  omega

/-- The proof-erased reader used by the ray table and class witness
machines at the active split. -/
def certifiedRecordHistoryRowProgram :
    Program (RecordEntryQuery (CertifiedRecordHistory F contextBits fallback operation entry) d)
      (List F.K) (recordEntryQueryBits HostBits) (listBitEncoding E) :=
  (recordRowWithClassHistoryProgram F contextBits fallback operation entry).restrictFirstInput

/-- The record history row program computes the certified rows. -/
theorem certifiedRecordHistoryRowProgram_exact (source : CertifiedRecordHistory F contextBits fallback operation entry)
    (tuple : Fin (recordHistoryPrefixArity F source.val) → Fin d)
    (live : nonplanarRowVector (recordHistoryMarginal F contextBits entry source.val) tuple ≠ 0) :
    (certifiedRecordHistoryRowProgram F contextBits fallback operation entry).run (source, List.ofFn tuple) =
      List.ofFn (nonplanarRowVector (recordHistoryMarginal F contextBits entry source.val) tuple) := by
  have positive : 0 < source.val.1.2.length := by
    by_contra h
    have empty : source.val.1.2.length = 0 := by omega
    apply live
    funext c
    simp [nonplanarRowVector, recordHistoryMarginal, empty]
  have count := recordHistoryPrefixArity_count F contextBits fallback operation entry
    source.val source.property positive
  change (recordRowWithClassHistoryProgram F contextBits fallback operation entry).run
      (source.val, List.ofFn tuple) = _
  rw [recordRowWithClassHistoryProgram_exact F contextBits fallback operation entry source.val source.property
    (List.ofFn tuple) (by simpa only [List.length_ofFn] using count)]
  apply congrArg List.ofFn
  funext c
  change _ = recordHistoryMarginal F contextBits entry source.val (Fin.snoc tuple c)
  rw [recordHistoryMarginal, ite_eq_right (by omega), entryMarginalFunction_snoc]

/-- Append a freshly certified class family at the next suffix
depth, leaving the earlier entries at their original indices. -/
theorem IsExactRecordClassHistory.append (source : RecordHistoryContext Context F d)
    (valid : IsExactRecordClassHistory F contextBits fallback operation entry source)
    (classes : List (SplitLocalClassEntry P))
    (room : source.2.length + 1 ≤ source.1.2.length - 1)
    (read : ∀ (pre : List (Fin d)), pre.length + source.2.length + 1 = source.1.2.length →
      (higherClassNormalizedPacketSelectorProgram P fallback operation).run (pre, classes) =
        (normalizedFieldRowPacketProgram P fallback).run
          (List.ofFn (fun c : Fin d =>
            suffixMarginal (fun a => entry.run (source.1.1, a)) source.2.length (pre ++ [c])))) :
    IsExactRecordClassHistory F contextBits fallback operation entry (source.1, source.2 ++ [classes]) := by
  refine ⟨by simpa only [List.length_append, List.length_singleton] using room, ?_⟩
  intro suffix saved pre count
  change suffix < (source.2 ++ [classes]).length at saved
  change pre.length + suffix + 1 = source.1.2.length at count
  by_cases prior : suffix < source.2.length
  · simpa only [List.getElem_append_left prior] using valid.2 suffix prior pre count
  · have active : suffix = source.2.length := by
      simp only [List.length_append, List.length_singleton] at saved
      omega
    subst suffix
    simpa only [List.getElem_append_right (show source.2.length ≤ source.2.length from le_rfl),
      Nat.sub_self, List.getElem_cons_zero] using read pre count

end SymPlGH.Problem.CaiChen
