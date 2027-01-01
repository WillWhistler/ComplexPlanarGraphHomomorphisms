module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateValues
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# A polynomial-time list of exact candidate values

The physical constraint frames pay for the unary count bound. A fixed
dimensional grid supplies every count row, and the retained-row host
evaluates each row with the exact-field product machine. The output is
a list, so equal candidate values may occur several times.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- Enumerate the exact purified product of every bounded occurrence
count vector over the fixed CSP factor alphabet. -/
noncomputable def CSP.RawInstance.exactCandidateValuesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List P.K)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding (valueBitEncoding P)) := by
  let rows := CSP.RawInstance.countVectorGridProgram
    (Fintype.card (FamilyFactor d L.arity))
  let bound := CSP.RawInstance.constraintCountUnaryProgram
  let R := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let client := (RawCSP.exactCandidateRowValueProgram P L pure).comp
    (swapProduct U R)
  exact (retainedWordRow client).comp (bound.fanout rows)

/-- The candidate values program applies the candidate row value program, with the number of
    constraints as bound, to every count row of the count vector grid. -/
@[simp] theorem CSP.RawInstance.exactCandidateValuesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    (CSP.RawInstance.exactCandidateValuesProgram P L pure).run code =
      ((CSP.RawInstance.countVectorGridProgram
        (Fintype.card (FamilyFactor d L.arity))).run code).map
          (fun row =>
            (RawCSP.exactCandidateRowValueProgram P L pure).run
              (row, code.constraints.length)) := by
  simp [CSP.RawInstance.exactCandidateValuesProgram]

/-- Every semantic candidate appears in the actual polynomial-time
output list, even when the corresponding count vector is unattained
by assignments. -/
theorem RawCSP.exactCandidate_mem_machineList
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance)
    (counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1)) :
    RawCSP.exactPurifiedCandidateWeight P L code pure counts ∈
      (CSP.RawInstance.exactCandidateValuesProgram P L pure).run code := by
  rw [CSP.RawInstance.exactCandidateValuesProgram_run]
  apply List.mem_map.mpr
  exact ⟨RawCSP.countVectorRow P L code counts,
    RawCSP.countVectorRow_mem_machineGrid P L code counts,
    RawCSP.exactCandidateRowValueProgram_countVector P L code pure counts⟩

/-- Every emitted grid row decodes to a bounded count vector over the
factor alphabet. -/
theorem RawCSP.machineGridRow_countVector
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : CSP.RawInstance)
    (row : List ℕ)
    (hrow : row ∈
      (CSP.RawInstance.countVectorGridProgram
        (Fintype.card (FamilyFactor d L.arity))).run code) :
    ∃ counts : FamilyFactor d L.arity →
        Fin (code.constraints.length + 1),
      RawCSP.countVectorRow P L code counts = row := by
  rw [CSP.RawInstance.countVectorGridProgram_run] at hrow
  let n := Fintype.card (FamilyFactor d L.arity)
  have hlength : row.length = n :=
    fixedCountVectorGrid_tuple_length n code.constraints.length row hrow
  have hbound : ∀ value ∈ row, value ≤ code.constraints.length :=
    fixedCountVectorGrid_tuple_bounded n code.constraints.length row hrow
  let rowAt : Fin n → ℕ := fun index =>
    row.get ⟨index.val, by simp [hlength, index.isLt]⟩
  have hrowAt (index : Fin n) :
      rowAt index ≤ code.constraints.length :=
    hbound _ (List.get_mem row _)
  let counts : FamilyFactor d L.arity →
      Fin (code.constraints.length + 1) := fun factor =>
    ⟨rowAt ((Fintype.equivFin (FamilyFactor d L.arity)) factor),
      Nat.lt_succ_of_le
        (hrowAt ((Fintype.equivFin (FamilyFactor d L.arity)) factor))⟩
  refine ⟨counts, ?_⟩
  apply List.ext_get
  · simpa only [RawCSP.countVectorRow_length] using hlength.symm
  · intro index hleft hright
    simp [RawCSP.countVectorRow, counts, rowAt]

/-- The program's list contains exactly the semantic candidate set,
with possible duplicates. -/
theorem RawCSP.exactCandidate_mem_machineList_iff
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance)
    (value : P.K) :
    value ∈
        (CSP.RawInstance.exactCandidateValuesProgram P L pure).run code ↔
      value ∈ RawCSP.exactPurifiedCandidateAssignmentWeights
        P L code pure := by
  classical
  constructor
  · intro hvalue
    rw [CSP.RawInstance.exactCandidateValuesProgram_run] at hvalue
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
    obtain ⟨counts, rfl⟩ :=
      RawCSP.machineGridRow_countVector P L code row hrow
    rw [RawCSP.exactCandidateRowValueProgram_countVector]
    unfold RawCSP.exactPurifiedCandidateAssignmentWeights
      Core.candidateProductValues
    exact Finset.mem_image.mpr ⟨counts, Finset.mem_univ _, rfl⟩
  · intro hvalue
    unfold RawCSP.exactPurifiedCandidateAssignmentWeights
      Core.candidateProductValues at hvalue
    obtain ⟨counts, _, rfl⟩ := Finset.mem_image.mp hvalue
    exact RawCSP.exactCandidate_mem_machineList P L pure code counts

/-- Deduplicate the exact candidate list by bytewise comparison of the
injectively encoded field values. -/
noncomputable def CSP.RawInstance.exactDistinctCandidateValuesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program CSP.RawInstance (List P.K)
      CSP.RawInstance.complexityBitEncoding
      (listBitEncoding (valueBitEncoding P)) := by
  classical
  exact (dedupFramedList (valueBitEncoding P)).comp
    (CSP.RawInstance.exactCandidateValuesProgram P L pure)

/-- The exact candidate values of a CSP instance are listed without repetition. -/
theorem CSP.RawInstance.exactDistinctCandidateValuesProgram_nodup
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance) :
    ((CSP.RawInstance.exactDistinctCandidateValuesProgram
      P L pure).run code).Nodup := by
  classical
  exact dedupFramedList_run_nodup (valueBitEncoding P)
    ((CSP.RawInstance.exactCandidateValuesProgram P L pure).run code)

/-- The distinct output list is an exact, duplicate-free enumeration
of the semantic candidate values. -/
theorem RawCSP.exactCandidate_mem_distinctMachineList_iff
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (code : CSP.RawInstance)
    (value : P.K) :
    value ∈
        (CSP.RawInstance.exactDistinctCandidateValuesProgram
          P L pure).run code ↔
      value ∈ RawCSP.exactPurifiedCandidateAssignmentWeights
        P L code pure := by
  classical
  rw [CSP.RawInstance.exactDistinctCandidateValuesProgram,
    Program.comp_run,
    mem_dedupFramedList_run,
    RawCSP.exactCandidate_mem_machineList_iff]

end SymPlGH.Problem
