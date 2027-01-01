module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentState
public import SymPlGH.Problem.CaiChen.CaiChenEntryRayClassFrame

/-!
# Ray discovery at the active record split

The current history certifies the row writer. Its support witness
and the structural promises at the active suffix depth certify the
physical ray search.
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
variable (arity : Context → ℕ)

local notation "P" => F.toMatrixValuePresentation d
local notation "Host" => CertifiedRecordHistory F contextBits fallback operation entry
local notation "HostBits" => certifiedRecordHistoryBits F contextBits fallback operation entry
local notation "Writer" => certifiedRecordHistoryRowProgram F contextBits fallback operation entry
local notation "Raw" => RawRecordDescentState Context F d
local notation "Ambient" => physicalTypeSearchSourceEncoding d
local notation "RawBits" => entryRaySourceBits (recordHistoryContextBits contextBits F d) d
local notation "StageBits" => recordDescentStateBits F contextBits fallback operation entry arity
local notation "ready" => fun source : Host => recordHistoryPrefixArity F (Subtype.val source)
local notation "current" => fun source : Host => recordHistoryMarginal F contextBits entry (Subtype.val source)

/-- For the current history marginal `f` of a descent state, the operation preserves the support of
    `f`, there are at most `d` nonzero row rays, and the operation preserves the nonzero row ray
    relation. -/
theorem recordDescend_currentStructure
    (structureData : RecordMarginalStructure F contextBits operation entry arity)
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    let f := recordHistoryMarginal F contextBits entry state.val.1
    PreservesRelation operation (fun tuple => f tuple ≠ 0) ∧
      (nonplanarNonzeroRowRaySet P f).card ≤ d ∧
      PreservesRelation operation (NonplanarNonzeroRowRayRelation P f) := by
  by_cases empty : state.val.1.1.2.length = 0
  · have zero : recordHistoryMarginal F contextBits entry state.val.1 = 0 := by
      funext tuple
      simp [recordHistoryMarginal, empty]
    simp only [zero]
    refine ⟨?_, ?_, ?_⟩
    · intro first second third none _ _
      exact False.elim (none rfl)
    · apply nonzeroRowRaySet_card_le_of_blockOrthogonal P _ (presentationComplexEmbedding P)
      intro first second none _ _
      exact False.elim (none rfl)
    · intro first second third none _ _
      exact False.elim (none.1 rfl)
  · have count := recordHistoryPrefixArity_count F contextBits fallback operation entry
      state.val.1 state.property.history (by omega)
    have aligned : recordHistoryPrefixArity F state.val.1 + 1 + state.val.1.2.length =
        arity state.val.1.1.1 := count.trans state.property.arity
    have f :
        recordHistoryMarginal F contextBits entry state.val.1 =
          entryMarginalFunction (fun a => entry.run (state.val.1.1.1, a)) state.val.1.2.length := by
      funext tuple
      rw [recordHistoryMarginal, ite_eq_right empty]
    simp only [f]
    exact ⟨structureData.supportPreserved _ _ _ aligned,
      structureData.rayCount _ _ _ aligned, structureData.pairsPreserved _ _ _ aligned⟩

/-- Recover the certified reader context at the active split. -/
def recordDescendHostProgram :
    Program (RecordDescentState F contextBits fallback operation entry arity)
      (CertifiedRecordHistory F contextBits fallback operation entry) StageBits HostBits :=
  ((projectFirst (recordHistoryContextBits contextBits F d) Ambient).restrictInput
    (predicate := IsRecordDescentState F contextBits fallback operation entry arity)).certifyOutput
      (fun state => state.property.history)

/-- The frame and preserved-support hypotheses refer to the same
marginal as the paid row writer. -/
theorem recordDescendRayInput_valid
    (structureData : RecordMarginalStructure F contextBits operation entry arity)
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    IsEntryRayTableInput P HostBits operation Writer (ready) (current)
      (⟨state.val.1, state.property.history⟩, state.val.2) := by
  obtain ⟨support, count, pairs⟩ := recordDescend_currentStructure F contextBits fallback
    operation entry arity structureData state
  let f := recordHistoryMarginal F contextBits entry state.val.1
  have preserves : PreservesRelation operation
      (fun pre => nonplanarRowVector f pre ≠ 0) := by
    have supportEq :
        (fun pre => nonplanarRowVector f pre ≠ 0) =
          lastCoordinateProjection (fun tuple => f tuple ≠ 0) := by
      funext pre
      exact propext (nonplanarRowVector_ne_zero_iff_lastProjection f pre)
    rw [supportEq]
    exact PreservesRelation.lastCoordinateProjection operation support
  exact ⟨⟨state.property.markerCount, state.property.rowLengths, preserves, state.property.frame,
    certifiedRecordHistoryRowProgram_exact F contextBits fallback operation entry
      ⟨state.val.1, state.property.history⟩⟩, count, pairs⟩

variable (malTsev : IsMalTsev operation)
variable (structureData : RecordMarginalStructure F contextBits operation entry arity)

local notation "Complete" => EntryRayCertifiedTable P (ready) (current)
local notation "CompleteBits" => BitEncoding.restrict (rayClassTableContextEncoding P HostBits)
  (IsCompleteRayClassTable P (ready)
    (fun host pre => nonplanarRowVector ((current) host) pre ≠ 0)
    (fun host pre => nonplanarRowVector ((current) host) pre))

/-- Build the complete paid class table at the state's active split. -/
def recordDescendTableProgram :
    Program (RecordDescentState F contextBits fallback operation entry arity)
      (EntryRayCertifiedTable P (ready) (current)) StageBits CompleteBits := by
  let host := recordDescendHostProgram F contextBits fallback operation entry arity
  let frame := (projectSecond (recordHistoryContextBits contextBits F d) Ambient).restrictInput
    (predicate := IsRecordDescentState F contextBits fallback operation entry arity)
  let prepared := (host.fanout frame).certifyOutput
    (recordDescendRayInput_valid F contextBits fallback operation entry arity structureData)
  exact (certifiedEntryRayTableProgram P HostBits fallback operation Writer (ready) (current) malTsev).comp prepared

end SymPlGH.Problem.CaiChen
