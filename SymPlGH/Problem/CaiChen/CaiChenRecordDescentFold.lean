module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentAdvanceSize
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# The polynomial-time descent fold

Each new class-family word and support-frame word is bounded in
the original source fields. A fold state retains at most one family
per suffix depth, so its bound is independent of the number of
prior evaluations of the row writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)
variable (malTsev : IsMalTsev operation)
variable (structureData : RecordMarginalStructure F contextBits operation entry arity)
variable (defaultContext : Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "Stage" => RecordDescentState F contextBits fallback operation entry arity
local notation "StageBits" => recordDescentStateBits F contextBits fallback operation entry arity
local notation "Base" => prodBitEncoding contextBits (listBitEncoding unitBitEncoding)
local notation "Past" => recordClassHistoryBits F d
local notation "Entries" => listBitEncoding (splitLocalClassEntryEncoding P)
local notation "Frame" => physicalTypeSearchSourceEncoding d
local notation "advance" => recordDescentAdvanceProgram F contextBits fallback operation entry arity
  malTsev structureData defaultContext
local notation "classes" => recordDescendClassEntriesProgram F contextBits fallback operation entry arity
  malTsev structureData defaultContext

/-- Each unit marker triggers one certified descent transition. -/
def recordDescentStepClient :
    Program (RecordDescentState F contextBits fallback operation entry arity × Unit)
      (RecordDescentState F contextBits fallback operation entry arity)
      (stepInputEncoding StageBits unitBitEncoding) StageBits :=
  (advance).comp (projectFirst StageBits unitBitEncoding)

local notation "step" => recordDescentStepClient F contextBits fallback operation entry arity
  malTsev structureData defaultContext

/-- A descent step advances the state. -/
@[simp] theorem recordDescentStepClient_run
    (state : RecordDescentState F contextBits fallback operation entry arity) (marker : Unit) :
    (step).run (state, marker) = (advance).run state := rfl

/-- The source stays fixed and the history grows until the last
proper prefix has been processed. -/
theorem recordDescent_stateAfter_progress
    (initial : RecordDescentState F contextBits fallback operation entry arity) (steps : List Unit) :
    let final := stateAfter (step).run initial steps
    final.val.1.1 = initial.val.1.1 ∧ final.val.1.2.length =
      min (initial.val.1.2.length + steps.length) (initial.val.1.1.2.length - 1) := by
  induction steps using List.reverseRecOn with
  | nil =>
    simp only [stateAfter_nil, List.length_nil, Nat.add_zero]
    exact ⟨True.intro, (min_eq_left initial.property.history.1).symm⟩
  | append_singleton previous marker ih =>
    let state := stateAfter (step).run initial previous
    obtain ⟨same, counted⟩ := ih
    simp only [stateAfter_append_singleton, recordDescentStepClient_run, List.length_append,
      List.length_singleton]
    refine ⟨(recordDescentAdvanceProgram_base F contextBits fallback operation entry arity
      malTsev structureData defaultContext state).trans same, ?_⟩
    have markers := congrArg (fun base : Context × List Unit => base.2.length) same
    change state.val.1.1.2.length = initial.val.1.1.2.length at markers
    rw [recordDescentAdvanceProgram_classCount, counted, markers]
    omega

private theorem recordDescentState_size
    (state : RecordDescentState F contextBits fallback operation entry arity) :
    (StageBits).size state =
      2 * (2 * (Base).size state.val.1.1 + 1 + (Past).size state.val.1.2) + 1 +
        (Frame).size state.val.2 := by
  change (entryRaySourceBits (recordHistoryContextBits contextBits F d) d).size state.val = _
  simp only [entryRaySourceBits, recordHistoryContextBits, prodBitEncoding_size]

private def descentFoldBitBudget (d : ℕ) (families : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * (2 * n + 1 + 2 * (n * (n + families n + 1) + 1)) + 1 +
    (n + physicalClassStateBitBudget d n (expandedAmbientFrameRowBudget d n))

private theorem descentFoldBitBudget_poly (d : ℕ) {families : ℕ → ℕ}
    (familyPoly : PolynomiallyBoundedBy families (fun n : ℕ => n)) :
    PolynomiallyBoundedBy (descentFoldBitBudget d families) (fun n : ℕ => n) := by
  have var := polynomiallyBoundedBy_refl (fun n : ℕ => n)
  have framePoly := physicalClassStateBitBudget_poly d (expandedAmbientFrameRowBudget_poly d)
  unfold descentFoldBitBudget
  repeat' (first
    | exact var
    | exact familyPoly
    | exact framePoly
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- A single polynomial caps every state of every descent prefix.
Only newly printed family and witness words need a fresh bound,
since the original input already contains the older words. -/
theorem recordDescentFold_intermediateBound {heightC heightE : ℕ}
    (height : RecordMarginalBitHeight F contextBits entry arity heightC heightE) :
    ∃ constant exponent : ℕ,
      IntermediateStateSizeBound StageBits unitBitEncoding (step).run (monomialMajorant constant exponent) := by
  obtain ⟨familyC, familyE, newFamilyBound⟩ := recordDescendClassEntries_size_le F contextBits fallback
    operation entry arity malTsev structureData defaultContext height
  let familyCap (n : ℕ) := familyC * (n + 1) ^ familyE
  have familyPoly : PolynomiallyBoundedBy familyCap (fun n : ℕ => n) :=
    ⟨familyC, familyE, fun _ => le_rfl⟩
  obtain ⟨constant, exponent, cap⟩ := descentFoldBitBudget_poly d familyPoly
  refine ⟨constant, exponent, ?_⟩
  intro initial steps used rest _
  let n := (inputEncoding StageBits unitBitEncoding).size (initial, steps)
  let fit (state : Stage) : Prop :=
    (Base).size state.val.1.1 ≤ n ∧
      (∀ family ∈ state.val.1.2, (Entries).size family ≤ n + familyCap n) ∧
      (Frame).size state.val.2 ≤ n + physicalClassStateBitBudget d n (expandedAmbientFrameRowBudget d n)
  have startSize : (StageBits).size initial ≤ n := by
    change (StageBits).size initial ≤
      (prodBitEncoding StageBits (listBitEncoding unitBitEncoding)).size (initial, steps)
    simp only [prodBitEncoding_size]
    omega
  have startHost := recordDescentState_size F contextBits fallback operation entry arity initial
  have fitsInitial : fit initial := by
    refine ⟨by omega, ?_, by omega⟩
    intro family member
    have item := elementSize_le_listBitEncodingSize Entries member
    change (Entries).size family ≤ (Past).size initial.val.1.2 at item
    omega
  have stepFits (state : Stage) (before : fit state) : fit ((advance).run state) := by
    obtain ⟨baseFits, oldFamiliesFit, frameFits⟩ := before
    have baseBits : contextBits.size state.val.1.1.1 ≤ n := by
      simp only [prodBitEncoding_size] at baseFits
      omega
    have arityFits : state.val.1.1.2.length ≤ n := by
      have len := length_le_listBitEncodingSize unitBitEncoding state.val.1.1.2
      simp only [prodBitEncoding_size] at baseFits
      omega
    by_cases active : 0 < state.val.2.1.length
    · refine ⟨?_, ?_, ?_⟩
      · rw [recordDescentAdvanceProgram_base]
        exact baseFits
      · rw [recordDescentAdvanceProgram_run_val, ite_eq_left active]
        intro family member
        rcases List.mem_append.mp member with old | new
        · exact oldFamiliesFit family old
        · have eq : family = (classes).run state := List.mem_singleton.mp new
          rw [eq]
          exact (newFamilyBound state active n baseBits arityFits).trans (Nat.le_add_left _ _)
      · exact (recordDescentAdvanceProgram_frame_bitBound F contextBits fallback operation entry arity
          malTsev structureData defaultContext state active n arityFits).trans (Nat.le_add_left _ _)
    · have same : ((advance).run state) = state := by
        apply Subtype.ext
        rw [recordDescentAdvanceProgram_run_val, ite_eq_right active]
      rw [same]
      exact ⟨baseFits, oldFamiliesFit, frameFits⟩
  have everything (rounds : List Unit) : fit (stateAfter (step).run initial rounds) := by
    induction rounds using List.reverseRecOn with
    | nil => exact fitsInitial
    | append_singleton seen marker ih =>
      rw [stateAfter_append_singleton, recordDescentStepClient_run]
      exact stepFits _ ih
  let final := stateAfter (step).run initial used
  have finalFit : fit final := everything used
  obtain ⟨baseFits, entriesFit, frameFits⟩ := finalFit
  have length : final.val.1.2.length ≤ n := by
    have lim := final.property.history.1
    have a := length_le_listBitEncodingSize unitBitEncoding final.val.1.1.2
    simp only [prodBitEncoding_size] at baseFits
    omega
  have historySize : (Past).size final.val.1.2 ≤ 2 * (n * (n + familyCap n + 1) + 1) := by
    have printed := listBitEncoding_size_le Entries final.val.1.2 (n + familyCap n) entriesFit
    exact printed.trans (by gcongr)
  change (StageBits).size final ≤ (monomialMajorant constant exponent).eval n
  rw [monomialMajorant_eval, recordDescentState_size]
  apply le_trans _ (cap n)
  unfold descentFoldBitBudget
  omega

/-- Run the exact descent for the given physical iteration word. -/
def recordDescentFoldProgram {heightC heightE : ℕ}
    (height : RecordMarginalBitHeight F contextBits entry arity heightC heightE) :
    Program (RecordDescentState F contextBits fallback operation entry arity × List Unit)
      (RecordDescentState F contextBits fallback operation entry arity)
      (inputEncoding StageBits unitBitEncoding) StageBits := by
  let bounds := recordDescentFold_intermediateBound F contextBits fallback operation entry arity
    malTsev structureData defaultContext height
  exact threadedListFold StageBits unitBitEncoding step (Classical.choose bounds)
    (Classical.choose (Classical.choose_spec bounds)) (Classical.choose_spec (Classical.choose_spec bounds))

/-- The descent fold program runs the descent. -/
theorem recordDescentFoldProgram_run {heightC heightE : ℕ}
    (height : RecordMarginalBitHeight F contextBits entry arity heightC heightE)
    (state : RecordDescentState F contextBits fallback operation entry arity) (steps : List Unit) :
    (recordDescentFoldProgram F contextBits fallback operation entry arity
      malTsev structureData defaultContext height).run (state, steps) =
      stateAfter (step).run state steps := rfl

end SymPlGH.Problem.CaiChen
