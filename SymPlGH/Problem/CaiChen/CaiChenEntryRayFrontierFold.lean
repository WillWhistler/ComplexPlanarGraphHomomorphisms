module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayFrontierExact
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The costed frontier search

A marker is consumed for each coordinate. All intermediate states
keep the original source unchanged. After the first round their
lists contain at most as many prefixes as colours, and only the
source and finite words are retained between rounds.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))

local notation "W" => listBitEncoding (finBitEncoding d)
local notation "Front" => listBitEncoding W
local notation "Source" => entryRaySourceBits contextBits d
local notation "State" => prodBitEncoding Source Front
local notation "step" => entryRayFrontierStepProgram P contextBits fallback operation writer

/-- One step of the entry-ray frontier thread. -/
def entryRayFrontierThreadStep :
    Program ((EntryRaySource Context d × List (List (Fin d))) × Unit)
      (EntryRaySource Context d × List (List (Fin d))) (stepInputEncoding State unitBitEncoding) State :=
  ((projectFirst Source Front).fanout step).comp (projectFirst State unitBitEncoding)

local notation "thread" => entryRayFrontierThreadStep P contextBits fallback operation writer

@[simp] theorem entryRayFrontierThreadStep_run
    (state : EntryRaySource Context d × List (List (Fin d))) (token : Unit) :
    (thread).run (state, token) = (state.1, (step).run state) := rfl

private theorem entryRayFrontier_prefix_lengths
    (initial : EntryRaySource Context d × List (List (Fin d))) (steps : List Unit) :
    let after := stateAfter (thread).run initial steps
    after.1 = initial.1 ∧
      (steps ≠ [] → after.2.length ≤ d) ∧
      ∀ pre ∈ after.2, ∃ orig ∈ initial.2, pre.length = orig.length + steps.length := by
  induction steps using List.reverseRecOn with
  | nil =>
    simp only [stateAfter_nil, List.length_nil, Nat.add_zero]
    exact ⟨True.intro, fun h => False.elim (h rfl), fun pre mem => ⟨pre, mem, rfl⟩⟩
  | append_singleton past token ih =>
    obtain ⟨same, _, earlier⟩ := ih
    simp only [stateAfter_append_singleton, entryRayFrontierThreadStep_run]
    refine ⟨same, fun _ => ?_, ?_⟩
    · rw [entryRayFrontierStepProgram_run, List.length_take]
      exact min_le_left _ _
    · intro pre member
      obtain ⟨parent, present, colour, rfl⟩ :=
        entryRayFrontierStepProgram_mem_child P contextBits fallback operation writer _ _ pre member
      obtain ⟨orig, origIn, length⟩ := earlier parent present
      exact ⟨orig, origIn, by simp [length, Nat.add_assoc]⟩

theorem entryRayFrontier_prefixBound :
    IntermediateStateSizeBound State unitBitEncoding (thread).run
      (monomialMajorant (16 * (d + 1) * (finBitEncodingUniformBound d + 1)) 1) := by
  intro initial rounds consumed remaining split
  let n := (inputEncoding State unitBitEncoding).size (initial, rounds)
  let b := finBitEncodingUniformBound d + 1
  let after := stateAfter (thread).run initial consumed
  have inputSize : n = 2 * (State).size initial + 1 + (listBitEncoding unitBitEncoding).size rounds := by
    simp [n, prodBitEncoding_size]
  have initialSize : (State).size initial = 2 * (Source).size initial.1 + 1 + (Front).size initial.2 := by
    simp only [prodBitEncoding_size]
  obtain ⟨same, width, lengths⟩ := entryRayFrontier_prefix_lengths
    P contextBits fallback operation writer initial consumed
  change (State).size after ≤ (monomialMajorant (16 * (d + 1) * b) 1).eval n
  rw [monomialMajorant_eval, pow_one]
  have hb : 1 ≤ b := by dsimp [b]; omega
  have consumedLen : consumed.length ≤ n := by
    calc
      consumed.length ≤ rounds.length := by rw [split, List.length_append]; omega
      _ ≤ (listBitEncoding unitBitEncoding).size rounds := length_le_listBitEncodingSize _ _
      _ ≤ n := by omega
  have frontierSize : (Front).size after.2 ≤ 2 * ((d + 1) * (4 * b * (n + 1) + 1) + 1) := by
    by_cases none : consumed = []
    · change (Front).size (stateAfter (thread).run initial consumed).2 ≤ _
      rw [none, stateAfter_nil]
      have bound : (Front).size initial.2 ≤ n := by omega
      have scale : n + 1 ≤ b * (n + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) hb
      have space : n ≤ 4 * b * (n + 1) + 1 := by nlinarith
      have multiplier : (4 * b * (n + 1) + 1) ≤ (d + 1) * (4 * b * (n + 1) + 1) := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (4 * b * (n + 1) + 1) (show 1 ≤ d + 1 by omega)
      omega
    · have wordSize (pre : List (Fin d)) (mem : pre ∈ after.2) :
          (W).size pre ≤ 4 * b * (n + 1) := by
        obtain ⟨orig, present, length⟩ := lengths pre mem
        have originalSize := elementSize_le_listBitEncodingSize W present
        have originalLen := length_le_listBitEncodingSize (finBitEncoding d) orig
        have len : pre.length ≤ 2 * n := by omega
        have bound := finListBitEncoding_size_le_uniformBound d pre
        change (W).size pre ≤ 2 * (pre.length * b + 1) at bound
        nlinarith [Nat.mul_le_mul_right b len]
      have print := listBitEncoding_size_le W after.2 (4 * b * (n + 1)) wordSize
      have count : after.2.length ≤ d := width none
      have grow := Nat.mul_le_mul_right (4 * b * (n + 1) + 1) count
      have room : d * (4 * b * (n + 1) + 1) ≤ (d + 1) * (4 * b * (n + 1) + 1) :=
        Nat.mul_le_mul_right (4 * b * (n + 1) + 1) (Nat.le_succ d)
      omega
  have finalSize : (State).size after = 2 * (Source).size initial.1 + 1 + (Front).size after.2 := by
    rw [prodBitEncoding_size, same]
  have hostSize : (Source).size initial.1 ≤ n := by omega
  have linear : n + 1 ≤ b * (n + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) hb
  rw [finalSize]
  nlinarith

/-- Run the bounded-width frontier search once per supplied marker. -/
def entryRayFrontierProgram :
    Program ((EntryRaySource Context d × List (List (Fin d))) × List Unit)
      (EntryRaySource Context d × List (List (Fin d))) (inputEncoding State unitBitEncoding) State :=
  threadedListFold State unitBitEncoding thread (16 * (d + 1) * (finBitEncodingUniformBound d + 1)) 1
    (entryRayFrontier_prefixBound P contextBits fallback operation writer)

/-- The frontier program iterates the frontier step. -/
theorem entryRayFrontierProgram_run (initial : EntryRaySource Context d × List (List (Fin d)))
    (rounds : List Unit) :
    (entryRayFrontierProgram P contextBits fallback operation writer).run (initial, rounds) =
      stateAfter (thread).run initial rounds := rfl

section Exact

variable {t : ℕ} (f : (Fin (t + 1) → Fin d) → P.K) (source : EntryRaySource Context d)
variable (malTsev : IsMalTsev operation)
variable (valid : IsEntryRaySourceAt P contextBits operation writer f source)
variable (capacity : (nonplanarNonzeroRowRaySet P f).card ≤ d)
variable (rayPreserves : PreservesRelation operation (NonplanarNonzeroRowRayRelation P f))

include malTsev valid capacity rayPreserves in
private theorem entryRayFrontier_exact_prefix (rounds : List Unit) (bound : rounds.length ≤ t) :
    let after := stateAfter (thread).run (source, [[]]) rounds
    after.1 = source ∧
      (∀ pre ∈ after.2, pre.length = rounds.length) ∧
      frontierRowRays P f after.2 = frontierRowRays P f [[]] := by
  induction rounds using List.reverseRecOn with
  | nil => simp [stateAfter]
  | append_singleton past token ih =>
    have hpast : past.length < t := by
      simp only [List.length_append, List.length_singleton] at bound
      omega
    obtain ⟨same, lengths, coverage⟩ := ih hpast.le
    simp only [stateAfter_append_singleton, entryRayFrontierThreadStep_run, List.length_append,
      List.length_singleton]
    let last := stateAfter (thread).run (source, [[]]) past
    change last.1 = source ∧ _ ∧ _
    have sourceAsPair : (source, last.2) = last := Prod.ext same.symm rfl
    have exact := entryRayFrontierStepProgram_exact P contextBits fallback operation writer f source
      malTsev valid last.2 past.length lengths hpast capacity rayPreserves
    rw [sourceAsPair] at exact
    exact ⟨same, exact.1, exact.2.2.trans coverage⟩

include malTsev valid capacity rayPreserves in
/-- After the supplied coordinate markers, the retained full
prefixes cover every active row ray. -/
theorem entryRayFrontierProgram_exact :
    let after := (entryRayFrontierProgram P contextBits fallback operation writer).run
      ((source, [[]]), source.2.1)
    after.1 = source ∧
      (∀ pre ∈ after.2, pre.length = t) ∧ after.2.length ≤ d ∧
      frontierRowRays P f after.2 = frontierRowRays P f [[]] := by
  obtain ⟨same, lengths, coverage⟩ :=
    entryRayFrontier_exact_prefix P contextBits fallback operation writer f source malTsev
      valid capacity rayPreserves source.2.1 valid.arity.le
  obtain ⟨_, width, _⟩ := entryRayFrontier_prefix_lengths P contextBits fallback operation writer
    (source, [[]]) source.2.1
  rw [entryRayFrontierProgram_run]
  refine ⟨same, fun pre mem => (lengths pre mem).trans valid.arity, ?_, coverage⟩
  by_cases none : source.2.1 = []
  · rw [none, stateAfter_nil]
    have positive : 1 ≤ d := by have := fallback.isLt; omega
    exact positive
  · exact width none

end Exact

end SymPlGH.Problem.CaiChen
