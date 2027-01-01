module

public import SymPlGH.Diagram.RawVerticalFoldMachineStep
public import SymPlGH.Diagram.RawGlueFoldMachineBound

/-!
# Polynomial bound for every vertical-fold prefix

The raw pair-glue table invariant is independent of which two positions are
joined. It therefore applies to the adjacent-middle schedule as well. This
module checks the retained counter and bounds the entire framed state after
every physical driver prefix, including malformed inputs.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

/-- One adjacent-middle step preserves the general pair-glue invariant. -/
theorem GlueFoldIntermediateInvariant.verticalStep
    {initial : RawShapeCode}
    {outer arity steps : ℕ}
    {state : GlueFoldMachineState}
    (h : GlueFoldIntermediateInvariant
      initial outer arity steps state)
    (entry : ℕ) :
    GlueFoldIntermediateInvariant
      initial outer arity (steps + 1)
      (verticalFoldMachineStep (state, entry)) := by
  rcases state with ⟨⟨currentOuter, remaining⟩, current⟩
  have hOuter : currentOuter = outer := h.outerEq
  have hRemaining : remaining ≤ arity := h.remainingLe
  have hTables :
      GlueFoldTableInvariant initial current steps := h.tables
  by_cases hzero : remaining = 0
  · have hnext : GlueFoldIntermediateInvariant
          initial outer arity (steps + 1)
          ((currentOuter, remaining), current) :=
        { outerEq := hOuter
          remainingLe := hRemaining
          tables :=
            { flagCountLe := hTables.flagCountLe
              vertexCountEq := hTables.vertexCountEq
              boundaryCountLe := hTables.boundaryCountLe
              circlesLe := hTables.circlesLe.trans (by omega)
              itemCountLe := hTables.itemCountLe
              rowsEq := hTables.rowsEq
              payload := hTables.payload } }
    simpa [verticalFoldMachineStep, hzero] using hnext
  · have hnext : GlueFoldIntermediateInvariant
        initial outer arity (steps + 1)
        ((currentOuter, remaining - 1),
          current.gluePair
            (currentOuter + (remaining - 1))
            (currentOuter + remaining)) :=
      { outerEq := hOuter
        remainingLe := (Nat.sub_le _ _).trans hRemaining
        tables := hTables.gluePair
          (currentOuter + (remaining - 1))
          (currentOuter + remaining) }
    simpa [verticalFoldMachineStep, hzero] using hnext

/-- Every physical prefix has bounded raw tables and unchanged outer
counter. The entry payloads may be arbitrary. -/
theorem verticalFoldMachineStep_prefixInvariant
    (code : RawShapeCode) (outer arity : ℕ)
    (consumed : List ℕ) :
    GlueFoldIntermediateInvariant
      code outer arity consumed.length
      (stateAfter verticalFoldMachineStep
        ((outer, arity), code) consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      exact
        { outerEq := rfl
          remainingLe := le_refl _
          tables := GlueFoldTableInvariant.refl code }
  | append_singleton consumedPrefix entry ih =>
      simpa only [List.length_append, List.length_singleton,
        Nat.add_zero, stateAfter_append_singleton]
        using ih.verticalStep entry

/-- Each prefix state is at most cubic in the complete initial state and
framed driver word. -/
theorem verticalFoldMachineStep_stateSize_le
    (code : RawShapeCode) (outer arity : ℕ)
    (entries consumed remaining : List ℕ)
    (hpieces : entries = consumed ++ remaining) :
    let initial : GlueFoldMachineState :=
      ((outer, arity), code)
    let inputSize :=
      (inputEncoding glueFoldMachineStateEncoding
        natBitEncoding).size (initial, entries)
    glueFoldMachineStateEncoding.size
        (stateAfter verticalFoldMachineStep initial consumed) ≤
      100 * (inputSize + 1) ^ 3 := by
  dsimp only
  let current :=
    stateAfter verticalFoldMachineStep
      ((outer, arity), code) consumed
  let size := bitEncoding.size code
  let outerSize := natBitEncoding.size outer
  let aritySize := natBitEncoding.size arity
  let driverSize :=
    (listBitEncoding natBitEncoding).size entries
  let consumedSize := natBitEncoding.size consumed.length
  let inputSize :=
    (inputEncoding glueFoldMachineStateEncoding
      natBitEncoding).size
        (((outer, arity), code), entries)
  have hinput :
      inputSize =
        2 * (2 * (2 * outerSize + 1 + aritySize) +
          1 + size) + 1 + driverSize := by
    simp [inputSize, glueFoldMachineStateEncoding,
      size, outerSize, aritySize, driverSize]
  have hshape : size ≤ inputSize := by omega
  have houter : outerSize ≤ inputSize := by omega
  have harity : aritySize ≤ inputSize := by omega
  have hdriver : driverSize ≤ inputSize := by omega
  have hprefix : consumed.length ≤ entries.length := by
    rw [hpieces]
    simp
  have hlen := length_le_listEncodingTokenCount
    natBitEncoding entries
  have hdriverExact := listBitEncoding_size
    natBitEncoding entries
  have hconsumedSize : consumedSize ≤ inputSize := by
    have hnat : consumedSize ≤ consumed.length := by
      change natBitEncoding.size consumed.length ≤
        consumed.length
      rw [natBitEncoding_size_eq_natSize]
      exact natSize_le_self consumed.length
    dsimp [driverSize] at hdriver
    omega
  have hinvariant :=
    verticalFoldMachineStep_prefixInvariant
      code outer arity consumed
  have hcurrent :
      bitEncoding.size current.2 ≤
        2 * (size *
          (2 * (size *
            (size + consumedSize + 2) + 1) + 1) + 1) := by
    exact hinvariant.tables.bitSize_le
  have hremaining :
      natBitEncoding.size current.1.2 ≤ aritySize := by
    exact natBitEncoding_size_mono
      hinvariant.remainingLe
  have hcurrentOuter :
      natBitEncoding.size current.1.1 = outerSize := by
    rw [hinvariant.outerEq]
  have hstate :
      glueFoldMachineStateEncoding.size current =
        2 * (2 * natBitEncoding.size current.1.1 +
          1 + natBitEncoding.size current.1.2) +
          1 + bitEncoding.size current.2 := by
    simp [glueFoldMachineStateEncoding]
  have hcodeMajor :
      bitEncoding.size current.2 ≤
        2 * (inputSize *
          (2 * (inputSize *
            (2 * inputSize + 2) + 1) + 1) + 1) := by
    calc
      bitEncoding.size current.2 ≤
          2 * (size *
            (2 * (size *
              (size + consumedSize + 2) + 1) + 1) + 1) :=
        hcurrent
      _ ≤
          2 * (inputSize *
            (2 * (inputSize *
              (2 * inputSize + 2) + 1) + 1) + 1) := by
        gcongr; omega
  rw [show
      (inputEncoding glueFoldMachineStateEncoding
        natBitEncoding).size
          (((outer, arity), code), entries) =
        inputSize from rfl]
  rw [show
      stateAfter verticalFoldMachineStep
          ((outer, arity), code) consumed =
        current from rfl]
  rw [hstate, hcurrentOuter]
  nlinarith [sq_nonneg (inputSize : ℤ)]

/-- Explicit cubic envelope for the generic threaded-list host. -/
theorem verticalFoldMachineStep_intermediateSizeBound :
    IntermediateStateSizeBound
      glueFoldMachineStateEncoding natBitEncoding
      verticalFoldMachineStep
      (monomialMajorant 100 3) := by
  intro initial entries consumed remaining hpieces
  rcases initial with ⟨⟨outer, arity⟩, code⟩
  simpa only [monomialMajorant_eval] using
    verticalFoldMachineStep_stateSize_le
      code outer arity entries consumed remaining hpieces

end SymPlGH.Diagram.RawShapeCode
