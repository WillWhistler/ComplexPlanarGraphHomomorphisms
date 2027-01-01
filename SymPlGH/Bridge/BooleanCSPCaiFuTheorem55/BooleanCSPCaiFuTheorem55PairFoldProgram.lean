module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairFoldState
public import SymPlGH.Complexity.Structured.Constant

/-!
# Uniform source-paid physical four-port power printer

The standard threaded-list host receives a unary copy list. Its
certified state retains the already consumed prefix and the literal
palette-label code of the corresponding actual four-port power.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

abbrev BooleanCSPCaiFuTheorem55PairFoldProgram.FourCode :=
  PaletteLabelledOpenBoundary palette (fun _ : Fin 4 => false)
open BooleanCSPCaiFuTheorem55PairFoldProgram

abbrev BooleanCSPCaiFuTheorem55PairFoldProgram.FourBits : BitEncoding (FourCode (palette := palette)) :=
  paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 4 => false)

abbrev U_booleanCSPCaiFuTheorem55PairFoldProgram := listBitEncoding unitBitEncoding

/-- The chronological prefix inside the certified state is exactly
the portion of the original source list already consumed. -/
theorem caiFuFourPowerStateAfter_prefix
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (initial : CaiFuFourPowerState caps source)
    (consumed : List Unit) :
    (stateAfter (caiFuFourPowerStateStepProgram caps source).run
      initial consumed).val.1 = initial.val.1 ++ consumed := by
  induction consumed generalizing initial with
  | nil => simp
  | cons marker tail ih =>
      change (stateAfter (caiFuFourPowerStateStepProgram caps source).run
        ((caiFuFourPowerStateStepProgram caps source).run
          (initial, marker)) tail).val.1 = _
      rw [ih]
      rw [caiFuFourPowerStateStepProgram_run]
      simp only [caiFuFourPowerStateStep, List.cons_append,
        List.append_assoc]
      simp


set_option maxHeartbeats 500000 in
/-- A single monomial bounds every intermediate complete label code
and retained prefix against the original framed input. -/
theorem caiFuFourPowerStateStep_prefixBound
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    let C := 2001 *
      (((2 * paletteChosenLabelBitBound palette + 5) * 1001 + 1) ^ 3)
    let B := 2 * source.gadget.itemCount +
      2 * (caps.cap false).gadget.itemCount + 1
    IntermediateStateSizeBound
      (caiFuFourPowerStateEncoding caps source)
      unitBitEncoding
      (caiFuFourPowerStateStepProgram caps source).run
      (monomialMajorant (C * B ^ 9 + 3) 9) := by
  dsimp only
  intro initial entries consumed remaining hsplit
  let L := U_booleanCSPCaiFuTheorem55PairFoldProgram
  let G := FourBits (palette := palette)
  let S := caiFuFourPowerStateEncoding caps source
  let N := (inputEncoding S unitBitEncoding).size (initial, entries)
  let current := stateAfter
    (caiFuFourPowerStateStepProgram caps source).run initial consumed
  let C := 2001 *
    (((2 * paletteChosenLabelBitBound palette + 5) * 1001 + 1) ^ 3)
  let B := 2 * source.gadget.itemCount +
    2 * (caps.cap false).gadget.itemCount + 1
  have hprefix : current.val.1 = initial.val.1 ++ consumed :=
    caiFuFourPowerStateAfter_prefix caps source initial consumed
  have hconsumed : L.size consumed ≤ L.size entries := by
    have h := listBitEncoding_size_take_le unitBitEncoding
      entries consumed.length
    rw [hsplit] at h
    have ht : (consumed ++ remaining).take consumed.length = consumed := by simp
    rw [ht] at h
    rw [hsplit]
    exact h
  have hconcat : L.size current.val.1 + 2 =
      L.size initial.val.1 + L.size consumed := by
    rw [hprefix]
    exact listBitEncoding_size_append unitBitEncoding _ _
  have hinitial : S.size initial =
      2 * L.size initial.val.1 + 1 + G.size initial.val.2 := by
    change (prodBitEncoding L G).size initial.val = _
    rw [prodBitEncoding_size]
  have hinput : N = 2 * S.size initial + 1 + L.size entries := by
    change (prodBitEncoding S L).size (initial, entries) = _
    rw [prodBitEncoding_size]
  have hprefixSize : L.size current.val.1 ≤ N := by omega
  have hprefixLength : current.val.1.length ≤ N :=
    (length_le_listBitEncodingSize unitBitEncoding current.val.1).trans
      hprefixSize
  have hcode : G.size current.val.2 ≤
      C * (source.gadget.itemCount +
        current.val.1.length *
          (source.gadget.itemCount +
            2 * (caps.cap false).gadget.itemCount) + 1) ^ 9 := by
    rw [current.property]
    exact caiFuFourPowerBoundary_labelSize_le caps source _
  have hbudget : source.gadget.itemCount +
      current.val.1.length *
        (source.gadget.itemCount +
          2 * (caps.cap false).gadget.itemCount) + 1 ≤
      B * (N + 1) := by
    have hmul : current.val.1.length *
        (source.gadget.itemCount + 2 * (caps.cap false).gadget.itemCount) ≤
        N * (source.gadget.itemCount +
          2 * (caps.cap false).gadget.itemCount) :=
      Nat.mul_le_mul_right _ hprefixLength
    have hincrement : source.gadget.itemCount +
        2 * (caps.cap false).gadget.itemCount ≤ B := by dsimp [B]; omega
    have hmulB : N * (source.gadget.itemCount +
        2 * (caps.cap false).gadget.itemCount) ≤ N * B :=
      Nat.mul_le_mul_left N hincrement
    have hbase : source.gadget.itemCount + 1 ≤ B := by dsimp [B]; omega
    calc
      _ ≤ source.gadget.itemCount + N *
          (source.gadget.itemCount +
            2 * (caps.cap false).gadget.itemCount) + 1 := by omega
      _ ≤ B + N * B := by omega
      _ = B * (N + 1) := by ring
  have hcode' : G.size current.val.2 ≤
      (C * B ^ 9) * (N + 1) ^ 9 := by
    calc
      _ ≤ C * (source.gadget.itemCount +
          current.val.1.length *
            (source.gadget.itemCount +
              2 * (caps.cap false).gadget.itemCount) + 1) ^ 9 := hcode
      _ ≤ C * (B * (N + 1)) ^ 9 := by gcongr
      _ = (C * B ^ 9) * (N + 1) ^ 9 := by ring
  have hcurrent : S.size current =
      2 * L.size current.val.1 + 1 + G.size current.val.2 := by
    change (prodBitEncoding L G).size current.val = _
    rw [prodBitEncoding_size]
  have hpower : N + 1 ≤ (N + 1) ^ 9 := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ N + 1 by omega) (show 1 ≤ (9 : ℕ) by omega)
  rw [monomialMajorant_eval]
  change S.size current ≤ (C * B ^ 9 + 3) * (N + 1) ^ 9
  calc
    S.size current = 2 * L.size current.val.1 + 1 +
        G.size current.val.2 := hcurrent
    _ ≤ 2 * N + 1 + (C * B ^ 9) * (N + 1) ^ 9 := by omega
    _ ≤ (C * B ^ 9 + 3) * (N + 1) ^ 9 := by
      have hsmall : 2 * N + 1 ≤ 3 * (N + 1) ^ 9 := by omega
      rw [Nat.add_mul]
      omega

/-- A single standard TM2 folds all marked physical copy steps. The
certified prefix bound is uniform over arbitrary supplied start states. -/
def caiFuFourPowerStateFoldProgram
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    Program (CaiFuFourPowerState caps source × List Unit)
      (CaiFuFourPowerState caps source)
      (inputEncoding (caiFuFourPowerStateEncoding caps source)
        unitBitEncoding)
      (caiFuFourPowerStateEncoding caps source) := by
  let C := 2001 *
    (((2 * paletteChosenLabelBitBound palette + 5) * 1001 + 1) ^ 3)
  let B := 2 * source.gadget.itemCount +
    2 * (caps.cap false).gadget.itemCount + 1
  exact threadedListFold
    (caiFuFourPowerStateEncoding caps source) unitBitEncoding
    (caiFuFourPowerStateStepProgram caps source)
    (C * B ^ 9 + 3) 9
    (caiFuFourPowerStateStep_prefixBound caps source)

/-- The power state fold program iterates the power step once per marker. -/
@[simp] theorem caiFuFourPowerStateFoldProgram_run
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (initial : CaiFuFourPowerState caps source)
    (markers : List Unit) :
    (caiFuFourPowerStateFoldProgram caps source).run
      (initial, markers) =
      stateAfter (caiFuFourPowerStateStepProgram caps source).run
        initial markers := rfl

/-- From a unary marker list, print the exact actual four-port power
as a complete public palette-label code, with no virtual table label. -/
def caiFuFourPowerLabelProgram
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    Program (List Unit)
      (PaletteLabelledOpenBoundary palette (fun _ : Fin 4 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 4 => false)) := by
  let L := U_booleanCSPCaiFuTheorem55PairFoldProgram
  let G := FourBits (palette := palette)
  let rawState := prodBitEncoding L G
  let S := caiFuFourPowerStateEncoding caps source
  let initial := constant L S (caiFuFourPowerInitialState caps source)
  let foldInput := initial.fanout (Program.identity L)
  let folded := caiFuFourPowerStateFoldProgram caps source
  let erase := Program.eraseSubtype rawState
    (fun payload : List Unit × FourCode (palette := palette) =>
      payload.2 = PaletteLabelledOpenBoundary.ofBoundary
        (caiFuFourPowerBoundary caps source payload.1.length))
  let code := (projectSecond L G).comp erase
  exact code.comp (folded.comp foldInput)

/-- The paid program emits precisely the selected `(n+1)`-copy
physical chain, including its original-palette labels and port order. -/
theorem caiFuFourPowerLabelProgram_run
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (markers : List Unit) :
    (caiFuFourPowerLabelProgram caps source).run markers =
      PaletteLabelledOpenBoundary.ofBoundary
        (caiFuFourPowerBoundary caps source markers.length) := by
  change ((caiFuFourPowerStateFoldProgram caps source).run
    (caiFuFourPowerInitialState caps source, markers)).val.2 = _
  rw [caiFuFourPowerStateFoldProgram_run]
  let current := stateAfter (caiFuFourPowerStateStepProgram caps source).run
    (caiFuFourPowerInitialState caps source) markers
  have hprefix := caiFuFourPowerStateAfter_prefix caps source
    (caiFuFourPowerInitialState caps source) markers
  have hcode := current.property
  change current.val.1 = [] ++ markers at hprefix
  rw [List.nil_append] at hprefix
  rw [hprefix] at hcode
  exact hcode

end

end SymPlGH.Bridge
