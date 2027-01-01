module

public import SymPlGH.Hardness.Sorted.HolantLadder
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitCodeProgram

/-!
# The printer of the ladder

Lemma 21.2 at the level of plane Holant codes. One unary marker pays
for each application of the fixed rung block, starting from a single rung;
a standard program prints the labelled boundary word of the ladder with
`markers.length + 1` rungs. The bound on the printed word comes from the
additive growth of the ladder and the fixed-palette encoding bound
(`KowalczykQuartic.openBoundary_size_le`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.HolantLadder

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {K : Type} [Field K] {d : ℕ} {palette : Palette K d} {B : Fin d → Fin d → K}

namespace LadderData

variable (L : LadderData palette B)

abbrev Markers_holantLadderProgram := List Unit
abbrev HolantLadderProgram.markerBits := listBitEncoding unitBitEncoding
open HolantLadderProgram

/-- Labelled two-port boundaries with both ports on the left shore. -/
abbrev LeftCode (palette : Palette K d) :=
  PaletteLabelledOpenBoundary palette (fun _ : Fin 2 => true)

/-- The bit encoding of left codes of the ladder, with both open boundary ends marked. -/
abbrev leftCodeBits (palette : Palette K d) : BitEncoding (LeftCode palette) :=
  paletteLabelledOpenBoundaryEncoding palette (fun _ : Fin 2 => true)

/-- The ladder of length `n + 1` applies the rung block to the ladder of length `n`. -/
theorem ladder_succ (n : ℕ) : L.ladder (n + 1) = L.rungBlock.applyLastPair (L.ladder n) := rfl

/-- The ladder of length `n` has at most the start items plus `n` rung blocks of items. -/
theorem ladder_itemCount_le (n : ℕ) :
    (L.ladder n).gadget.itemCount ≤ L.start.gadget.itemCount + n * L.rungBlock.gadget.itemCount := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder_succ]
    calc
      _ ≤ (L.ladder n).gadget.itemCount + L.rungBlock.gadget.itemCount :=
        PaletteFormalBoundary.applyLastPair_itemCount_le _ _
      _ ≤ _ := by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right ih _

def HolantLadderProgram.stepProgram :
    Program (LeftCode palette × Unit) (LeftCode palette)
      (prodBitEncoding (leftCodeBits palette) unitBitEncoding) (leftCodeBits palette) :=
  let source := projectFirst (leftCodeBits palette) unitBitEncoding
  let block := constant (prodBitEncoding (leftCodeBits palette) unitBitEncoding)
    (paletteLabelledOpenBoundaryEncoding palette ![true, true, !true, !true])
    (PaletteLabelledOpenBoundary.ofBoundary L.rungBlock)
  (PaletteLabelledOpenBoundary.applyLastPairProgram palette true true).comp (source.fanout block)

private theorem stepProgram_exact (source : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (stepProgram L).run (PaletteLabelledOpenBoundary.ofBoundary source, ()) =
      PaletteLabelledOpenBoundary.ofBoundary (L.rungBlock.applyLastPair source) :=
  PaletteLabelledOpenBoundary.applyLastPairProgram_ofBoundary source L.rungBlock

private theorem stateAfter_ladder (n : ℕ) (markers : Markers_holantLadderProgram) :
    stateAfter (stepProgram L).run (PaletteLabelledOpenBoundary.ofBoundary (L.ladder n)) markers =
      PaletteLabelledOpenBoundary.ofBoundary (L.ladder (n + markers.length)) := by
  induction markers generalizing n with
  | nil => rfl
  | cons marker markers ih =>
    cases marker
    change stateAfter (stepProgram L).run
      ((stepProgram L).run (PaletteLabelledOpenBoundary.ofBoundary (L.ladder n), ())) markers = _
    rw [stepProgram_exact, ← ladder_succ, ih]
    simp only [List.length_cons]
    congr 2
    omega

def itemFactor : ℕ :=
  L.start.gadget.itemCount + L.rungBlock.gadget.itemCount + 1

def HolantLadderProgram.capFactor : ℕ :=
  KowalczykQuartic.openBoundaryCost palette * itemFactor L ^ 9

private def cap (markers : Markers_holantLadderProgram) : ℕ :=
  capFactor L * (markers.length + 1) ^ 9

def capProgram : Program Markers_holantLadderProgram ℕ markerBits unaryNatBitEncoding := by
  let fixed := constant markerBits unaryNatBitEncoding
  let length := framedListLengthUnary unitBitEncoding
  let lengthPlusOne := addUnary.comp (length.fanout (fixed 1))
  let power := (fixedUnaryPower 9).comp lengthPlusOne
  exact mulUnary.comp ((fixed (capFactor L)).fanout power)

private theorem capProgram_exact (markers : Markers_holantLadderProgram) :
    (capProgram L).run markers = cap L markers := by
  simp only [capProgram, cap, Program.comp_run, Program.fanout_run,
    constant_run, mulUnary_run, fixedUnaryPower_run, addUnary_run, framedListLengthUnary_run]

/-- **The printer of the ladder**: from `n` markers, the labelled word of
the ladder with `n + 1` rungs. -/
def ladderProgram : Program Markers_holantLadderProgram (LeftCode palette) markerBits (leftCodeBits palette) :=
  let bits := leftCodeBits palette
  let initial := PaletteLabelledOpenBoundary.ofBoundary L.start
  let fold := cappedThreadFold bits unitBitEncoding (stepProgram L) initial
  let input := ((capProgram L).fanout (constant markerBits bits initial)).fanout
    (Program.identity markerBits)
  ((projectSecond unaryNatBitEncoding bits).comp fold).comp input

/-- The ladder printer on `n` markers prints the open boundary of the ladder of length `n`. -/
theorem ladderProgram_exact (markers : Markers_holantLadderProgram) :
    (L.ladderProgram).run markers = PaletteLabelledOpenBoundary.ofBoundary (L.ladder markers.length) := by
  let bits := leftCodeBits palette
  let initial := PaletteLabelledOpenBoundary.ofBoundary L.start
  let step := stepProgram L
  change ((cappedThreadFold bits unitBitEncoding step initial).run
    (((capProgram L).run markers, initial), markers)).2 = _
  rw [capProgram_exact]
  have prefixBound (consumed remaining : Markers_holantLadderProgram) (split : markers = consumed ++ remaining) :
      bits.size (stateAfter step.run initial consumed) ≤ cap L markers := by
    have hstart : initial = PaletteLabelledOpenBoundary.ofBoundary (L.ladder 0) := rfl
    change bits.size (stateAfter (stepProgram L).run initial consumed) ≤ _
    rw [hstart, stateAfter_ladder, Nat.zero_add]
    have lengthBound : consumed.length ≤ markers.length := by simp [split]
    let items := L.start.gadget.itemCount + markers.length * L.rungBlock.gadget.itemCount
    have itemBound : (L.ladder consumed.length).gadget.itemCount ≤ items :=
      (L.ladder_itemCount_le consumed.length).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ lengthBound) _)
    have itemsFit : items + 1 ≤ itemFactor L * (markers.length + 1) := by
      simp only [items, itemFactor, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      rw [Nat.mul_comm L.rungBlock.gadget.itemCount markers.length]
      omega
    calc
      _ ≤ KowalczykQuartic.openBoundaryCost palette * (items + 1) ^ 9 :=
        KowalczykQuartic.openBoundary_size_le _ items itemBound
      _ ≤ KowalczykQuartic.openBoundaryCost palette * (itemFactor L * (markers.length + 1)) ^ 9 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left itemsFit _)
      _ = _ := by simp only [cap, capFactor, mul_pow, mul_assoc]
  rw [cappedThreadFold_run_of_prefixBound bits unitBitEncoding step initial initial
    (cap L markers) markers prefixBound]
  have h := stateAfter_ladder L 0 markers
  rw [Nat.zero_add] at h
  exact h

end LadderData

end SymPlGH.Hardness.Sorted.HolantLadder
