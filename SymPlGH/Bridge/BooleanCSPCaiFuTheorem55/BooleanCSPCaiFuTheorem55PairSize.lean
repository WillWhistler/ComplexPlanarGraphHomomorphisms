module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairLabelStep
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55FourPortPowerBoundary
public import SymPlGH.Bridge.ActualLabelledPositiveWordSize

/-!
# Linear physical size of the four-port power chain

Each four-port step appends one fixed copy and two fixed equality
wires; its four pair closures only remove items. This gives the
intermediate-state envelope needed for a threaded source-paid printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- One physical pair contraction has no more table items than its
four input boundaries together. -/
theorem caiFuLemma46QuaternaryPair_itemCount_le
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuLemma46QuaternaryPair first second wireA wireB).gadget.itemCount ≤
      first.gadget.itemCount + second.gadget.itemCount +
        wireA.gadget.itemCount + wireB.gadget.itemCount := by
  rw [caiFuLemma46QuaternaryPair_gadget]
  let a := ((first.gadget.rotateExternal.juxtapose wireA.gadget).juxtapose
      second.gadget.rotateExternal).juxtapose wireB.gadget
  let b := a.closePair (3 : Fin 12) 4 (by decide)
  let c := b.closePair (3 : Fin 10) 4 (by decide)
  let d := c.closePair (5 : Fin 8) 6 (by decide)
  have h₁ : b.itemCount ≤ a.itemCount := by
    dsimp only [b]
    have h := a.itemCount_closePair_add_three_le
      (3 : Fin 12) 4 (by decide)
    omega
  have h₂ : c.itemCount ≤ b.itemCount := by
    dsimp only [c]
    have h := b.itemCount_closePair_add_three_le
      (3 : Fin 10) 4 (by decide)
    omega
  have h₃ : d.itemCount ≤ c.itemCount := by
    dsimp only [d]
    have h := c.itemCount_closePair_add_three_le
      (5 : Fin 8) 6 (by decide)
    omega
  have h₄ : (d.closePair (5 : Fin 6) 0 (by decide)).itemCount ≤
      d.itemCount := by
    have h := d.itemCount_closePair_add_three_le
      (5 : Fin 6) 0 (by decide)
    omega
  have hstart : a.itemCount =
      first.gadget.itemCount + second.gadget.itemCount +
        wireA.gadget.itemCount + wireB.gadget.itemCount := by
    simp only [a, itemCount_juxtapose, itemCount_rotateExternal]
    omega
  calc
    (d.closePair (5 : Fin 6) 0 (by decide)).itemCount ≤
        d.itemCount := h₄
    _ ≤ c.itemCount := h₃
    _ ≤ b.itemCount := h₂
    _ ≤ a.itemCount := h₁
    _ = _ := hstart

/-- The actual power chain grows linearly with its unary marker count,
uniformly over all intermediate prefixes. -/
theorem caiFuFourPowerBoundary_itemCount_le
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (n : ℕ) :
    (caiFuFourPowerBoundary caps source n).gadget.itemCount ≤
      source.gadget.itemCount +
        n * (source.gadget.itemCount + 2 * (caps.cap false).gadget.itemCount) := by
  induction n with
  | zero => simp [caiFuFourPowerBoundary]
  | succ n ih =>
      have hrot : (caiFuFourRotateTwo source).gadget.itemCount =
          source.gadget.itemCount := by
        rw [caiFuFourRotateTwo]
        simp only [PaletteFormalBoundary.itemCount_relabelColour]
        simp only [PaletteFormalBoundary.rotateN_succ,
          PaletteFormalBoundary.rotateN_zero]
        simp only [PaletteFormalBoundary.rotate,
          itemCount_relabel]
      have hstep := caiFuLemma46QuaternaryPair_itemCount_le
        (caiFuFourPowerBoundary caps source n)
        (caiFuFourRotateTwo source) (caps.cap false) (caps.cap false)
      rw [hrot] at hstep
      change (caiFuFourPowerBoundary caps source (n + 1)).gadget.itemCount ≤ _
      calc
        _ ≤ (caiFuFourPowerBoundary caps source n).gadget.itemCount +
              source.gadget.itemCount +
              (caps.cap false).gadget.itemCount +
              (caps.cap false).gadget.itemCount := hstep
        _ ≤ source.gadget.itemCount +
              (n + 1) * (source.gadget.itemCount +
                2 * (caps.cap false).gadget.itemCount) := by
          rw [Nat.succ_mul]
          omega

/-- The complete public shore/index label code of each power has a
degree-nine size bound in the chain length. The coefficient depends
only on the fixed palette and the selected physical source/cap. -/
theorem caiFuFourPowerBoundary_labelSize_le
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (n : ℕ) :
    closedLabelledRawBackedBitEncoding.size
      (caiFuFourPowerBoundary caps source n).cert.labelledCode ≤
      (2001 *
        (((2 * paletteChosenLabelBitBound palette + 5) * 1001 + 1) ^ 3)) *
        (source.gadget.itemCount +
          n * (source.gadget.itemCount +
            2 * (caps.cap false).gadget.itemCount) + 1) ^ 9 := by
  calc
    _ ≤ (2001 *
          (((2 * paletteChosenLabelBitBound palette + 5) * 1001 + 1) ^ 3)) *
          ((caiFuFourPowerBoundary caps source n).gadget.itemCount + 1) ^ 9 :=
      (caiFuFourPowerBoundary caps source n).cert.labelRaw_size_le_itemCount_monomial
    _ ≤ _ := by
      gcongr
      exact caiFuFourPowerBoundary_itemCount_le caps source n

end SymPlGH.Bridge
