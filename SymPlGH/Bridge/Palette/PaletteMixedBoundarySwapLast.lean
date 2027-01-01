module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord
public import SymPlGH.Bridge.Palette.PaletteAdjacentMiddlePairIndex
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition
public import SymPlGH.Bridge.FixedPairingVocabulary
public import SymPlGH.Bridge.Palette.PaletteRectangularTensorEquiv
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Core.Finite.FiniteGroupCopyFeedback
/-!
# A physical mixed-boundary adjacent swap interface

The source boundary may have an arbitrary mixed-colour prefix. Its
final two ports lie on one shore and meet two opposite-shore input
ports of a supplied actual four-port swap. We first construct the
two legal adjacent closures with their genuine palette certificates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

def middleClosingThird (a b : ℕ) (ha : 0 < a) :
    Fin ((a + b) + 2) := ⟨a - 1, by omega⟩

theorem middleClosingThird_ne_first (a b : ℕ) (ha : 0 < a) :
    middleClosingThird a b ha ≠ middlePairFirst a b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [middleClosingThird, middlePairFirst, Fin.val_mk] at hv
  omega

theorem middleClosingThird_ne_second (a b : ℕ) (ha : 0 < a) :
    middleClosingThird a b ha ≠ middlePairSecond a b := by
  intro h
  have hv := congrArg Fin.val h
  simp only [middleClosingThird, middlePairSecond, Fin.val_mk] at hv
  omega

theorem middleClosingFirst_predecessor (a b : ℕ)
    (ha : 0 < a) :
    (finRotate ((a + b) + 2)).symm (middlePairFirst a b) =
      middleClosingThird a b ha := by
  apply Fin.ext
  have hnonzero : middlePairFirst a b ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [middlePairFirst] at hv
    omega
  rw [coe_finRotate_symm_of_ne_zero hnonzero]
  simp [middleClosingThird, middlePairFirst]

theorem middleClosingSecond_predecessor (a b : ℕ) :
    (finRotate ((a + b) + 2)).symm (middlePairSecond a b) =
      middlePairFirst a b := by
  apply Fin.ext
  have hnonzero : middlePairSecond a b ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [middlePairSecond] at hv
  rw [coe_finRotate_symm_of_ne_zero hnonzero]
  simp [middlePairFirst, middlePairSecond]

/-- Close any consecutive opposite-shore pair with at least one
surviving port before it. This packages the exact predecessor witness
needed by the planar adjacent-pair theorem. -/
def PaletteFormalBoundary.closeMiddleCanonical
    {palette : Palette F d} {a b : ℕ}
    {word : Fin ((a + b) + 2) → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (ha : 0 < a)
    (hcolour : word (middlePairFirst a b) ≠
      word (middlePairSecond a b)) :
    PaletteFormalBoundary palette
      (PaletteFormalBoundary.deleteBoundaryWord word
        (middlePairFirst a b) (middlePairSecond a b)
        (middlePair_distinct a b)) :=
  diagram.closeAdjacentCanonical
    (middlePairFirst a b) (middlePairSecond a b)
    (middleClosingThird a b ha)
    (middlePair_distinct a b)
    (middleClosingThird_ne_first a b ha)
    (middleClosingThird_ne_second a b ha)
    (middleClosingFirst_predecessor a b ha)
    (middleClosingSecond_predecessor a b)
    hcolour

/-- The physical word of a two-input, two-output swap placed after a
host whose final two ports both have shore `side`. -/
def mixedSwapWord (side : Bool) : Fin (2 + 2) → Bool :=
  Fin.append (fun _ : Fin 2 => !side) (fun _ : Fin 2 => side)

private theorem mixedSwapWord_output (side : Bool) (i : Fin 2) :
    mixedSwapWord side (Fin.natAdd 2 i) = side := by
  simp only [mixedSwapWord, Fin.append_right]

/-- A supplied *actual* unit swap on the two shores. The table is
specified as an ordered four-port tensor, including its boundary
orientation. No group-copy resource is inferred here. -/
structure ActualMixedUnitSwap
    (palette : Palette F d) (side : Bool) where
  diagram : PaletteFormalBoundary palette (mixedSwapWord side)
  table : ∀ assignment : Fin (2 + 2) → Domain d,
    diagram.sourceValue assignment =
      if assignment 0 = assignment 2 ∧ assignment 1 = assignment 3
      then 1 else 0

/-- A two-port cyclic cut transports the supplied actual swap to the
opposite shore orientation. Since the four-port crossing pairs old
positions `0–2` and `1–3`, its unit table survives this half-turn. -/
def ActualMixedUnitSwap.opposite
    {palette : Palette F d}
    (swap : ActualMixedUnitSwap palette true) :
    ActualMixedUnitSwap palette false := by
  have hstart : mixedSwapWord true =
      Fin.append (fun _ : Fin 2 => false)
        (fun _ : Fin 2 => true) := rfl
  let base := swap.diagram.relabelColour hstart
  let rotated := base.rotateBlockSwap
    (fun _ : Fin 2 => false) (fun _ : Fin 2 => true)
  have hword : Fin.append (fun _ : Fin 2 => true)
      (fun _ : Fin 2 => false) = mixedSwapWord false := rfl
  refine ⟨rotated.relabelColour hword, ?_⟩
  intro assignment
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  change (base.rotateBlockSwap
    (fun _ : Fin 2 => false) (fun _ : Fin 2 => true)).sourceValue
      assignment = _
  rw [PaletteFormalBoundary.sourceValue_rotateBlockSwap,
    PaletteFormalBoundary.sourceValue_relabelColour, swap.table]
  have h0 : (assignment ∘ finAddFlip) (0 : Fin (2 + 2)) =
      assignment 2 := by
    change assignment (finAddFlip (0 : Fin (2 + 2))) = assignment 2
    congr 1
  have h1 : (assignment ∘ finAddFlip) (1 : Fin (2 + 2)) =
      assignment 3 := by
    change assignment (finAddFlip (1 : Fin (2 + 2))) = assignment 3
    congr 1
  have h2 : (assignment ∘ finAddFlip) (2 : Fin (2 + 2)) =
      assignment 0 := by
    change assignment (finAddFlip (2 : Fin (2 + 2))) = assignment 0
    congr 1
  have h3 : (assignment ∘ finAddFlip) (3 : Fin (2 + 2)) =
      assignment 1 := by
    change assignment (finAddFlip (3 : Fin (2 + 2))) = assignment 1
    congr 1
  rw [h0, h1, h2, h3]
  simp only [eq_comm]

private theorem first_joinColour
    {n : ℕ} (word : Fin (n + 2) → Bool) (side : Bool)
    (hside : word ⟨n + 1, by omega⟩ = side) :
    (Fin.append word (mixedSwapWord side))
        (middlePairFirst (n + 1) 3) ≠
      (Fin.append word (mixedSwapWord side))
        (middlePairSecond (n + 1) 3) := by
  have hfirst : middlePairFirst (n + 1) 3 =
      Fin.castAdd 4 (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
  have hsecond : middlePairSecond (n + 1) 3 =
      Fin.natAdd (n + 2) (0 : Fin 4) := Fin.ext rfl
  rw [hfirst, hsecond, Fin.append_left, Fin.append_right]
  change word ⟨n + 1, by omega⟩ ≠ !side
  rw [hside]
  cases side <;> decide

private theorem second_joinColour
    {n : ℕ} (word : Fin (n + 2) → Bool) (side : Bool)
    (hside : word ⟨n, by omega⟩ = side) :
    PaletteFormalBoundary.deleteBoundaryWord
        (Fin.append word (mixedSwapWord side))
        (middlePairFirst (n + 1) 3)
        (middlePairSecond (n + 1) 3)
        (middlePair_distinct (n + 1) 3)
        (middlePairFirst n 2) ≠
      PaletteFormalBoundary.deleteBoundaryWord
        (Fin.append word (mixedSwapWord side))
        (middlePairFirst (n + 1) 3)
        (middlePairSecond (n + 1) 3)
        (middlePair_distinct (n + 1) 3)
        (middlePairSecond n 2) := by
  rw [deleteBoundaryWord_middlePair (n + 1) 3,
    deleteBoundaryWord_middlePair (n + 1) 3]
  have hfirst : middlePairExpanded (n + 1) 3
      (middlePairFirst n 2) =
        Fin.castAdd 4 (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext (by
    simp [middlePairExpanded, middlePairFirst])
  have hsecond : middlePairExpanded (n + 1) 3
      (middlePairSecond n 2) =
        Fin.natAdd (n + 2) (1 : Fin 4) := Fin.ext (by
    simp [middlePairExpanded, middlePairSecond])
  rw [hfirst, hsecond, Fin.append_left, Fin.append_right]
  change word ⟨n, by omega⟩ ≠ !side
  rw [hside]
  cases side <;> decide

/-- The two physical closures restore exactly the original shore
word, including every colour in an arbitrary mixed prefix. -/
theorem swapLast_deleted_word
    {n : ℕ} (word : Fin (n + 2) → Bool) (side : Bool)
    (hfirst : word ⟨n, by omega⟩ = side)
    (hlast : word ⟨n + 1, by omega⟩ = side) :
    PaletteFormalBoundary.deleteBoundaryWord
      (PaletteFormalBoundary.deleteBoundaryWord
        (Fin.append word (mixedSwapWord side))
        (middlePairFirst (n + 1) 3)
        (middlePairSecond (n + 1) 3)
        (middlePair_distinct (n + 1) 3))
      (middlePairFirst n 2) (middlePairSecond n 2)
      (middlePair_distinct n 2) = word := by
  funext i
  rw [deleteBoundaryWord_middlePair n 2,
    deleteBoundaryWord_middlePair (n + 1) 3]
  by_cases hi : i.val < n
  · have hindex : middlePairExpanded (n + 1) 3
        (middlePairExpanded n 2 i) = Fin.castAdd 4 i := by
      apply Fin.ext
      simp [middlePairExpanded, hi, show i.val < n + 1 by omega]
    rw [hindex, Fin.append_left]
  · have hiBound : i.val = n ∨ i.val = n + 1 := by omega
    rcases hiBound with hiEq | hiEq
    · have hindex : middlePairExpanded (n + 1) 3
          (middlePairExpanded n 2 i) =
            Fin.natAdd (n + 2) (2 : Fin 4) := by
        apply Fin.ext
        simp [middlePairExpanded, hi,
          show ¬ i.val + 2 < n + 1 by omega]
        omega
      rw [hindex, Fin.append_right]
      change mixedSwapWord side (Fin.natAdd 2 (0 : Fin 2)) = word i
      rw [mixedSwapWord_output]
      have heq : i = ⟨n, by omega⟩ := Fin.ext hiEq
      rw [heq]
      exact hfirst.symm
    · have hindex : middlePairExpanded (n + 1) 3
          (middlePairExpanded n 2 i) =
            Fin.natAdd (n + 2) (3 : Fin 4) := by
        apply Fin.ext
        simp [middlePairExpanded, hi,
          show ¬ i.val + 2 < n + 1 by omega]
        omega
      rw [hindex, Fin.append_right]
      change mixedSwapWord side (Fin.natAdd 2 (1 : Fin 2)) = word i
      rw [mixedSwapWord_output]
      have heq : i = ⟨n + 1, by omega⟩ := Fin.ext hiEq
      rw [heq]
      exact hlast.symm

end SymPlGH.Bridge
