module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact

/-!
# The charts of pairs of slots on the palette Lemma 15.17, Section 13

Lemma 15.17 (in the proof, `A` is presented by all the old slots, one old pair for every factor that is a
bundle; the independent slots), Section 13 (the frame on the words of the
codes), Lemma 13.19 (the passage of a word is the successive passage of its letters).

For codes of two sorts placed on a palette (`PaletteFrameData`), a pair of slots is one slot of each sort, placed at
the ordered product of the two code words and charts. The tuples of `n` pairs are placed with the first pair in
front:

* `PaletteFrameData.pairsLen`, `pairsShores`, `pairsCurrents`, `pairsChart`: the pins, shores, currents and chart of
  `n` pairs;
* `PaletteFrameData.pairsChart_iso`, `pairsChart_wire`: the chart is isometric and the identity of the pairs is a
  member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Kronecker

namespace PaletteFrameData

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {F : CodeFamily Bool}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (D : PaletteFrameData Pal F Y)

/-- The number of pins of a pair of slots. -/
abbrev pairLen : ℕ := len (D.codeWord false) + len (D.codeWord true)

/-- The shores of a pair of slots: those of the slot of sort `false`, then those of the slot of sort `true`. -/
abbrev pairShores : Fin D.pairLen → Bool := Fin.append (shores (D.codeWord false)) (shores (D.codeWord true))

/-- The currents of a pair of slots. -/
abbrev pairCurrents : Fin D.pairLen → Pal.PortCurrent :=
  Fin.append (currents (D.codeWord false)) (currents (D.codeWord true))

/-- **The chart of a pair of slots**: the ordered product of the charts of the two sorts. -/
abbrev pairChart : Matrix (Fin D.pairLen → Fin q ⊕ Fin q) (F.X false × F.X true) ℂ :=
  orderedProductChart (D.codeChart false) (D.codeChart true)

/-- The number of pins of `n` pairs of slots. -/
def pairsLen : ℕ → ℕ
  | 0 => 0
  | n + 1 => D.pairLen + pairsLen n

/-- **The shores of `n` pairs of slots**, the first pair in front. -/
def pairsShores : ∀ n : ℕ, Fin (D.pairsLen n) → Bool
  | 0 => shores (.empty : Word (Letter Pal))
  | n + 1 => Fin.append D.pairShores (pairsShores n)

/-- **The currents of `n` pairs of slots**, the first pair in front. -/
def pairsCurrents : ∀ n : ℕ, Fin (D.pairsLen n) → Pal.PortCurrent
  | 0 => currents (.empty : Word (Letter Pal))
  | n + 1 => Fin.append D.pairCurrents (pairsCurrents n)

variable (F) in
/-- The tuples of no pair are the point of the empty word. -/
abbrev pairsNilEquiv : (Fin 0 → F.X false × F.X true) ≃ Unit :=
  @Equiv.ofUnique _ Unit (Pi.uniqueOfIsEmpty _) _

/-- **The chart of `n` pairs of slots**: the ordered product of the charts of the pairs, the first pair in front. -/
def pairsChart : ∀ n : ℕ, Matrix (Fin (D.pairsLen n) → Fin q ⊕ Fin q) (Fin n → F.X false × F.X true) ℂ
  | 0 => (emptyChart q).submatrix id (pairsNilEquiv F)
  | n + 1 => (orderedProductChart D.pairChart (pairsChart n)).submatrix id
      (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm

/-- The chart of a pair of slots is an isometry. -/
theorem pairChart_iso : (D.pairChart)ᴴ * D.pairChart = 1 :=
  orderedProductChart_isometry _ _ (D.codeIso false) (D.codeIso true)

/-- The identity on a pair of slots lies in the current code map bank. -/
theorem pairChart_wire : (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ∈
    Pal.currentCodeMapBank D.pairShores D.pairShores D.pairCurrents D.pairCurrents D.pairChart D.pairChart := by
  have h := Pal.currentCodeMapBank_parallel (D.codeWire false) (D.codeWire true)
  rwa [Matrix.one_kronecker_one] at h

/-- **The chart of the pairs is isometric.** -/
theorem pairsChart_iso : ∀ n : ℕ, (D.pairsChart n)ᴴ * D.pairsChart n = 1
  | 0 => isometry_submatrix (emptyChart q) _ emptyChart_iso
  | n + 1 => isometry_submatrix _ _ (orderedProductChart_isometry _ _ D.pairChart_iso (pairsChart_iso n))

/-- **The identity of the pairs is a member.** -/
theorem pairsChart_wire : ∀ n : ℕ, (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ) ∈
    Pal.currentCodeMapBank (D.pairsShores n) (D.pairsShores n) (D.pairsCurrents n) (D.pairsCurrents n)
      (D.pairsChart n) (D.pairsChart n)
  | 0 => by
    have h := Pal.currentCodeMapBank_recastCuts D.emptyWire rfl rfl rfl rfl rfl rfl (pairsNilEquiv F)
      (pairsNilEquiv F) rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h
  | n + 1 => by
    have pair := Pal.currentCodeMapBank_parallel D.pairChart_wire (pairsChart_wire n)
    rw [Matrix.one_kronecker_one] at pair
    have h := Pal.currentCodeMapBank_recastCuts pair rfl rfl rfl rfl rfl rfl
      (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm
      (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine
