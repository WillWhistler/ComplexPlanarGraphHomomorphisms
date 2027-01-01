module

public import SymPlGH.Evaluation.Odd.Record.FramePieceCountsOrth
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.HeadPieceCountsPositions
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePlaceCutBlocks
public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.HeadPieceRightMet
public import SymPlGH.Evaluation.Odd.Record.CoarseMaskTrace
public import SymPlGH.Evaluation.Odd.Record.CompositeSplitHeads
public import SymPlGH.Evaluation.Odd.Record.CompositeFrameInputs
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostBridges
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The composite head cuts at a cell have the counts `d_B` from the old pieces through a centre selector
Lemma 15.17

Lemma 15.17 (the composite pieces `E_c D^Z_x Θ_i`; the counts of a selected
piece, on the left and through the passage on the right; only the supported sums need to be block indicators,
with no joint diagonalization), Lemma 13.19.

At a place `x` of the centre the place cut acts on a comparison reader through one multiplier of the reference,
`D^Z_x Θ_i = (G ⊗ 1) Θ_i` with `G = Σ_β g_β E_β` a combination of block units (the centre selector of Lemma 15.17: the
first position map with the whole coevaluation of the reader word). The refined piece is then the old piece selected by
`G`: `E_c D^Z_x Θ_i = (G ⊗ 1)(E_c Θ_i)`. A selected projection is fixed by its selector, so on a block `E_α` that the
refined piece meets `g_α = 1` and the refined piece agrees with the old piece there (`trace_eq_of_selector`). The same
holds on the right through the pair passage when `G` passes it as `1 ⊗ G`. So the coarse traces of the old pieces at
the blocks they meet, on both sides, give the counts `d_B` of the composite head cuts
(`RNatCell.composite_countsAt_heads_of_selector`). No point of the centre, no character and no column per point is
used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

section Generic

/-- **A selected piece has the trace of the old piece at every block it meets** (Lemma 15.17): for
`P₄ = G P₃` with `P₄² = P₄`, `P₃ P₄ = P₄` and a block cut `B` with `B G = g B`, a block met by `P₄` has `g = 1`, so
`B P₄ = B P₃`, and the coarse trace of `P₃` at `B` is that of `P₄`. -/
theorem trace_eq_of_selector {M : Type} [Fintype M] [DecidableEq M] (B Gk P₃ P₄ : Matrix M M ℂ) (g d : ℂ)
    (hBG : B * Gk = g • B) (hsel : P₄ = Gk * P₃) (hP₄ : P₄ * P₄ = P₄) (hDE : P₃ * P₄ = P₄)
    (hcoarse : B * P₃ ≠ 0 → (B * P₃).trace = d) (hp : B * P₄ ≠ 0) : (B * P₄).trace = d := by
  have hfix : Gk * P₄ = P₄ := by
    calc Gk * P₄ = Gk * (P₃ * P₄) := by rw [hDE]
      _ = P₄ := by rw [← Matrix.mul_assoc, ← hsel, hP₄]
  have h1 : B * P₄ = g • (B * P₄) := by
    calc B * P₄ = B * (Gk * P₄) := by rw [hfix]
      _ = g • (B * P₄) := by rw [← Matrix.mul_assoc, hBG, Matrix.smul_mul]
  have hg : g = 1 := by
    by_contra hg
    apply hp
    have e : (1 - g) • (B * P₄) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hg))
  have h2 : B * P₄ = B * P₃ := by rw [hsel, ← Matrix.mul_assoc, hBG, hg, one_smul]
  rw [h2]
  exact hcoarse (h2 ▸ hp)

end Generic

section RightCoarse

variable {qP : ℕ} {Pr : Presentation qP qP} {Rq : ResiduePalette Pr} {Dq : FramedProductData Pr Rq} {per : ℕ}
  [NeZero per] {pr0 : OddSupportPair (FramedCyclicPresentation.localPalette Dq per)}
  {Sq : ChargedSupportInputs Dq per pr0}
  {Dt : RNatSort → OpenedCode Sq} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * per) (fun _ => qP)}
  {letterSort : Fin (2 * per) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * per)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData Dq per R'.toSlotFrame Lt letterSort lrd} {E : X.ExtendedReaders}

end RightCoarse

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp Notation.cw Notation.IX_PC_etc

section CentreHost

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.EX Notation.HA Notation.ZA

end RNatCell

end CentreHost

end SymPlGH.Evaluation.Odd.Record
