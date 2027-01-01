module

public import SymPlGH.Evaluation.Odd.Record.CarriedCancelJ
public import SymPlGH.Evaluation.Odd.Record.PairOldMate
public import SymPlGH.Evaluation.Odd.Record.HalfScalarSlide
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The carried joint traces of the composite pieces at a cell by cancelling the first passages (Lemma 15.17)

Section 15 and Lemma 15.17.

The carried fibres of the centre and of the comparison code through the pair cancel their first half-passages
(`openedNewCodes_carried_cancel`; the centre's actions in the middle are recovered from its slices, `passedMiddle`).
The product `F` of the two carried old head fibres is the conjugate joint head block `D` of the copied points on the
second letter; the row form of each code at the copied pair, `D Σ_k P_(ℓk) S_(kh) = T_(ℓh) D` (the body of
`RNatCell.HeadCutRowTransportsJ`), conjugates to the head row law of the carried fibres (`carriedRow_of_rowForm`).
With the centre's middle actions on the first letter, the carried joint trace of the four factors is
`Σ_(ℓ,k) conj(T^Z_(ℓz)) conj(T^J_(kh)) tr(F Q^Zᴴ_ℓ Q^Jᴴ_k)` (`compositeCarried_traces_cancel_row`): the premise `hjC` of
`RNatCell.composite_rightMet_of_carried` with these weights over `d_B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

section Generic

variable {A B H : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype H]

/-- A matrix on the second letter of a pair word. -/
abbrev onLetterTwo (X : Matrix B B ℂ) : Matrix (A × (B × Unit)) (A × (B × Unit)) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix Unit Unit ℂ))

/-- Acting on the second letter is multiplicative. -/
theorem onLetterTwo_mul (X Y : Matrix B B ℂ) : onLetterTwo (A := A) X * onLetterTwo Y = onLetterTwo (X * Y) := by
  unfold onLetterTwo
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end Generic

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.JI Notation.PW Notation.HJ Notation.HZ Notation.A1 Notation.PassJ_Fh Notation.PassF_Dh
  Notation.HL_HR

end SymPlGH.Evaluation.Odd.Record
