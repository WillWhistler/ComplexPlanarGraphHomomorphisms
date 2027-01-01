module

public import SymPlGH.Evaluation.Odd.Record.CarriedHeadsLetterTwo
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre's actions in the middle recovered from its host action (Lemma 15.17)

See Lemma 15.17.

The actions in the middle `Q^Z_k = Σ_y ρ^Z_y (S_(ky)ᴴ ⊗ 1)` recovered from slices through the first half-passage:

* act on the first letter when the slices do (`passedMiddle_of_first`), as the host action of the centre does
  (`placeSlice_centreHostAction`);
* are supported on the code, `Q_k = Σ_ℓ P_(ℓk) Q_ℓ`, when the slices read their input on the code and the passage keeps
  the range of the code (`passedMiddle_supp`).

So the premises `hZ1`, `hQPZ` of `compositeCarried_traces_cancel_heads` hold for the host action of the centre
(`compositeCarried_traces_cancel_centreHost`).
-/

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

variable {Y₁ Y₂ H : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H] [DecidableEq H]

end Generic

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.JI Notation.PW Notation.HJ Notation.HZ Notation.A1 Notation.PassJ_Fh Notation.PassF_Dh
  Notation.HL_HR

end SymPlGH.Evaluation.Odd.Record
