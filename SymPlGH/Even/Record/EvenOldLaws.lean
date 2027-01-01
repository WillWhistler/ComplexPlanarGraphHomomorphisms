module

public import SymPlGH.Even.Record.EvenOldTable
public import SymPlGH.Even.Record.OpenedActionReader
public import SymPlGH.Even.Record.ResolvedLaws
public import SymPlGH.Evaluation.Odd.Record.ComplexRootReading
public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotent
public import SymPlGH.Even.Record.EvenReading

/-!
# The laws of the even record datum on the old letters

Sections 14, 13 and 15.

The even record datum on the old letters (`EvenLetterFamily.ofOld`) carries on each letter the opened
readers of a natural action of the code of its sort (`EvenRecordInputs.withActionReaders`: the
balanced action of `D_R` on the carrier letters, the actions of the label codes on the currents and on
the physical rails). With the genuine cups and caps of the letters, and the root and reading at a
minimal central idempotent `e` of the regular range (`root := e`, reading the row of `χ_e ∘ E`), it
satisfies all the laws of the record datum (`evenLaws_old_of_actionReaders`) when the carriers of the
dual letters are the mates and the opened readers are maps of right modules. With `e` taken from the
existence of a minimal central idempotent the root and reading need no hypothesis
(`exists_evenLaws_old`). These are the laws of the record datum on the resolved frame of the slot resolution
(`resolvedReferenceLaws`, `resolvedLaws_of_readers`, `exists_resolvedLaws`), at its points
(`SlotResolution.sortPoints`) and the projections of the readers (`CodeFamily.Reader.resolved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters) (hdim : ∀ a, oldDim (dual a) = oldDim a)

/-- The inputs with the root `e`. -/
abbrev EvenRecordInputs.withRoot {Λ : EvenLetterFamily F} (I : EvenRecordInputs F Λ k) (e : Fin k → ℂ) :
    EvenRecordInputs F Λ k :=
  { I with root := e }

/-- The reference and passage laws of the even datum on the old letters, for any readers: those of the datum on the
resolved frame of `R` (`resolvedReferenceLaws`). -/
theorem old_reference_laws (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (reader : (x : Fin letters) → Fin (F.slotCount sort (I.letterSort x)) →
      Matrix (Fin k × Fin (oldDim x)) (Fin k × Fin (oldDim x)) ℂ) :
    (evenComplexData (EvenLetterFamily.ofOld letters oldDim carrier dual) sort R.ι
      (I.withResolution _ R reader)).ReferenceLaws :=
  resolvedReferenceLaws R.resolvedFrame ((EvenLetterFamily.ofOld letters oldDim carrier dual).resolvedLetters R)
    (I.toResolved _ sort reader)

/-- **The right linearity of the opened readers of the actions** on the old letters: each reader is a
map of right modules for the right action of the regular range through the passage (Lemma 13.23). -/
def ActionReadersRight (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a)) : Prop :=
  ∀ a i, (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i *
      (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a =
    (evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).rightAct a *
      ((evenComplexData _ sort R.ι (I.withActionReaders R letters oldDim carrier dual rd)).reader a i ⊗ₖ 1)

end SymPlGH.Even.Record
