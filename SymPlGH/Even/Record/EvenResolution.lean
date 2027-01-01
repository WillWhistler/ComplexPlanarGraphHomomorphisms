module

public import SymPlGH.Even.Record.EvenReaders
public import SymPlGH.Even.Record.ResolvedDatum
public import SymPlGH.Even.Record.ResolvedCopy

/-!
# The even record datum on a slot resolution of its code family

See Section 13. The even record datum
(`evenComplexData`) is read on coordinates `ι` of the regular range of the frame of its code
family, with a slot action. Taking both from a slot resolution `R : F.SlotResolution sort k`
(Lemma 13.27 for a code family) discharges the hypotheses of the datum on the coordinates and the slot
action:

* the orthonormality of `ι` (`R.iso`), the commutation of every carrier cable with the regular
  range (`R.comm`), the products in the range (`R.mulIn`), and rule 2 at every passage
  (`R.passage_slotAction`) give the four passage laws and the passage of the slot action;
* the laws of the slot action and the resolution `π_g = m (I ⊗ α_g)` are fields of `R`;
* the laws of the frame algebra (associativity, units, special, Frobenius) hold because the regular
  range is special dagger Frobenius (`SlotResolution.specialDaggerFrobenius`).

`EvenRecordInputs.withResolution` sets the slot counts and the slot action of the inputs from `R`; the
datum is then the record datum on the resolved frame of `R` (`evenComplexData_withResolution`), and its frame and
passage laws are those of the resolved frame (`frameAlgebraLaws_of_resolution`, `evenComplexData_laws_of_resolution`
from `ResolvedFrame.frameAlgebraLaws` and `resolvedData_laws`).
The theorems `evenComplexData_laws_of_resolution`, `exists_evenRecordDatum_of_resolution` and
`evenLaws_of_slots_of_resolution` are the corresponding theorems of the even datum with these
hypotheses discharged; the remaining hypotheses are the reader laws (`ReaderLaws`; for the opened
slot readers: centrality, self-adjointness and transport of the slot images by the slot action) and
the laws of the cups, caps, root and reading (`EvenTableLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (Λ : EvenLetterFamily F)
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The inputs of the even datum with the slot action of a slot resolution**: the slot counts of
the frame and the compressed slot action `α` of `R`, with the given readers. -/
def EvenRecordInputs.withResolution (I : EvenRecordInputs F Λ k)
    (reader : (x : Fin Λ.letters) → Fin (F.slotCount sort (I.letterSort x)) →
      Matrix (Fin k × Fin (Λ.dim x)) (Fin k × Fin (Λ.dim x)) ℂ) : EvenRecordInputs F Λ k :=
  { I with slots := F.slotCount sort, slotAction := R.α, reader := reader }

/-- **The even inputs as inputs of the datum on a resolved frame**, with the given readers at the slots of the frame
on `sort`. -/
def EvenRecordInputs.toResolved {N : ℕ} (sort' : Fin N → σ) (I : EvenRecordInputs F Λ k)
    (reader : (x : Fin Λ.letters) → Fin (F.slotCount sort' (I.letterSort x)) →
      Matrix (Fin k × Fin (Λ.dim x)) (Fin k × Fin (Λ.dim x)) ℂ) :
    ResolvedRecordInputs (F.slotCount sort') k Λ.letters Λ.dim Λ.dual where
  letterSort := I.letterSort
  reader := reader
  coupons := I.coupons
  couponIn := I.couponIn
  couponOut := I.couponOut
  coupon := I.coupon
  cup := I.cup
  cap := I.cap
  root := I.root
  reading := I.reading

/-- **The laws of the even record datum on a slot resolution** (Sections 13 and 14): the laws of the datum on
its resolved frame (`resolvedData_laws`), the reader and table laws as stated. -/
theorem evenComplexData_laws_of_resolution (I : EvenRecordInputs F Λ k)
    (reader : (x : Fin Λ.letters) → Fin (F.slotCount sort (I.letterSort x)) →
      Matrix (Fin k × Fin (Λ.dim x)) (Fin k × Fin (Λ.dim x)) ℂ)
    (readers : ReaderLaws (evenComplexData Λ sort R.ι (I.withResolution Λ R reader)))
    (table : EvenTableLaws (evenComplexData Λ sort R.ι (I.withResolution Λ R reader))) :
    (evenComplexData Λ sort R.ι (I.withResolution Λ R reader)).Laws :=
  resolvedData_laws R.resolvedFrame (Λ.resolvedLetters R) (I.toResolved Λ sort reader) readers table

end SymPlGH.Even.Record
