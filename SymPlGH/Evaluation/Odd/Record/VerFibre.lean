module

public import SymPlGH.Evaluation.Odd.Record.VerSetup
public import SymPlGH.Decision.Spaces.Pair.UnitParity

/-!
# The unitary super fibre of the verification category

Theorem 13.32 (a faithful symmetric *-functor omega into super
Hilbert spaces, positive partial traces in omega being ordinary partial traces), Lemma 15.17 (the simple components
of the endomorphisms of the unit in the linear verification category carry this graded fibre functor; it suffices to
take the family on the words in the fixed neutral letters and their duals with all the indicated arrows, then sums
and ranges).

The ranges of the words of the verification category (`VWord.Ranges`: self-adjoint idempotents of central
words) form a symmetric, right rigid, idempotent complete, positive monoidal dagger category with simple
unit (`Pair.PairSetup.setting`, `Pair.PairSetup.rigid`, `daggerKaroubi_isIdempotentComplete`). The unit of every
letter is central, and it vanishes only when the letter is a zero object, by the snake equation
(`VWord.letter_zero_of_unit`). So every range is a retract of a single tensor power of the product of the nonzero
letters, and the unitary super fibre of the ranges of central words with units applies
(`VWord.exists_unitarySuperFibre`, from `Pair.PairSetup.exists_unitarySuperFibre_of_units`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} (H : CrossingLaws D)

/-- **The ranges of the verification category**: self-adjoint idempotents of words of letters. -/
abbrev Ranges := CentralRanges (centralLetters H)

/-- The dagger of the ranges. -/
abbrev rangesDagger : SymPlGH.MonoidalDagger (Ranges H) := DaggerKaroubi.monoidalDagger (centralDagger _)

/-- The range of the identity of a word. -/
def wordObj (U : Word (Fin D.G.pieces)) : Ranges H := wordRange (centralLetters H) U

/-- A central map of words from a map of the verification category. -/
def cmap {U W : Word (Fin D.G.pieces)}
    (f : real (fun a : Fin D.G.pieces => letter (D := D) a) U ⟶ real (fun a => letter a) W) :
    (⟨U⟩ : CentralWords (centralLetters H)) ⟶ ⟨W⟩ :=
  (listRealization D).cmap (centralLetters H) f

variable (S : LetterSnakes D) (he : D.e ≠ 0)
  (hscal : ∀ d : VDiag D.G [] [], ∃ c : L.K, d.phys laws D.e = c • ocut R D.e (projWord laws D.G.proj []))

include S in
/-- A letter whose unit vanishes is a zero object (the snake equation). -/
theorem letter_zero_of_unit (b : Fin D.G.pieces) (h : (ofDiag (.unit b) : (⟨[]⟩ : VWord laws D) ⟶ ⟨[b]⟩) = 0) :
    𝟙 (letter (D := D) b) = 0 := by
  have hc : coev (D := D) b = 0 := by
    apply hom_ext
    change D.rd (.comp (.adj (.mul b)) (.unit b)) = 0
    rw [VComponent.rd_comp]
    have : D.rd (.unit b) = 0 := congrArg hom h
    rw [this, Limits.zero_comp]
  have z := S.zag b
  rw [hc, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at z
  have := congrArg (fun k => (λ_ (letter (D := D) b)).inv ≫ k ≫ (ρ_ (letter (D := D) b)).hom) z
  simpa using this.symm

include S he hscal in
/-- **The unitary super fibre of the verification category** (Theorem 13.32 and Lemma 15.17):
a faithful unitary symmetric functor of the ranges into super Hilbert spaces with ordinary positive
bends. -/
theorem exists_unitarySuperFibre : Nonempty (UnitarySuperFibre (Ranges H) (rangesDagger H)) :=
  (pairSetup H S he hscal).exists_unitarySuperFibre_of_units (fun b => ofDiag (.unit b))
    (fun b => isCentral_all H (U := .empty) (W := .letter b) (ofDiag (.unit b))) (letter_zero_of_unit S)

end VWord

end SymPlGH.Evaluation.Odd.Record
