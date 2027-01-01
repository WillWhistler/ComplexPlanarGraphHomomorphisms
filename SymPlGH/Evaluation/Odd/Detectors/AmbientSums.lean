module

public import SymPlGH.Evaluation.Odd.Detectors.Bridge
public import SymPlGH.Decision.Spaces.Pair.EnvelopeSums

/-!
# Orthogonal sums of the ambient, natural for every detector (Section 44)

Section 44 (sums and ranges are formal): every finite family of objects of the ambient of
the detectors has an orthogonal sum whose inclusions are natural for every detector carried by a word. In the
matrix envelope the sum of `A 0, …, A (n−1)` is the concatenation of their summands (`ambientSumObj`); its
inclusions are the identity blocks at the concatenated addresses (`ambientSumIncl`), and the passage of a detector
acts blockwise, so the inclusions are natural (`ambient_sums`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- The concatenation of finitely many objects of the ambient (`Envelope.envSumObj`). -/
abbrev ambientSumObj {n : ℕ} (A : Fin n → D.Ambient) : D.Ambient := Envelope.envSumObj A

/-- The inclusion of a summand: identity blocks at the concatenated addresses (`Envelope.envSumIncl`). -/
abbrev ambientSumIncl {n : ℕ} (A : Fin n → D.Ambient) (j : Fin n) : A j ⟶ ambientSumObj A :=
  Envelope.envSumIncl A j

/-- **Orthogonal sums of the ambient** (Section 44), the orthogonal sums of the matrix envelope. -/
abbrev ambientSumDecomp {n : ℕ} (A : Fin n → D.Ambient) : OrthDecomp D.ambientDagger (ambientSumObj A) n A :=
  Envelope.envSumDecomp (d := Words.monoidalDagger D) A

/-- The inclusions of the sums satisfy the naturality equation for every detector carried by a word. -/
theorem ambientSumIncl_natural {n : ℕ} (A : Fin n → D.Ambient) (j : Fin n) {w : D.Words}
    (q : LetterPassages D (D.wordRead w)) : (detectorPassage q).Natural (ambientSumIncl A j) := by
  apply detector_natural_of_entries
  intro i k
  unfold ambientSumIncl Envelope.envSumIncl
  split_ifs with h
  · subst h; simpa using DetectorPassage.natural_id (X := wordDetector q) _
  · exact DetectorPassage.natural_zero

/-- **Sums and ranges are formal** (Section 44): the decision side's `sums` obligation for
detectors carried by words. -/
theorem ambient_sums {Ξ : Type} (w : Ξ → D.Words) (p : ∀ x, LetterPassages D (D.wordRead (w x)))
    (n : ℕ) (A : Fin n → D.Ambient) :
    ∃ (X : D.Ambient) (O : OrthDecomp D.ambientDagger X n A),
      ∀ j x, (detectorPassage (p x)).Natural (O.ι j) :=
  ⟨ambientSumObj A, ambientSumDecomp A, fun j x => ambientSumIncl_natural A j (p x)⟩

end SymPlGH.Evaluation.Odd.Detectors
