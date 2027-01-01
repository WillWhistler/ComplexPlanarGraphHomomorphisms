module

public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Evaluation.Odd.Record.Member.MemberBank

/-!
# Alphabets whose generators are zero or bank members

See Sections 13, 15 and 14. A generator whose matrix is
zero is not a nonzero multiple of a bank member, but a diagram containing it reads zero. So if every generator of an
alphabet placed on bank letters is zero or a bank member at the charts of its words, the readings of the diagrams lie
on finitely many rays as soon as the typed actual class of the palette has finite type
(`BankLetters.rays_finite_of_bank_or_zero`): every reading is zero or the reading of a diagram of the nonzero
generators (`read_zero_or_nonzeroAlphabet`), and the nonzero generators are bank members.

* `nonzeroAlphabet`, `read_zero_or_nonzeroAlphabet`, `BankLetters.nonzero`,
  `BankLetters.rays_finite_of_bank_or_zero`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {L : Type} (A : Alphabet L)

/-- The alphabet of the nonzero generators. -/
def nonzeroAlphabet : Alphabet L where
  dim := A.dim
  Gen X Y := {g : A.Gen X Y // A.read g ≠ 0}
  read g := A.read g.1

/-- **The reading of a diagram is zero or the reading of a diagram of nonzero generators.** -/
theorem read_zero_or_nonzeroAlphabet : ∀ {X Y : Word L} (D : Diagram A.Gen X Y),
    A.read' D = 0 ∨ ∃ D' : Diagram (nonzeroAlphabet A).Gen X Y, (nonzeroAlphabet A).read' D' = A.read' D
  | _, _, .gen g => by
    by_cases h : A.read g = 0
    · exact Or.inl h
    · exact Or.inr ⟨.gen ⟨g, h⟩, rfl⟩
  | _, _, .id X => Or.inr ⟨.id X, rfl⟩
  | _, _, .assoc X Y Z => Or.inr ⟨.assoc X Y Z, rfl⟩
  | _, _, .unitL X => Or.inr ⟨.unitL X, rfl⟩
  | _, _, .unitR X => Or.inr ⟨.unitR X, rfl⟩
  | _, _, .comp g h => by
    rcases read_zero_or_nonzeroAlphabet g with hg | ⟨g', hg'⟩
    · left
      change A.read' h * A.read' g = 0
      rw [hg, Matrix.mul_zero]
    rcases read_zero_or_nonzeroAlphabet h with hh | ⟨h', hh'⟩
    · left
      change A.read' h * A.read' g = 0
      rw [hh, Matrix.zero_mul]
    · right
      refine ⟨.comp g' h', ?_⟩
      change (nonzeroAlphabet A).read' h' * (nonzeroAlphabet A).read' g' = _
      rw [hg', hh']
      rfl
  | _, _, .tensor g h => by
    rcases read_zero_or_nonzeroAlphabet g with hg | ⟨g', hg'⟩
    · left
      change A.read' g ⊗ₖ A.read' h = 0
      rw [hg, Matrix.zero_kronecker]
    rcases read_zero_or_nonzeroAlphabet h with hh | ⟨h', hh'⟩
    · left
      change A.read' g ⊗ₖ A.read' h = 0
      rw [hh, Matrix.kronecker_zero]
    · right
      refine ⟨.tensor g' h', ?_⟩
      change (nonzeroAlphabet A).read' g' ⊗ₖ (nonzeroAlphabet A).read' h' = _
      rw [hg', hh']
      rfl
  | _, _, .adjoint g => by
    rcases read_zero_or_nonzeroAlphabet g with hg | ⟨g', hg'⟩
    · left
      change (A.read' g)ᴴ = 0
      rw [hg, Matrix.conjTranspose_zero]
    · right
      refine ⟨.adjoint g', ?_⟩
      change ((nonzeroAlphabet A).read' g')ᴴ = _
      rw [hg']
      rfl

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {A}

namespace BankLetters

/-- The placement of the nonzero generators: the same letters on the same charts. -/
def nonzero (B : BankLetters A R) : BankLetters (nonzeroAlphabet A) R where
  word := B.word
  chart := B.chart
  typed := B.typed
  iso := B.iso
  wire := B.wire

/-- The alphabet with nonzero generators realizes every word as the original alphabet does. -/
theorem nonzero_realize (B : BankLetters A R) :
    ∀ X : Word L, B.nonzero.realization.realize X = B.realization.realize X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change Word.tensor _ _ = Word.tensor _ _
    rw [nonzero_realize B X, nonzero_realize B Y]

/-- The alphabet with nonzero generators has the same tuple chart as the original alphabet on every
word. -/
theorem nonzero_tupleChart (B : BankLetters A R) :
    ∀ X : Word L, HEq (B.nonzero.tupleChart X) (B.tupleChart X)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => orderedProductChart_heq (congrArg len (nonzero_realize B X))
      (congrArg len (nonzero_realize B Y)) (nonzero_tupleChart B X) (nonzero_tupleChart B Y)

/-- **Finite type of an alphabet whose generators are zero or bank members** (Sections 13, 15 and 14). -/
theorem rays_finite_of_bank_or_zero (B : BankLetters A R)
    (mem : ∀ {X Y : Word L} (g : A.Gen X Y), A.read g = 0 ∨ A.read g ∈
      R.currentCodeMapBank (shores (B.realization.realize X)) (shores (B.realization.realize Y))
        (currents (B.realization.realize X)) (currents (B.realization.realize Y))
        (B.tupleChart X) (B.tupleChart Y))
    (typedFT : ∀ X Y : Word (Letter R), (actualRays P.field.complexEmbedding X Y).Finite)
    (X Y : Word L) :
    (projectiveRay ℂ '' Set.range (A.read' : Diagram A.Gen X Y → _)).Finite := by
  have fin' : (projectiveRay ℂ '' Set.range ((nonzeroAlphabet A).read' : Diagram (nonzeroAlphabet A).Gen X Y → _)).Finite :=
    B.nonzero.realization.rays_finite
      (B.nonzero.realizes_of_bank (fun {X Y} g => by
        rcases mem g.1 with h0 | h
        · exact absurd h0 g.2
        · exact bank_congr_words (nonzero_realize B X).symm (nonzero_realize B Y).symm
            (nonzero_tupleChart B X).symm (nonzero_tupleChart B Y).symm h)) (typedFT _ _)
  refine (fin'.insert ⊥).subset ?_
  rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
  rcases read_zero_or_nonzeroAlphabet A D with h0 | ⟨D', hD'⟩
  · rw [h0, projectiveRay_zero]
    exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, ⟨D', rfl⟩, congrArg _ hD'⟩

end BankLetters

end SymPlGH.Evaluation.Odd
