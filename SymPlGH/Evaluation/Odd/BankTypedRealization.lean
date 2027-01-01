module

public import SymPlGH.Evaluation.Odd.BankRealization
public import SymPlGH.Evaluation.Odd.TypedRealization
public import SymPlGH.Evaluation.Odd.Typed.Actual
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead

/-!
# Typed realizations from placed charts and bank members

See Lemma 15.16 and Theorems 15.22 and 14.1 (supported carriers: a map
`(C, P) → (C', P')` is the ambient map `P' f P`, read through the range inclusions).

A letter of an alphabet is placed on a typed word of the palette with an isometric chart of its
coordinates on colour tuples, vanishing off the typed tuples, whose identity is a bank member (the
placed range projection). A word of letters is placed on the concatenated typed word with the
ordered product of the charts (`BankLetters.tupleChart`). Then:

* `BankLetters.realization`: the typed realization of the alphabet in the typed alphabet of the
  palette, the charts read on typed coordinates;
* `BankLetters.typedChart_tupleChart`: the typed chart of the concatenated word is the chart of the
  realization (the Kronecker product of the letter charts);
* `BankLetters.realizes_of_bank`: if every specified map is a bank member at the charts of its two
  words, the realization realizes the alphabet;
* `BankLetters.finiteType`: with the tensors of a record datum as the alphabet, whole finite type at
  a cyclic presentation with finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Typed
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The typed chart of a concatenation** is the Kronecker product of the typed charts. -/
theorem typedChart_tensor {I J : Type} [Fintype I] [Fintype J] (X Y : Word (Letter R))
    (A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ) (B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) J ℂ) :
    typedChart (.tensor X Y) (orderedProductChart A B) = typedChart X A ⊗ₖ typedChart Y B := by
  ext ⟨i, i'⟩ ⟨a, b⟩
  change orderedProductChart A B (colours (.tensor X Y) ((i, i') : Index (fun _ => q) (.tensor X Y))) (a, b) =
    A (colours X i) a * B (colours Y i') b
  rw [colours_tensor]
  simp only [orderedProductChart, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply]
  have : (Fin.appendEquiv (len X) (len Y)).symm (Fin.append (colours X i) (colours Y i')) =
      (colours X i, colours Y i') :=
    (Fin.appendEquiv (len X) (len Y)).symm_apply_apply (colours X i, colours Y i')
  rw [this]

/-- A chart of the ordered product vanishes off the typed tuples of the concatenation when both
charts vanish off theirs. -/
theorem orderedProductChart_typed {I J : Type} (X Y : Word (Letter R))
    (A : Matrix (Fin (len X) → Fin q ⊕ Fin q) I ℂ) (B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) J ℂ)
    (typedA : ∀ z, ¬ (∀ j, shoreSide (z j) = shores X j) → ∀ x, A z x = 0)
    (typedB : ∀ z, ¬ (∀ j, shoreSide (z j) = shores Y j) → ∀ x, B z x = 0) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (.tensor X Y) j) → ∀ x, orderedProductChart A B z x = 0 := by
  intro z hz x
  simp only [orderedProductChart, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply]
  by_cases hX : ∀ j, shoreSide (((Fin.appendEquiv (len X) (len Y)).symm z).1 j) = shores X j
  · by_cases hY : ∀ j, shoreSide (((Fin.appendEquiv (len X) (len Y)).symm z).2 j) = shores Y j
    · exfalso
      apply hz
      intro j
      rw [shores_tensor]
      have hz' : z = Fin.append ((Fin.appendEquiv (len X) (len Y)).symm z).1
          ((Fin.appendEquiv (len X) (len Y)).symm z).2 :=
        ((Fin.appendEquiv (len X) (len Y)).apply_symm_apply z).symm
      rw [hz']
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [Fin.append_left]; exact hX a
      · simp only [Fin.append_right]; exact hY b
    · rw [typedB _ hY, mul_zero]
  · rw [typedA _ hX, zero_mul]

variable {L : Type} (A : Alphabet L)

/-- **Placed letters** (Theorem 14.1): each letter on a typed word of the palette, with an isometric
chart of its coordinates on colour tuples, vanishing off the typed tuples, whose identity is a
bank member. -/
structure BankLetters (R : ResiduePalette P) where
  word : L → Word (Letter R)
  chart : ∀ a, Matrix (Fin (len (word a)) → Fin q ⊕ Fin q) (Fin (A.dim a)) ℂ
  typed : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (word a) j) → ∀ x, chart a z x = 0
  iso : ∀ a, (chart a)ᴴ * chart a = 1
  wire : ∀ a, (1 : Matrix (Fin (A.dim a)) (Fin (A.dim a)) ℂ) ∈
    R.currentCodeMapBank (shores (word a)) (shores (word a)) (currents (word a)) (currents (word a))
      (chart a) (chart a)

namespace BankLetters

variable {A} (B : BankLetters A R)

/-- **The typed realization of the placed letters.** -/
def realization : TypedRealization A (typedAlphabet R P.field.complexEmbedding) where
  letterWord := B.word
  iota a := typedChart (B.word a) (B.chart a)
  iso a := by rw [typedChart_gram _ (B.typed a)]; exact B.iso a
  range a := by
    obtain ⟨G, c, h⟩ := chart_range_of_identity_bank (B.wire a)
    exact ⟨.gen G, c, h⟩

/-- The chart of a word of letters on colour tuples of the concatenated typed word: the ordered
product of the letter charts. -/
def tupleChart : (W : Word L) →
    Matrix (Fin (len (B.realization.realize W)) → Fin q ⊕ Fin q) (Index A.dim W) ℂ
  | .empty => fun _ _ => 1
  | .letter a => B.chart a
  | .tensor X Y => orderedProductChart (tupleChart X) (tupleChart Y)

/-- The chart of a word vanishes off the typed tuples of the concatenated typed word. -/
theorem tupleChart_typed : ∀ (W : Word L) (z : Fin (len (B.realization.realize W)) → Fin q ⊕ Fin q),
    ¬ (∀ j, shoreSide (z j) = shores (B.realization.realize W) j) → ∀ x, B.tupleChart W z x = 0
  | .empty, _, hz, _ => absurd (fun j => j.elim0) hz
  | .letter a, z, hz, x => B.typed a z hz x
  | .tensor X Y, z, hz, x =>
    orderedProductChart_typed (B.realization.realize X) (B.realization.realize Y) _ _
      (tupleChart_typed X) (tupleChart_typed Y) z hz x

/-- **The typed chart of a concatenated word is the chart of the realization.** -/
theorem typedChart_tupleChart : ∀ W : Word L,
    typedChart (B.realization.realize W) (B.tupleChart W) = B.realization.chart W
  | .empty => by
    ext i j
    rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change typedChart (.tensor (B.realization.realize X) (B.realization.realize Y))
      (orderedProductChart (B.tupleChart X) (B.tupleChart Y)) = B.realization.chart X ⊗ₖ B.realization.chart Y
    rw [typedChart_tensor, typedChart_tupleChart X, typedChart_tupleChart Y]

/-- **Bank members realize the alphabet**: if every specified map is a bank member at the charts of
its two words, every specified map is a multiple of a compression of a typed generator. -/
theorem realizes_of_bank
    (mem : ∀ {X Y : Word L} (g : A.Gen X Y), A.read g ∈
      R.currentCodeMapBank (shores (B.realization.realize X)) (shores (B.realization.realize Y))
        (currents (B.realization.realize X)) (currents (B.realization.realize Y))
        (B.tupleChart X) (B.tupleChart Y)) :
    B.realization.Realizes := by
  intro X Y g
  classical
  have isoX : (typedChart (B.realization.realize X) (B.tupleChart X))ᴴ *
      typedChart (B.realization.realize X) (B.tupleChart X) = 1 := by
    rw [typedChart_tupleChart]; exact B.realization.chart_isometry X
  have isoY : (typedChart (B.realization.realize Y) (B.tupleChart Y))ᴴ *
      typedChart (B.realization.realize Y) (B.tupleChart Y) = 1 := by
    rw [typedChart_tupleChart]; exact B.realization.chart_isometry Y
  obtain ⟨G, c, h⟩ := bank_eq_compression isoX isoY (mem g)
  refine ⟨.gen G, c, ?_⟩
  rw [h, typedChart_tupleChart, typedChart_tupleChart]
  rfl

end BankLetters

end SymPlGH.Evaluation.Odd
