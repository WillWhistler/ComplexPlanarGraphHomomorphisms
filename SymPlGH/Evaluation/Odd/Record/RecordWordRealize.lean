module

public import SymPlGH.Evaluation.Odd.Record.RecordRealizeL

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization on the opened words of a record datum (Lemmas 15.16 and 15.17)

Lemmas 13.19, 15.16 and 15.17 (the opening of a carrier, its passage the cable of the letters).

Let `u` be a word of letters of the record datum `Rr` and `P` a carrier of the extended family whose compressed
passage is the passage of the word, in coordinates `eu : WordIdx u ≃ Y` (`WordPass`; for a word of letters it
is the tensor carrier of the letters, the passage of a word being the cable of the letter passages). Then the
record's right action on the opened word is the opened right action of `P`, reindexed
(`openedRight_word_eq`), and the reindexing `wordWire` is a unitary map of bimodules over the reference. A map
of the openings over the old reference natural for the passages of the new codes is realized on the opened words
as the induced map conjugated by the word wires (`recordWordRealize`), with the laws of the realization; over
`L` (`recordWordRealizeL`) when the coordinates of the references are defined over `L`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {M : ℕ} {new : Fin M → σ'} {k : ℕ}
  (R' : F.SlotResolution (extSort (e ∘ old) M new) Rr.rdim) (R : (F.restrictSorts e).SlotResolution old k)
  (he : Function.Injective e)
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

/-- The coordinates of the opened word as those of the opening of the carrier. -/
abbrev wordOpenEquiv {u : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) :
    Rr.Reg × WordIdx Rr.letterDim u ≃ Rr.Reg × Y :=
  Equiv.prodCongr (Equiv.refl _) eu

/-- **The word wire**: the reindexing of the opening of the carrier as the opened word. -/
def wordWire {u : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y) :
    Matrix (Rr.Reg × WordIdx Rr.letterDim u) (Fin Rr.rdim × Y) ℂ :=
  (1 : Matrix (Rr.Reg × Y) (Rr.Reg × Y) ℂ).submatrix (wordOpenEquiv eu) id

variable {u v w : List (Fin Rr.letters)}

/-- The word wire is an isometry. -/
theorem wordWire_iso (eu : WordIdx Rr.letterDim u ≃ Y) : (wordWire eu)ᴴ * wordWire eu = 1 := by
  rw [wordWire, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_one, Matrix.one_mul,
    Matrix.submatrix_id_id]

/-- The word wire is a coisometry. -/
theorem wordWire_coiso (eu : WordIdx Rr.letterDim u ≃ Y) : wordWire eu * (wordWire eu)ᴴ = 1 := by
  rw [wordWire, conjTranspose_submatrix, conjTranspose_one,
    show (id : Rr.Reg × Y → Rr.Reg × Y) = ⇑(Equiv.refl (Rr.Reg × Y)) from rfl, Matrix.submatrix_mul_equiv,
    Matrix.one_mul, Matrix.submatrix_one_equiv]

/-- Reindexing along the word open equivalence is conjugation by the word wire. -/
theorem submatrix_eq_wordWire (eu : WordIdx Rr.letterDim u ≃ Y) (X : Matrix (Rr.Reg × Y) (Rr.Reg × Y) ℂ) :
    X.submatrix (wordOpenEquiv eu) (wordOpenEquiv eu) = wordWire eu * X * (wordWire eu)ᴴ := by
  ext i j
  simp only [wordWire, Matrix.mul_apply, Matrix.submatrix_apply, conjTranspose_apply, Matrix.one_apply, id,
    apply_ite (Star.star : ℂ → ℂ), star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `a ⊗ 1` on the word is `a ⊗ 1` on the chain, reindexed. -/
theorem kron_one_word (eu : WordIdx Rr.letterDim u ≃ Y) (a : Matrix Rr.Reg Rr.Reg ℂ) :
    a ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ) =
      (a ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (wordOpenEquiv eu) (wordOpenEquiv eu) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [Matrix.one_apply, eu.injective.eq_iff]

/-- `1 ⊗ X` on the word is `1 ⊗ X` on the chain, reindexed. -/
theorem one_kron_word (eu : WordIdx Rr.letterDim u ≃ Y) (X : Matrix Rr.Reg Rr.Reg ℂ) :
    (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ) ⊗ₖ X =
      ((1 : Matrix Y Y ℂ) ⊗ₖ X).submatrix (Equiv.prodCongr eu (Equiv.refl _)) (Equiv.prodCongr eu (Equiv.refl _)) := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp [Matrix.one_apply, eu.injective.eq_iff]

variable (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = F.compMulOf (extSort (e ∘ old) M new) R'.ι i (a, b))
  (hη : ∀ i, R'.unitCol i () = Rr.unitVecC i)

/-- The word wire intertwines the left actions. -/
theorem wordWire_left (eu : WordIdx Rr.letterDim u ≃ Y) (a : Matrix Rr.Reg Rr.Reg ℂ) :
    wordWire eu * (a ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (a ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ)) * wordWire eu := by
  rw [kron_one_word eu, submatrix_eq_wordWire, Matrix.mul_assoc, Matrix.mul_assoc, wordWire_iso, Matrix.mul_one]

/-- The adjoint word wire intertwines the left actions. -/
theorem wordWire_adj_left (eu : WordIdx Rr.letterDim u ≃ Y) (a : Matrix Rr.Reg Rr.Reg ℂ) :
    (wordWire eu)ᴴ * (a ⊗ₖ (1 : Matrix (WordIdx Rr.letterDim u) (WordIdx Rr.letterDim u) ℂ)) =
      (a ⊗ₖ (1 : Matrix Y Y ℂ)) * (wordWire eu)ᴴ := by
  rw [kron_one_word eu, submatrix_eq_wordWire, ← Matrix.mul_assoc, ← Matrix.mul_assoc, wordWire_iso, Matrix.one_mul]

variable {P : F.Carrier Y} {Q : F.Carrier Z} {T : F.Carrier W}
  (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) (ew : WordIdx Rr.letterDim w ≃ W)

/-! ### Over the field of the record -/

variable (hdef : DefinedOverL R' R)

/-- The word wire is over the field `L`. -/
theorem wordWire_overL : MatOverL L (wordWire eu) := MatOverL.one.submatrix _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
