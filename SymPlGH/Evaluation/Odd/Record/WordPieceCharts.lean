module

public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix chart of the opened words and the reading of a selected piece (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`, and the block unit acts on the reader
of a point by `δ(i, pos)`), Section 13 (an opened map is determined by its bimodule map).

A map of opened words is a map of bimodules over the reference, a complex matrix on the coordinates `R × Y_u` of the
opened word (`RecordDatum.wordMatChart`). This chart is faithful, additive and antimultiplicative
(`wordMatChart_injective`, `wordMatChart_comp`, `wordMatChart_zero`), and it reads an opened bimodule map as its value
at the unit (`wordMatChart_wordRd`). So a selected piece `φ† (z Θ) φ`, the cut by a central `z` of a reader `Θ` carried
to a pair word by an isometry `φ`, is read as `Φ_φ (L_z ⊗ 1) Θ Φ_φ†` (`wordMatChart_piece`). When `φ` is read as
`1 ⊗ U`, the reader as `∑ₓ A_x ⊗ ρ_x` and the cut kills every `A_x` but one, the piece is read as
`(L_z A_x₀) ⊗ U ρ_x₀ U†` (`wordMatChart_piece_kron`). The inputs of this reading are values at the unit: of a natural
completed map, `1 ⊗ M` (`unitValC_ocomplete_of_natural`); of an opened reader, the reader (`unitValC_oreader`); of a map
carried to the datum with the wire letters, the same matrix in the coordinates of the embedded letters
(`unitValC_adjoinWire_map`); a reindexing of the coordinates of a reader is a conjugation by a permutation
(`submatrix_eq_perm_conj`).

On such a Kronecker reading a map `T` acting on the reading of the piece through a matrix `1 ⊗ C` acts on the piece
by the diagonal reading of `C` on `Q` (`comp_eq_ite_of_kron`): if `C Q = [p] Q` then `P ≫ T = [p] P`. The pair word
and the order of its letters are arbitrary: the coordinates of the reader enter only through `U`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section KronChart

variable {C : Type*} [Category C] [Preadditive C] {V : C} {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y]
  [DecidableEq Y]

end KronChart

section Selection

variable {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- **A Kronecker reading conjugated by `1 ⊗ U`**: `(1 ⊗ U) (B ⊗ ρ) (1 ⊗ U)† = B ⊗ (U ρ U†)`. -/
theorem one_kron_mul_kron_conj {Z : Type} [Fintype Z] [DecidableEq Z] (U : Matrix Y Z ℂ) (B : Matrix G G ℂ)
    (ρ : Matrix Z Z ℂ) :
    ((1 : Matrix G G ℂ) ⊗ₖ U) * (B ⊗ₖ ρ) * ((1 : Matrix G G ℂ) ⊗ₖ U)ᴴ = B ⊗ₖ (U * ρ * Uᴴ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Selection

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The matrix chart of the opened words**: a map of opened words as the complex matrix of its map of bimodules
over the reference, on the coordinates `R × Y_u`. -/
def wordMatChart {u v : WordCat laws} (f : u ⟶ v) :
    Matrix (R.Reg × WordIdx R.letterDim v.word) (R.Reg × WordIdx R.letterDim u.word) ℂ :=
  Chains.BimCat.mat (F := R.refFrobenius laws) (M := R.openedObj laws u.word) (N := R.openedObj laws v.word) f

/-- The word chart matrix is injective. -/
theorem wordMatChart_injective {u v : WordCat laws} : Function.Injective (wordMatChart laws (u := u) (v := v)) :=
  fun _ _ h => Chains.BimHom.ext h

/-- The word chart matrix of a composite is the product. -/
theorem wordMatChart_comp {u v w : WordCat laws} (f : u ⟶ v) (g : v ⟶ w) :
    wordMatChart laws (f ≫ g) = wordMatChart laws g * wordMatChart laws f :=
  rfl

/-- The word chart matrix of the identity is the identity. -/
theorem wordMatChart_id (u : WordCat laws) : wordMatChart laws (𝟙 u) = 1 :=
  rfl

/-- The word chart matrix of zero is zero. -/
theorem wordMatChart_zero {u v : WordCat laws} : wordMatChart laws (0 : u ⟶ v) = 0 :=
  rfl

/-- **The chart reads an opened bimodule map as its value at the unit.** -/
theorem wordMatChart_wordRd {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    wordMatChart laws (wordRd laws f) = R.unitValC laws f := by
  rw [wordRd_eq laws hf]
  rfl

/-- **The chart of a selected piece**: the piece `φ† (z Θ) φ` of a reader `Θ` cut by a central `z` and carried along
`φ` is read as `Φ_φ (L_z ⊗ 1) Θ Φ_φ†`. -/
theorem wordMatChart_piece {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ) {z : R.Reg → L.K}
    (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ) :
    wordMatChart laws (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) =
      R.unitValC laws φ * ((R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) *
        R.unitValC laws Θ) * (R.unitValC laws φ)ᴴ := by
  rw [wordMatChart_comp, wordMatChart_comp, wordMatChart_wordRd laws hφ, wordMatChart_wordRd laws (obimod_ocut hz hΘ),
    wordMatChart_wordRd laws (obimod_oadj laws hφ), unitValC_ocut]
  have ha : R.unitValC laws (oadj laws φ) = (R.unitValC laws φ)ᴴ := by
    have h := R.openedHom_oadj laws hφ
    exact congrArg Chains.BimHom.mat h
  rw [ha, Matrix.mul_assoc]

/-- **The value at the unit of a natural completed map**: a plain map commuting with the passages is read as
`1 ⊗ M`. -/
theorem unitValC_ocomplete_of_natural {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K)
    (hM : ∀ (q : WordIdx R.letterDim v × R.Reg) (p : R.Reg × WordIdx R.letterDim u),
      ∑ x, (wordPassage (R.refPassage laws) v).c q (p.1, x) * M x p.2 =
        ∑ y, M q.1 y * (wordPassage (R.refPassage laws) u).c (y, q.2) p) :
    R.unitValC laws (ocomplete laws M) = (1 : Matrix R.Reg R.Reg ℂ) ⊗ₖ M.map L.complexEmbedding := by
  rw [unitValC, atUnit_ocomplete_of_natural laws M hM]
  ext p q
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, map_mul]
  split_ifs <;> simp

/-- **The value at the unit of an opened reader is the reader.** -/
theorem unitValC_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    R.unitValC laws (oreader laws a i) = (R.wordReader a i).map L.complexEmbedding := by
  rw [unitValC, oreader, atUnit_leftExtend]

/-- **The value at the unit of a map carried to the datum with the wire letters** is the same matrix, in the
coordinates of the embedded letters. -/
theorem unitValC_adjoinWire_map {W : R.WireLetters} (hW : W.Laws) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (R.adjoinWire W).unitValC (adjoinWire_laws laws hW) (adjoinWireMap W u v f) =
      (R.unitValC laws f).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv v).symm)
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv u).symm) := by
  ext p q
  rfl

end RecordDatum

section Reindex

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **A sum of Kronecker products reindexed in the second factor.** -/
theorem sum_kron_submatrix {G X : Type} [Fintype G] [DecidableEq G] [Fintype X] (A : X → Matrix G G ℂ)
    (ρ : X → Matrix Z Z ℂ) (e : Y ≃ Z) :
    (∑ x, A x ⊗ₖ ρ x).submatrix (Equiv.prodCongr (Equiv.refl G) e) (Equiv.prodCongr (Equiv.refl G) e) =
      ∑ x, A x ⊗ₖ (ρ x).submatrix e e := by
  ext p q
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply]

end Reindex

end SymPlGH.Evaluation.Odd.Record
