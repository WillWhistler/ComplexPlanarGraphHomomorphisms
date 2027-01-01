module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePass
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReaders

/-!
# The grade reader of the strand is the adjoint reader of the code range

Lemma 17.6 (the reader `ρ(vec X ⊗ v) = X v`), Lemma 17.15, Lemma 17.8 (`J(x) := Σ_a e_a ⊗ P_a x`),
Theorem 17.23. The reader of the grade on the strand `A → κ ⊗ A` of the
palette with field lines on states (`stateReadA`) is the adjoint of the reader of the code: as matrices
`readAM = codeReaderᴴ` (`readAM_eq_codeReader_adjoint`). In the ranges with the extras, carried to the
code range by the code projection (`codeRangeIso`) and to the strand range by the identity
(`strandRangeIso`), the reading of the grade reader is the included adjoint reader of the code range
(`stateAmbient_readA`), for a code opening input whose reader is the code reader.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

section Matrices

variable {n : ℕ}

/-- The diagonal vector of the pair is the adjoint of the evaluation. -/
theorem classDiag_eq_evM_adjoint : (classDiag (n := n)) = (evM (Equiv.refl (Fin n)))ᴴ := by
  ext p u
  simp only [classDiag, evM, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.refl_apply]
  split_ifs with h <;> simp [h]

/-- **The reader of the grade on the strand is the adjoint of the code reader**:
`readAM = codeReaderᴴ`. -/
theorem readAM_eq_codeReader_adjoint (C : CodeAtoms (Fin n)) : readAM C = (codeReader C)ᴴ := by
  rw [readAM, codeReader, readerFull_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    (codePK_proj C).hermitian, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← classDiag_eq_evM_adjoint]

/-- The compression of the grade reader by the charts of the code letter and the strand, between the
ranges, reads the matrix itself when it lies in the range of the code. -/
theorem readA_compress_read {A m : Type} [Fintype A] [Fintype m] [DecidableEq A] [DecidableEq m]
    (c : Matrix (Fin n × Fin n) A ℂ) (s : Matrix (Fin n) m ℂ) (hs : s * sᴴ = 1)
    (R : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ) (hR : ((c * cᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * R = R) :
    ((1 : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℂ) * ((c ⊗ₖ s) * (c ⊗ₖ s)ᴴ)) *
      ((c ⊗ₖ s) * ((c ⊗ₖ s)ᴴ *
        ((((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * c) ⊗ₖ
            ((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ))) *
          ((c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ * R * (1 : Matrix (Fin n) (Fin n) ℂ)) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) * s) * sᴴ) = R := by
  have hP : (c ⊗ₖ s) * (c ⊗ₖ s)ᴴ = (c * cᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hs]
  have hE : (c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
      (c * cᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_assoc, hs]
  rw [← Matrix.mul_assoc (c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), hE, hR, ← Matrix.mul_assoc (c ⊗ₖ s), hP,
    ← Matrix.mul_assoc (c ⊗ₖ s), hP, hR, hR]

/-- The code projection carried to the strand: the adjoint code reader lies in the range of the code. -/
theorem codePK_mul_codeReader_adjoint (C : CodeAtoms (Fin n)) :
    (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (codeReader C)ᴴ = (codeReader C)ᴴ := by
  rw [← (codePK_proj C).hermitian, ← Matrix.conjTranspose_one, ← Matrix.conjTranspose_kronecker,
    ← Matrix.conjTranspose_mul, codeReader_support]

/-- The included adjoint reader of the code range, between the code projections, reads the adjoint code
reader. -/
theorem readerRange_adjoint_read (C : CodeAtoms (Fin n))
    (K' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Rd : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ)
    (hK : K' = codePK C) (hr : Rd = codeReader C) :
    (((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (K' ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * Rdᴴ) *
      (1 : Matrix (Fin n) (Fin n) ℂ) = readAM C := by
  rw [hK, hr, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, (codePK_proj C).idempotent,
    codePK_mul_codeReader_adjoint, readAM_eq_codeReader_adjoint]

/-- A unitary projection compressed by identities. -/
theorem proj_one_one {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (s : Matrix α β ℂ) (hs : s * sᴴ = 1) :
    (s * sᴴ) * (1 : Matrix α α ℂ) * (1 : Matrix α α ℂ) = 1 := by
  rw [hs, Matrix.mul_one, Matrix.mul_one]

/-- A unitary projection compressed by identities, on the other side. -/
theorem one_one_proj {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (s : Matrix α β ℂ) (hs : s * sᴴ = 1) :
    (1 : Matrix α α ℂ) * (1 : Matrix α α ℂ) * (s * sᴴ) = 1 := by
  rw [hs, Matrix.mul_one, Matrix.mul_one]

/-- The product of two identities is a unitary projection. -/
theorem one_one_eq_proj {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (s : Matrix α β ℂ) (hs : s * sᴴ = 1) :
    (1 : Matrix α α ℂ) * (1 : Matrix α α ℂ) = s * sᴴ := by
  rw [hs, Matrix.mul_one]

end Matrices

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- The chart of the strand is a unitary permutation. -/
theorem stateIota_even_unitary :
    stateIota P words (some CompiledLetter.even) * (stateIota P words (some CompiledLetter.even))ᴴ = 1 :=
  ofEquiv_mul_adj_self _

/-- The strand range with the extras onto the range of the strand letter: the identity. -/
def strandRangeHom :
    (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj Φ.strandRange ⟶
      (stateAmbientReading P words).w αA :=
  ObjectProperty.homMk ⟨Obj.ofMem (X := ⟨.letter ()⟩) (Y := ⟨.letter ()⟩) 1
    ((lineExtAlph P words).one_mem _), by
    apply Obj.read_injective
    exact proj_one_one (stateIota P words (some CompiledLetter.even)) (stateIota_even_unitary P words)⟩

/-- The range of the strand letter onto the strand range with the extras: the identity. -/
def strandRangeInv :
    (stateAmbientReading P words).w αA ⟶
      (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj Φ.strandRange :=
  ObjectProperty.homMk ⟨Obj.ofMem (X := ⟨.letter ()⟩) (Y := ⟨.letter ()⟩) 1
    ((lineExtAlph P words).one_mem _), by
    apply Obj.read_injective
    exact one_one_proj (stateIota P words (some CompiledLetter.even)) (stateIota_even_unitary P words)⟩

/-- **The strand range with the extras is the range of the strand letter.** -/
def strandRangeIso :
    (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj Φ.strandRange ≅
      (stateAmbientReading P words).w αA where
  hom := strandRangeHom P words
  inv := strandRangeInv P words
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact Matrix.mul_one (1 : Matrix (Fin L.order) (Fin L.order) ℂ)
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact one_one_eq_proj (stateIota P words (some CompiledLetter.even)) (stateIota_even_unitary P words)

/-- The identification of the strand ranges is unitary. -/
theorem strandRangeIso_unitary :
    (extRangeDagger (lineExtAlph P words)).adjoint (strandRangeIso (Φ := Φ) P words).hom =
      (strandRangeIso (Φ := Φ) P words).inv := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact Matrix.conjTranspose_one

/-- **The grade reader of the strand is the adjoint reader of the code range** in the ranges with the extras
Lemmas 17.6, 17.8 and 17.15: carried to the code range by the code projection and to the strand
range by the identity, the reading of `A → κ ⊗ A` is the included adjoint of the reader of the code range,
for a code opening input with the code projection and the code reader. -/
theorem stateAmbient_readA (hK : Kin.code = codePK P.atoms) (hr : Kin.reader = codeReader P.atoms) :
    (stateAmbientReading P words).G (stateReadA P words) ≫ ((stateAmbientReading P words).e κ αA).hom =
      (strandRangeIso (Φ := Φ) P words).inv ≫
        (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).map
          (Φ.rangeDagger.adjoint (readerRange Φ Kin)) ≫
        (Functor.Monoidal.μIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)
          (codeRange Φ Kin) Φ.strandRange).inv ≫
        ((codeRangeIso P words hK).hom ⊗ₘ (strandRangeIso (Φ := Φ) P words).hom) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  refine Eq.trans (b := readAM P.atoms) ?_ ?_
  · exact readA_compress_read (Structural.codeIso P.atoms) (stateIota P words (some CompiledLetter.even))
      (stateIota_even_unitary P words) (readAM P.atoms)
      (by rw [readAM_eq_codeReader_adjoint]; exact codePK_mul_codeReader_adjoint P.atoms)
  · exact (readerRange_adjoint_read P.atoms Kin.code Kin.reader hK hr).symm

end SymPlGH.Evaluation.Ordinary.Palette
