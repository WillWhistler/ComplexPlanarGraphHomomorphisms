module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordX

/-!
# The read crossing of the strand past a letter

See Section 17. In
the ranges with the extras, the reading of the crossing of the strand past a letter is the braiding of the strand range
past the word of the letter, carried to the strand range by the identity and to the range of the letter by the
retraction onto its word (`stateAmbient_strandCross`), when the passage of the typed family past the word of the letter
is the cabled crossing of the strand: as matrices both are `(P_y ⊗ 1) c (1 ⊗ P_y)` for the range projection `P_y` of
the letter (`strandCross_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-- **The read crossing of the strand past a letter and the braiding of the strand range past the word of the letter
carried along the identification of the strand ranges**: both are `(P_y ⊗ 1) c (1 ⊗ P_y)` for the range projection
`P_y = C C^*` of the letter. -/
theorem strandCross_read {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (C : Matrix α γ ℂ) (s : Matrix β δ ℂ)
    (hC : Cᴴ * C = 1) (hs : s * sᴴ = 1) (H : Matrix (α × β) (β × α) ℂ) :
    1 * ((C ⊗ₖ s) * (C ⊗ₖ s)ᴴ) * ((C ⊗ₖ s) * ((C ⊗ₖ s)ᴴ * H * (s ⊗ₖ C)) * (s ⊗ₖ C)ᴴ) *
        (1 * ((s * sᴴ) ⊗ₖ (C * Cᴴ))) =
      (C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) * ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) *
          (H * ((1 : Matrix β β ℂ) ⊗ₖ (1 : Matrix α α ℂ))) * ((1 : Matrix β β ℂ) ⊗ₖ (1 : Matrix α α ℂ)) *
        ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ)) := by
  have hP : (C * Cᴴ) * (C * Cᴴ) = C * Cᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul]
  have e1 : (C ⊗ₖ s) * (C ⊗ₖ s)ᴴ = (C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hs]
  have e2 : (s ⊗ₖ C) * (s ⊗ₖ C)ᴴ = (1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hs]
  have e3 : (C ⊗ₖ s) * ((C ⊗ₖ s)ᴴ * H * (s ⊗ₖ C)) * (s ⊗ₖ C)ᴴ =
      ((C ⊗ₖ s) * (C ⊗ₖ s)ᴴ) * H * ((s ⊗ₖ C) * (s ⊗ₖ C)ᴴ) := by
    simp only [Matrix.mul_assoc]
  have hL : ((C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ)) * ((C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ)) =
      (C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) := by rw [← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]
  have hR : ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ)) * ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ)) =
      (1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ) := by rw [← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  rw [e3, e1, e2, hs]
  calc (C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) * ((C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) * H * ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ))) *
        ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ))
      = ((C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) * ((C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ))) * H *
          (((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ)) * ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ))) := by
        simp only [Matrix.mul_assoc]
    _ = (C * Cᴴ) ⊗ₖ (1 : Matrix β β ℂ) * H * ((1 : Matrix β β ℂ) ⊗ₖ (C * Cᴴ)) := by rw [hL, hR]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

set_option quotPrecheck false in
local notation "rIχ" => rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ

/-- **The read crossing of the strand past a letter is the braiding of the strand range past the word of the letter**
(Section 17), in the ranges with the extras: carried to the strand range by the identity and to the word
of the letter by its range projection, when the passage of the typed family past the word of the letter is the cabled
crossing of the strand. -/
theorem stateAmbient_strandCross (y : PLetter L.period)
    (hcr : Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y) =
      crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) (letterWordL P (some CompiledLetter.even))
        (letterWordL P y)) :
    ((stateAmbientReading P words).e αA (.letter y)).inv ≫
        (stateAmbientReading P words).G (stateLetterCross P words (some CompiledLetter.even) y) ≫
          ((stateAmbientReading P words).e (.letter y) αA).hom =
      ((strandRangeIso (Φ := Φ) P words).inv ⊗ₘ
          toExtWord Φ (LineExtra P words) (lineExtraMat P words) ((stateAmbientReading P words).w (.letter y))) ≫
        (Functor.Monoidal.μIso rIχ Φ.strandRange
          (strictWord Φ ((stateAmbientReading P words).w (.letter y)).obj.X.word)).hom ≫
        (rIχ).map (β_ Φ.strandRange (strictWord Φ ((stateAmbientReading P words).w (.letter y)).obj.X.word)).hom ≫
        (Functor.Monoidal.μIso rIχ (strictWord Φ ((stateAmbientReading P words).w (.letter y)).obj.X.word)
          Φ.strandRange).inv ≫
        (fromExtWord Φ (LineExtra P words) (lineExtraMat P words) ((stateAmbientReading P words).w (.letter y)) ⊗ₘ
          (strandRangeIso (Φ := Φ) P words).hom) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  simp only [ObjectProperty.FullSubcategory.comp_hom, Karoubi.comp_f, Obj.read_comp]
  have L1 : Obj.read ((stateAmbientReading P words).e (.letter y) αA).hom.hom.f =
      1 * ((stateIota P words y ⊗ₖ stateIota P words (some CompiledLetter.even)) *
        (stateIota P words y ⊗ₖ stateIota P words (some CompiledLetter.even))ᴴ) := rfl
  have L3 : Obj.read ((stateAmbientReading P words).e αA (.letter y)).inv.hom.f =
      1 * ((stateIota P words (some CompiledLetter.even) * (stateIota P words (some CompiledLetter.even))ᴴ) ⊗ₖ
        (stateIota P words y * (stateIota P words y)ᴴ)) := rfl
  have L2 : Obj.read ((stateAmbientReading P words).G (stateLetterCross P words (some CompiledLetter.even) y)).hom.f =
      (stateIota P words y ⊗ₖ stateIota P words (some CompiledLetter.even)) *
        ((stateIota P words y ⊗ₖ stateIota P words (some CompiledLetter.even))ᴴ *
          @id (Matrix (Index (lineExtAlph P words).dim (letterWordL P y) ×
              Index (lineExtAlph P words).dim (letterWordL P (some CompiledLetter.even)))
              (Index (lineExtAlph P words).dim (letterWordL P (some CompiledLetter.even)) ×
                Index (lineExtAlph P words).dim (letterWordL P y)) ℂ)
            (crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
              (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) *
          (stateIota P words (some CompiledLetter.even) ⊗ₖ stateIota P words y)) *
        (stateIota P words (some CompiledLetter.even) ⊗ₖ stateIota P words y)ᴴ := rfl
  have R1 : Obj.read (fromExtWord Φ (LineExtra P words) (lineExtraMat P words)
      ((stateAmbientReading P words).w (.letter y)) ⊗ₘ (strandRangeIso (Φ := Φ) P words).hom).hom.f =
      (stateIota P words y * (stateIota P words y)ᴴ) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ) := rfl
  have R5 : Obj.read ((strandRangeIso (Φ := Φ) P words).inv ⊗ₘ
      toExtWord Φ (LineExtra P words) (lineExtraMat P words) ((stateAmbientReading P words).w (.letter y))).hom.f =
      (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (stateIota P words y * (stateIota P words y)ᴴ) := rfl
  have R3 : Obj.read ((rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).map
      (β_ Φ.strandRange (strictWord Φ ((stateAmbientReading P words).w (.letter y)).obj.X.word)).hom).hom.f =
      @id (Matrix (Index (lineExtAlph P words).dim (letterWordL P y) × Fin L.order)
          (Fin L.order × Index (lineExtAlph P words).dim (letterWordL P y)) ℂ)
        (Φ.passage.c (letterWordL P (some CompiledLetter.even)) (letterWordL P y)) *
        @id (Matrix (Fin L.order × Index (lineExtAlph P words).dim (letterWordL P y))
            (Fin L.order × Index (lineExtAlph P words).dim (letterWordL P y)) ℂ)
          ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
            Obj.read (F := liftAlph L P.hdiag P.frt) (wordP (F₁ := liftAlph L P.hdiag P.frt) (letterWordL P y))) := rfl
  have R4 : Obj.read (Functor.Monoidal.μIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)
      Φ.strandRange (strictWord Φ ((stateAmbientReading P words).w (.letter y)).obj.X.word)).hom.hom.f =
      @id (Matrix (Fin L.order × Index (lineExtAlph P words).dim (letterWordL P y))
          (Fin L.order × Index (lineExtAlph P words).dim (letterWordL P y)) ℂ)
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
          Obj.read (F := liftAlph L P.hdiag P.frt) (wordP (F₁ := liftAlph L P.hdiag P.frt) (letterWordL P y))) := rfl
  have R2 : Obj.read (Functor.Monoidal.μIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)
      (strictWord Φ ((stateAmbientReading P words).w (.letter y)).obj.X.word) Φ.strandRange).inv.hom.f =
      @id (Matrix (Index (lineExtAlph P words).dim (letterWordL P y) × Fin L.order)
          (Index (lineExtAlph P words).dim (letterWordL P y) × Fin L.order) ℂ)
        (Obj.read (F := liftAlph L P.hdiag P.frt) (wordP (F₁ := liftAlph L P.hdiag P.frt) (letterWordL P y)) ⊗ₖ
          (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) := rfl
  have hw : Obj.read (F := liftAlph L P.hdiag P.frt)
      (wordP (F₁ := liftAlph L P.hdiag P.frt) (letterWordL P y)) = 1 := by
    rw [wordP_eq]
    rfl
  rw [L1, L2, L3, R1, R2, R3, R4, R5]
  simp only [id, hw]
  rw [hcr]
  exact strandCross_read (stateIota P words y) (stateIota P words (some CompiledLetter.even))
    (stateIota_iso P words y) (stateIota_even_unitary P words) _

end SymPlGH.Evaluation.Ordinary.Palette
