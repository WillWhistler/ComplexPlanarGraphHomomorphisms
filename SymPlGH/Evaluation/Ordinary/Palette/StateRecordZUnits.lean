module

public import SymPlGH.Evaluation.Ordinary.Palette.StateMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReadProj
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZ
public import SymPlGH.Evaluation.Symmetric.ReadingRangeMaps

/-!
# The matrix units of the neutral algebra in the record palette at refined tags

Theorem 17.23 (realized words: every compiled letter keeps its own word; for a role `h : S → T` the
matrix `i_T h i_S^*` between the whole words, supported on `p_S, p_T`, is used, and the maps are
restricted to the read projections), Lemma 17.7 (the range projection `j j*` of the odd strand).

Let a reading of the palette with field lines on states lie in a self-adjoint projection completion. The record palette
at refined tags is read in the same completion, each word on the range of the read projection of its chart
(`recordZReading`). A compiled letter keeps its own word with the identity chart, so its read projection is the
identity (`recordZ_readProj_letter`) and its range is the reading of the letter through the inclusion and the
projection, inverse to each other (`recordZ_rangeOut_incl`). Through them matrix units acting on a compiled letter of
the palette act on the letter of the record (`EndUnits.record_z`).

The read projection of an odd strand in the record palette (`recordZReadProjX`, the split followed by its adjoint) reads
as the read projection of the palette into the pair and back (`recordZReading_G_readProjX`): both have the matrix of
the read projection of the strand in state coordinates (`statePalette_read'_projDiagX`, checked in host coordinates).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon (EndUnits)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-! ## The read projection of an odd strand in state coordinates -/

/-- A conjugation by a coisometry and its adjoint is undone by the coisometry. -/
theorem conj_coisometry_sandwich {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (U : Matrix m n ℂ)
    (A : Matrix m m ℂ) (hU : U * Uᴴ = 1) : U * (Uᴴ * A * U) * Uᴴ = A := by
  calc U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hU, Matrix.one_mul, Matrix.mul_one]

/-- A compression by identity charts is the identity. -/
theorem compress_one_one {m : Type} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ) :
    (1 : Matrix m m ℂ) * ((1 : Matrix m m ℂ)ᴴ * S * 1) * (1 : Matrix m m ℂ)ᴴ = S := by
  simp

/-- **Into the pair and back is the range projection of the chart**, in host coordinates. -/
theorem pairProj_host {n : ℕ} (O : Matrix (Fin n × Fin n) (Fin n) ℂ) (hO : Oᴴ * O = 1) :
    (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * (O * Oᴴ) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (O * Oᴴ) *
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) = O * Oᴴ := by
  rw [Matrix.one_kronecker_one]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Oᴴ, hO, Matrix.one_mul]

/-- **Into the pair and back is the read projection of an odd strand** in state coordinates: both expand to the range
projection `j j*` of the presenting isometry of the strand. -/
theorem statePalette_read'_projDiagX (o : Bool) :
    (statePalette P words).read' (projDiagX P words o) = stateLetterProj P words (some (CompiledLetter.odd o)) := by
  apply stateExp_injective
  have hR := stateRange_odd P words o
  unfold stateRange at hR
  have hC : chartS P words (.letter (some (CompiledLetter.odd o))) = oddChartOf P o :=
    (Matrix.one_mul (iota P (some (CompiledLetter.odd o)))).trans (hostChartX_eq P o)
  have hL : stateExp P words (stateLetterProj P words (some (CompiledLetter.odd o))) =
      oddChartOf P o * (oddChartOf P o)ᴴ := by
    unfold stateExp stateLetterProj stateWordProj
    exact (conj_coisometry_sandwich _ _ hR).trans (congrArg (fun A => A * Aᴴ) hC)
  rw [hL]
  simp only [projDiagX, stateExp_read'_comp, stateExp_read'_gen, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact pairProj_host (oddChartOf P o) (oddChartOf_iso P o)

/-- **Into the pair and back at a reading is the reading of the read projection of the odd strand.** -/
theorem pairOpenR_pairCloseR {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} (R : GeneratedReading d (statePalette P words))
    (o : Bool) :
    pairOpenR P words R o ≫ pairCloseR P words R o =
      R.G ⟨stateLetterProj P words (some (CompiledLetter.odd o)),
        statePalette_read'_projDiagX P words o ▸ (statePalette P words).read_mem (projDiagX P words o)⟩ := by
  rw [pairOpenR, pairCloseR, Category.assoc, Iso.hom_inv_id_assoc, ← R.G_comp]
  exact R.G_congr (statePalette_read'_projDiagX P words o)

/-! ## The letters of the record at refined tags -/

section Record

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {P words} {d : MonoidalDagger Q} (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **A compiled letter keeps its word with the identity chart**, so its read projection is the identity. -/
theorem recordZ_readProj_letter (c : CompiledLetter L.period) :
    R.readProj (stateZRealization P words Z) (.letter (some c)) = 𝟙 _ := by
  refine (R.G_congr ?_).trans (R.G_one _)
  change (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ) *
    (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ)ᴴ = 1
  rw [conjTranspose_one, Matrix.mul_one]

/-- **The range of a compiled letter is the reading of the letter**: the projection followed by the inclusion is the
identity. -/
theorem recordZ_rangeOut_incl (c : CompiledLetter L.period) :
    R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)) ≫
        R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)) = 𝟙 _ := by
  rw [GeneratedReading.rangeOut_incl, recordZ_readProj_letter]

/-- **Matrix units acting on a compiled letter of the palette act on the letter of the record**, through the inclusion
and the projection of its range. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.EndUnits.record_z {Blk : Type} [Fintype Blk]
    [DecidableEq Blk] {B : ℕ} {c : CompiledLetter L.period}
    {uL uR : Blk → Fin B → Fin B → (R.w (.letter (some c)) ⟶ R.w (.letter (some c)))}
    {π : R.w (.letter (some c)) ⟶ R.w (.letter (some c))} (h : EndUnits (DaggerKaroubi.monoidalDagger d) uL uR π) :
    EndUnits (DaggerKaroubi.monoidalDagger d)
      (fun a b e => R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)) ≫
        uL a b e ≫ R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)))
      (fun a b e => R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)) ≫
        uR a b e ≫ R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)))
      (R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c)) ≫ π ≫
        R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some c))) :=
  h.conj _ _ (recordZ_rangeOut_incl Z R c) (GeneratedReading.adjoint_rangeIncl _ _ R _)

/-- **The read projection of an odd strand in the record palette reads as into the pair and back**, through the
inclusion and the projection of its range. -/
theorem recordZReading_G_readProjX (o : Bool) :
    (recordZReading Z R).G ⟨recordZReadProjX Z o, (recordZReadProjX_real Z o).mem⟩ =
      R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) (.letter (some (CompiledLetter.odd o))) ≫
        (pairOpenR P words R o ≫ pairCloseR P words R o) ≫
        R.rangeOut (stateZRealization P words Z) (stateZRealization_expands Z)
          (.letter (some (CompiledLetter.odd o))) := by
  have hm : (stateZRealization P words Z).chartExpand (recordZReadProjX Z o) =
      stateLetterProj P words (some (CompiledLetter.odd o)) :=
    (compress_one_one _).trans (splitDiag_gram P words Z.proj o)
  have he : R.readExpand (stateZRealization P words Z) (stateZRealization_expands Z)
      ⟨recordZReadProjX Z o, subPalette_homSpan_le _ _ _ _ _ (recordZReadProjX_real Z o).mem⟩ =
        pairOpenR P words R o ≫ pairCloseR P words R o :=
    (R.G_congr hm).trans (pairOpenR_pairCloseR P words R o).symm
  change (R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)).G
      ⟨recordZReadProjX Z o, subPalette_homSpan_le _ _ _ _ _ (recordZReadProjX_real Z o).mem⟩ = _
  rw [GeneratedReading.ofRealizationIn_G_eq, he]
  rfl

end Record

end SymPlGH.Evaluation.Ordinary.Palette
