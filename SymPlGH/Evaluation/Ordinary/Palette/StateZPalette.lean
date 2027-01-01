module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePassage
public import SymPlGH.Evaluation.Symmetric.ReadingCollapse
public import SymPlGH.Algebra.SuperStar.StarCorner

/-!
# The record word realization: the code letter on the range of `1 ⊗ Π ⊗ Π`

This is one ordinary code of centre points, and each tag comes from an ordinary code with a literal passage in
the opening (Lemma 17.19); for a role `h : S → T` the matrix `i_T h i_S^*` between the whole words is used
(Lemma 17.27). The record reads the code of the grades together
with the two centre codes as one code letter, `K ⊗ Z ⊗ Z`. On the palette with field lines on states the centre code
`Z` is the range of a self-adjoint idempotent `Π` of the strand, so the record code letter is the range of
`1 ⊗ Π ⊗ Π` in the word `κ ⊗ (A ⊗ A)`; every compiled letter keeps its own word.

* `ZChart`: a projection `Π` of the strand with an isometry onto the range of `1 ⊗ Π ⊗ Π`
  (`exists_zChart`, for every self-adjoint idempotent `Π`).
* `stateZPalette`: the palette whose letters are read on these words, its maps the compressions of the maps of the
  palette with field lines on states between the realized words.
* `stateZRealization`: it is a typed realization in the palette with field lines on states, whose maps expand to
  generated maps (`stateZRealization_expands`). So a reading of the palette with field lines on states in a
  self-adjoint projection completion is a reading of this palette in the same completion (`stateZReading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Odd (TypedRealization)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-! ## The realized words and the chart of the code letter -/

/-- **The realized word of a letter of the record**: the code letter on `κ ⊗ (A ⊗ A)`, every compiled letter on
itself. -/
def zWord : PLetter L.period → Word (PLetter L.period)
  | none => .tensor κ (.tensor αA αA)
  | some c => .letter (some c)

/-- **A chart of the record code letter**: a projection `Π` of the strand and an isometry onto the range of
`1 ⊗ Π ⊗ Π` in `κ ⊗ (A ⊗ A)`. -/
structure ZChart where
  /-- The projection of the strand onto the centre code. -/
  proj : (statePalette P words).homSpan αA αA
  /-- The number of coordinates of the record code letter. -/
  k : ℕ
  /-- The isometry onto the range of `1 ⊗ Π ⊗ Π`. -/
  iso : Matrix (Index (statePalette P words).dim κ × (Index (statePalette P words).dim αA ×
    Index (statePalette P words).dim αA)) (Fin k) ℂ
  iso_iso : isoᴴ * iso = 1
  iso_range : iso * isoᴴ = (1 : Matrix (Index (statePalette P words).dim κ) (Index (statePalette P words).dim κ) ℂ) ⊗ₖ
    (proj.1 ⊗ₖ proj.1)

/-- **Every self-adjoint idempotent of the strand has a chart of the record code letter.** -/
theorem exists_zChart (Pz : (statePalette P words).homSpan αA αA) (hidem : Pz.1 * Pz.1 = Pz.1)
    (hadj : Pz.1ᴴ = Pz.1) : ∃ Z : ZChart P words, Z.proj = Pz := by
  classical
  let Q : Matrix (Index (statePalette P words).dim κ × (Index (statePalette P words).dim αA ×
      Index (statePalette P words).dim αA)) (Index (statePalette P words).dim κ × (Index (statePalette P words).dim αA ×
      Index (statePalette P words).dim αA)) ℂ :=
    (1 : Matrix (Index (statePalette P words).dim κ) (Index (statePalette P words).dim κ) ℂ) ⊗ₖ (Pz.1 ⊗ₖ Pz.1)
  have hQ : Qᴴ = Q := by
    simp only [Q, conjTranspose_kronecker, conjTranspose_one, hadj]
  have hQQ : Q * Q = Q := by
    simp only [Q, ← mul_kronecker_mul, Matrix.one_mul, hidem]
  let e := Fintype.equivFin (Index (statePalette P words).dim κ × (Index (statePalette P words).dim αA ×
    Index (statePalette P words).dim αA))
  let Q' : Matrix (Fin _) (Fin _) ℂ := Q.submatrix e.symm e.symm
  have hQ' : Q'ᴴ = Q' := by
    simp only [Q', conjTranspose_submatrix, hQ]
  have hQQ' : Q' * Q' = Q' := by
    simp only [Q', submatrix_mul_equiv, hQQ]
  obtain ⟨k, V, h_vv, hVr⟩ := SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra.exists_projection_isometry Q' hQ' hQQ'
  refine ⟨⟨Pz, k, V.submatrix e (Equiv.refl (Fin k)), ?_, ?_⟩, rfl⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, h_vv, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hVr]
    simp only [Q', submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    rfl

variable {P words}

/-- The number of coordinates of a letter of the record. -/
def zDim (Z : ZChart P words) : PLetter L.period → ℕ
  | none => Z.k
  | some c => stateDim P (some c)

/-- **The chart of a letter of the record**: the isometry onto the range of `1 ⊗ Π ⊗ Π` on the code letter, the
identity on a compiled letter. -/
def zIota (Z : ZChart P words) :
    ∀ a : PLetter L.period, Matrix (Index (statePalette P words).dim (zWord a)) (Fin (zDim Z a)) ℂ
  | none => Z.iso
  | some c => (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ)

/-- The refined chart of each letter is an isometry. -/
theorem zIota_iso (Z : ZChart P words) : ∀ a : PLetter L.period, (zIota Z a)ᴴ * zIota Z a = 1
  | none => Z.iso_iso
  | some c => by
    change (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ)ᴴ *
      (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ) = 1
    rw [conjTranspose_one, Matrix.one_mul]

/-- The projection read on a compiled letter as a generator of the palette with field lines on states. -/
theorem statePalette_exists_gen_letter (a : PLetter L.period)
    (f : (statePalette P words).homSpan (.letter a) (.letter a)) :
    ∃ g : (statePalette P words).Gen (.letter a) (.letter a), (statePalette P words).read g = f.1 := by
  have hexp := stateRealization_expands P words f.2
  let F : Matrix (Fin (stateDim P a)) (Fin (stateDim P a)) ℂ := f.1
  refine ⟨⟨stateIota P words a * F * (stateIota P words a)ᴴ, hexp⟩, ?_⟩
  change (stateIota P words a)ᴴ * (stateIota P words a * F * (stateIota P words a)ᴴ) * stateIota P words a = F
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stateIota_iso, Matrix.one_mul, Matrix.mul_assoc, stateIota_iso,
    Matrix.mul_one]

/-- The range projection of each refined letter chart is a multiple of a diagram reading. -/
theorem zIota_range (Z : ZChart P words) : ∀ a : PLetter L.period,
    ∃ (F : Diagram (statePalette P words).Gen (zWord a) (zWord a)) (c : ℂ),
      zIota Z a * (zIota Z a)ᴴ = c • (statePalette P words).read' F
  | none => by
    obtain ⟨g, hg⟩ := statePalette_exists_gen_letter (some CompiledLetter.even) Z.proj
    refine ⟨.tensor (.id κ) (.tensor (.gen g) (.gen g)), 1, ?_⟩
    rw [one_smul]
    change Z.iso * Z.isoᴴ = (1 : Matrix _ _ ℂ) ⊗ₖ ((statePalette P words).read g ⊗ₖ (statePalette P words).read g)
    rw [hg, Z.iso_range]
  | some c => ⟨.id _, 1, by
      rw [one_smul]
      change (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ) *
        (1 : Matrix (Fin (stateDim P (some c))) (Fin (stateDim P (some c))) ℂ)ᴴ = 1
      rw [conjTranspose_one, Matrix.one_mul]⟩

/-- The realized word of a word of the record. -/
def zRealize : Word (PLetter L.period) → Word (PLetter L.period)
  | .empty => .empty
  | .letter a => zWord a
  | .tensor X Y => .tensor (zRealize X) (zRealize Y)

/-- The chart of a word of the record. -/
def zChartL (Z : ZChart P words) :
    ∀ X : Word (PLetter L.period), Matrix (Index (statePalette P words).dim (zRealize X)) (Index (zDim Z) X) ℂ
  | .empty => (1 : Matrix Unit Unit ℂ)
  | .letter a => zIota Z a
  | .tensor X Y => zChartL Z X ⊗ₖ zChartL Z Y

/-- The range projection of the chart of a word of the record is generated. -/
theorem zChartL_range_mem (Z : ZChart P words) : ∀ X : Word (PLetter L.period),
    zChartL Z X * (zChartL Z X)ᴴ ∈ (statePalette P words).homSpan (zRealize X) (zRealize X)
  | .empty => by
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ ∈ _
    rw [conjTranspose_one, Matrix.mul_one]
    exact (statePalette P words).one_mem _
  | .letter a => by
    obtain ⟨F, c, h⟩ := zIota_range Z a
    change zIota Z a * (zIota Z a)ᴴ ∈ _
    rw [h]
    exact Submodule.smul_mem _ c ((statePalette P words).read_mem F)
  | .tensor X Y => by
    change (zChartL Z X ⊗ₖ zChartL Z Y) * (zChartL Z X ⊗ₖ zChartL Z Y)ᴴ ∈ _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    exact (statePalette P words).tensor_mem (zChartL_range_mem Z X) (zChartL_range_mem Z Y)

variable (P words)

/-- **The palette of the record on its realized words**: the compressions by the charts of the maps of the palette with
field lines on states between the realized words. -/
def stateZPalette (Z : ZChart P words) : Alphabet (PLetter L.period) where
  dim := zDim Z
  Gen X Y := {f : Mat (statePalette P words).dim (zRealize X) (zRealize Y) //
    f ∈ (statePalette P words).homSpan (zRealize X) (zRealize Y)}
  read {X Y} g := (zChartL Z Y)ᴴ * g.1 * zChartL Z X

/-- **The palette of the record as a typed realization** in the palette with field lines on states. -/
def stateZRealization (Z : ZChart P words) : TypedRealization (stateZPalette P words Z) (statePalette P words) where
  letterWord := zWord
  iota := zIota Z
  iso := zIota_iso Z
  range := zIota_range Z

variable {P words}

/-- The record word realization realizes each word by its refined word. -/
theorem stateZRealization_realize (Z : ZChart P words) :
    ∀ X : Word (PLetter L.period), (stateZRealization P words Z).realize X = zRealize X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => congrArg₂ Word.tensor (stateZRealization_realize Z X) (stateZRealization_realize Z Y)

/-- The chart of a tensor word read along equalities of its two factors. -/
theorem kron_submatrix_cast {L' : Type} {d : L' → ℕ} {A B A' B' : Word L'} (hA : A = A') (hB : B = B')
    {α β : Type} (CA : Matrix (Index d A') α ℂ) (CB : Matrix (Index d B') β ℂ) :
    CA.submatrix (Equiv.cast (congrArg (Index d) hA)) id ⊗ₖ CB.submatrix (Equiv.cast (congrArg (Index d) hB)) id =
      (CA ⊗ₖ CB).submatrix (Equiv.cast (congrArg (Index d) (congrArg₂ Word.tensor hA hB))) id := by
  subst hA hB
  rfl

/-- The chart of the record word realization of each word is the refined chart, reindexed. -/
theorem stateZRealization_chart (Z : ZChart P words) : ∀ X : Word (PLetter L.period),
    (stateZRealization P words Z).chart X =
      (zChartL Z X).submatrix
        (Equiv.cast (congrArg (Index (statePalette P words).dim) (stateZRealization_realize Z X))) id
  | .empty => by
    ext u v
    cases u; cases v
    rfl
  | .letter _ => by
    ext u v
    rfl
  | .tensor X Y => by
    exact (congrArg₂ (· ⊗ₖ ·) (stateZRealization_chart Z X) (stateZRealization_chart Z Y)).trans
      (kron_submatrix_cast (stateZRealization_realize Z X) (stateZRealization_realize Z Y) _ _)

/-- A compression by charts read along equalities of the realized words is generated. -/
theorem compress_submatrix_cast {L' : Type} {E : Alphabet L'} {X X' Y Y' : Word L'} (hX : X = X') (hY : Y = Y')
    {α β : Type} [Fintype α] [Fintype β] (CXL : Matrix (Index E.dim X') α ℂ) (CYL : Matrix (Index E.dim Y') β ℂ)
    {m : Mat E.dim X' Y'} (hm : m ∈ E.homSpan X' Y')
    (hX' : CXL * CXLᴴ ∈ E.homSpan X' X') (hY' : CYL * CYLᴴ ∈ E.homSpan Y' Y') :
    CYL.submatrix (Equiv.cast (congrArg (Index E.dim) hY)) id * (CYLᴴ * m * CXL) *
        (CXL.submatrix (Equiv.cast (congrArg (Index E.dim) hX)) id)ᴴ ∈ E.homSpan X Y := by
  subst hX hY
  simp only [Equiv.cast_refl, Equiv.coe_refl, submatrix_id_id]
  have e : CYL * (CYLᴴ * m * CXL) * CXLᴴ = (CYL * CYLᴴ) * m * (CXL * CXLᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  exact E.comp_mem hX' (E.comp_mem hm hY')

/-- **The maps of the record expand to generated maps** of the palette with field lines on states: the compression of
a generator, expanded by the charts, is the generator cut down by the two range projections. -/
theorem stateZRealization_expands (Z : ZChart P words) : (stateZRealization P words Z).ExpandsGenerated := by
  refine TypedRealization.expandsGenerated_of_gen _ fun {X Y} g => ?_
  dsimp only [TypedRealization.chartExpand]
  rw [stateZRealization_chart, stateZRealization_chart]
  exact compress_submatrix_cast (stateZRealization_realize Z X) (stateZRealization_realize Z Y) _ _ g.2
    (zChartL_range_mem Z X) (zChartL_range_mem Z Y)

/-! ## The reading of the record -/

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- **The reading of the record** in a self-adjoint projection completion Lemma 17.16: a reading of the palette with
field lines on states there, through the record word realization, each word on the range of its chart. -/
def stateZReading {d : MonoidalDagger Q} (Z : ZChart P words)
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)) :
    GeneratedReading (DaggerKaroubi.monoidalDagger d) (stateZPalette P words Z) :=
  R.ofRealizationIn (stateZRealization P words Z) (stateZRealization_expands Z)

end SymPlGH.Evaluation.Ordinary.Palette
