module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZ

/-!
# The record charts on words of compiled letters

Theorem 17.23. The record
word realization sends the compiled letters to their old words. On a word without the code letter (`codeFree`) the
record realization is the identity (`zRealize_codeFree`) and the chart of the record is the identity reindexing: its
entries are `1` exactly where the reindexing `zIdx` sends the column (`zChartL_compiled`). So the compression of a map
of the palette with field lines on states by the record charts is the reindexed map (`zChartL_compress_compiled`). The
same reindexing lands in the coordinates of the palette with field lines on states on the word itself (`zIdxS`,
`zIdxS_eq`), and the map reindexed by it is the compression by the record charts of the map read on the realized words
(`recordZ_reindex`). The words of compiled letters of a record table are code-free (`codeFree_ofList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-- **A word of compiled letters**: the code letter does not occur. -/
def codeFree {N : ℕ} : Word (PLetter N) → Prop
  | .empty => True
  | .letter a => a ≠ none
  | .tensor X Y => codeFree X ∧ codeFree Y

/-- **The words of compiled letters of a record table are code-free.** -/
theorem codeFree_ofList {N n : ℕ} (σ' : Fin n → CompiledLetter N) :
    ∀ l : List (Fin n), codeFree (TypedRecord.ofList (TypedRecord.CodeLegs.someL σ') l)
  | [] => trivial
  | _ :: l => ⟨Option.some_ne_none _, codeFree_ofList σ' l⟩

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

/-- **The record realization is the identity on a code-free word.** -/
theorem zRealize_codeFree : ∀ X : Word (PLetter L.period), codeFree X → zRealize X = X
  | .empty, _ => rfl
  | .letter none, h => absurd rfl h
  | .letter (some _), _ => rfl
  | .tensor X Y, h => congrArg₂ Word.tensor (zRealize_codeFree X h.1) (zRealize_codeFree Y h.2)

/-- **The reindexing of a code-free word** from the coordinates of the record to those of its realized word: the
identity on every letter. -/
def zIdx (Z : ZChart P words) : ∀ X : Word (PLetter L.period), codeFree X →
    Index (zDim Z) X → Index (statePalette P words).dim (zRealize X)
  | .empty, _ => id
  | .letter none, h => absurd rfl h
  | .letter (some _), _ => id
  | .tensor X Y, h => Prod.map (zIdx Z X h.1) (zIdx Z Y h.2)

/-- **The chart of the record on a code-free word is the identity reindexing.** -/
theorem zChartL_compiled (Z : ZChart P words) : ∀ (X : Word (PLetter L.period)) (hX : codeFree X)
    (i : Index (statePalette P words).dim (zRealize X)) (j : Index (zDim Z) X),
    zChartL Z X i j = if zIdx Z X hX j = i then 1 else 0
  | .empty, _, i, j => by
    cases i
    cases j
    rfl
  | .letter none, h, _, _ => absurd rfl h
  | .letter (some c), h, i, j => by
    by_cases hij : zIdx Z (.letter (some c)) h j = i
    · rw [ite_eq_left hij]
      subst hij
      exact Matrix.one_apply_eq (α := ℂ) (n := Fin (stateDim P (some c))) j
    · rw [ite_eq_right hij]
      exact Matrix.one_apply_ne (α := ℂ) (n := Fin (stateDim P (some c))) (fun e => hij e.symm)
  | .tensor X Y, h, ⟨i₁, i₂⟩, ⟨j₁, j₂⟩ => by
    show zChartL Z X i₁ j₁ * zChartL Z Y i₂ j₂ = _
    rw [zChartL_compiled Z X h.1, zChartL_compiled Z Y h.2]
    have key : zIdx Z (.tensor X Y) h (j₁, j₂) = (i₁, i₂) ↔ zIdx Z X h.1 j₁ = i₁ ∧ zIdx Z Y h.2 j₂ = i₂ :=
      Prod.ext_iff
    by_cases h₁ : zIdx Z X h.1 j₁ = i₁ <;> by_cases h₂ : zIdx Z Y h.2 j₂ = i₂
    · rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (key.2 ⟨h₁, h₂⟩), mul_one]
    · rw [ite_eq_right h₂, ite_eq_right (fun h' => h₂ (key.1 h').2), mul_zero]
    · rw [ite_eq_right h₁, ite_eq_right (fun h' => h₁ (key.1 h').1), zero_mul]
    · rw [ite_eq_right h₁, ite_eq_right (fun h' => h₁ (key.1 h').1), zero_mul]

/-- **The compression by the record charts of a map between code-free words is the reindexed map.** -/
theorem zChartL_compress_compiled (Z : ZChart P words) {X Y : Word (PLetter L.period)} (hX : codeFree X)
    (hY : codeFree Y) (A : Mat (statePalette P words).dim (zRealize X) (zRealize Y)) :
    (zChartL Z Y)ᴴ * A * zChartL Z X = A.submatrix (zIdx Z Y hY) (zIdx Z X hX) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zChartL_compiled Z X hX, zChartL_compiled Z Y hY,
    Matrix.submatrix_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The reindexing of a code-free word** from the coordinates of the record to those of the palette with field lines
on states on the same word: the identity on every letter. -/
def zIdxS (Z : ZChart P words) : ∀ X : Word (PLetter L.period), codeFree X →
    (Index (zDim Z) X ≃ Index (statePalette P words).dim X)
  | .empty, _ => Equiv.refl _
  | .letter none, h => absurd rfl h
  | .letter (some _), _ => Equiv.refl _
  | .tensor X Y, h => Equiv.prodCongr (zIdxS Z X h.1) (zIdxS Z Y h.2)

/-- The two reindexings agree along the identity of the realization on a code-free word. -/
theorem zIdxS_eq (Z : ZChart P words) : ∀ (X : Word (PLetter L.period)) (hX : codeFree X) (j : Index (zDim Z) X),
    zIdxS Z X hX j =
      Equiv.cast (congrArg (Index (statePalette P words).dim) (zRealize_codeFree X hX)) (zIdx Z X hX j)
  | .empty, _, _ => rfl
  | .letter none, h, _ => absurd rfl h
  | .letter (some _), _, _ => rfl
  | .tensor X Y, h, ⟨j₁, j₂⟩ => by
    change (zIdxS Z X h.1 j₁, zIdxS Z Y h.2 j₂) = _
    rw [zIdxS_eq Z X h.1 j₁, zIdxS_eq Z Y h.2 j₂]
    change _ = Equiv.cast (congrArg (Index (statePalette P words).dim)
      (congrArg₂ Word.tensor (zRealize_codeFree X h.1) (zRealize_codeFree Y h.2))) (zIdx Z X h.1 j₁, zIdx Z Y h.2 j₂)
    generalize zIdx Z X h.1 j₁ = a
    generalize zIdx Z Y h.2 j₂ = b
    generalize zRealize_codeFree X h.1 = eX at a ⊢
    generalize zRealize_codeFree Y h.2 = eY at b ⊢
    generalize zRealize X = X' at eX a ⊢
    generalize zRealize Y = Y' at eY b ⊢
    subst eX eY
    rfl

/-- **The chart identity of a reindexed map** (the record charts on compiled words): a map of the palette with field
lines on states between code-free words, reindexed by `zIdxS`, is the compression by the record charts of the same map
read on the realized words. -/
theorem recordZ_reindex (Z : ZChart P words) {X Y : Word (PLetter L.period)} (hX : codeFree X) (hY : codeFree Y)
    (A : Mat (statePalette P words).dim X Y) :
    A.submatrix (zIdxS Z Y hY) (zIdxS Z X hX) =
      (zChartL Z Y)ᴴ *
        A.submatrix (Equiv.cast (congrArg (Index (statePalette P words).dim) (zRealize_codeFree Y hY)))
          (Equiv.cast (congrArg (Index (statePalette P words).dim) (zRealize_codeFree X hX))) * zChartL Z X := by
  rw [zChartL_compress_compiled Z hX hY, Matrix.submatrix_submatrix]
  ext i j
  simp only [Matrix.submatrix_apply, Function.comp_apply, zIdxS_eq]

end SymPlGH.Evaluation.Ordinary.Palette
