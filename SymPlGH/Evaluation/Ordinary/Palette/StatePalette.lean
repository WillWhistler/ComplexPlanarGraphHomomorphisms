module

public import SymPlGH.Evaluation.Ordinary.Palette.WordPalette
public import SymPlGH.Evaluation.Symmetric.ReadingRealization
public import SymPlGH.Evaluation.Symmetric.AmbientTrace
public import SymPlGH.Evaluation.Symmetric.ReadingLiteral
public import SymPlGH.Evaluation.Symmetric.Extension
public import SymPlGH.Evaluation.Ordinary.Palette.LineRoles

/-!
# The palette with every field line on the range of its state and the code on its range

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels (Lemma 17.27); `R_w` is an actual unitary from the unit onto
`L_wbar ⊗ L_w`, and `L_w` is invertible (Lemma 17.8); the code `K` has orthonormal points `e_a` (Lemma 17.6); and
`P_K` is the projection onto `K = vec D` (Theorem 17.5). A field line is read on the rank-one range of its unit state
`w` on the word of its line object, the code letter on the range of `P_K` in the pair, and the strand
letters on their realized words.

* The letters have one coordinate on a field line, one coordinate per code point on the code letter, and
  the coordinates of their realized word otherwise (`stateDim`). The chart of a letter is its state on a
  field line, the isometry `e_a ↦ vec P_a / √d` onto `K` on the code letter, and the permutation chart of
  its realized word otherwise (`stateIota`, an isometry whose range projection is generated: the
  projection `Q_w = w w*` of the extras, the code projection `P_K`, or the identity).
* The maps of the palette (`statePalette`) are the compressions by these charts of the generated maps of
  the code alphabet with the extras between the realized words.
* Every map of the palette expands to the compression of a generated map by the range projections, which
  is generated (`stateRealization_expands`), so the palette has the literal reading in the ranges with the
  extras (`stateAmbientReading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The coordinates of a letter**: one on a field line, one per code point on the code letter, those
of its realized word otherwise. -/
def stateDim : PLetter L.period → ℕ
  | some (.line _ _) => 1
  | some .even => wordDim P (some .even)
  | some (.odd o) => wordDim P (some (.odd o))
  | none => pdim P none

/-- **The chart of a letter**: the state on a field line, the isometry onto the code `K` on the code
letter, the permutation chart of the realized word otherwise. -/
def stateIota : ∀ a : PLetter L.period,
    Matrix (Index (lineExtAlph P words).dim (letterWordL P a)) (Fin (stateDim P a)) ℂ
  | some (.line r d) => fun x _ => (linePass P (r, d)).state x
  | some .even => ofEquiv (wordPaletteIdx P words (.letter (some .even)))
  | some (.odd o) => ofEquiv (wordPaletteIdx P words (.letter (some (.odd o))))
  | none => Structural.codeIso P.atoms

/-- The chart of each letter of the state palette is an isometry. -/
theorem stateIota_iso : ∀ a : PLetter L.period, (stateIota P words a)ᴴ * stateIota P words a = 1
  | some (.line r d) => by
    have h := palLineState_isometry P (r, d)
    ext u v
    have := congrFun (congrFun h () ) ()
    have hu : u = v := by
      revert u v
      change ∀ u v : Fin 1, u = v
      intro u v
      exact Subsingleton.elim u v
    rw [hu, Matrix.one_apply_eq]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this ⊢
    exact this
  | some .even => ofEquiv_adj_mul_self _
  | some (.odd _) => ofEquiv_adj_mul_self _
  | none => Structural.codeIso_isometry P.atoms

/-- The range projection of each letter chart of the state palette is a multiple of a diagram
    reading. -/
theorem stateIota_range : ∀ a : PLetter L.period,
    ∃ (F : Diagram (lineExtAlph P words).Gen (letterWordL P a) (letterWordL P a)) (c : ℂ),
      stateIota P words a * (stateIota P words a)ᴴ = c • (lineExtAlph P words).read' F
  | some (.line r d) => ⟨.gen (Sum.inr (LineExtra.proj (r, d))), 1, by
      rw [one_smul]
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl⟩
  | some .even => ⟨.id _, 1, (ofEquiv_mul_adj_self _).trans (one_smul ℂ _).symm⟩
  | some (.odd _) => ⟨.id _, 1, (ofEquiv_mul_adj_self _).trans (one_smul ℂ _).symm⟩
  | none => ⟨.gen (Sum.inl (Sum.inr Structural.CodeGen.code)), 1, (one_smul ℂ _).symm⟩

/-- The chart of a word of letters, on its realized word. -/
def stateChartL : ∀ X : Word (PLetter L.period),
    Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (stateDim P) X) ℂ
  | .empty => (1 : Matrix Unit Unit ℂ)
  | .letter a => stateIota P words a
  | .tensor X Y => stateChartL X ⊗ₖ stateChartL Y

/-- The range projection of the chart of a word is generated. -/
theorem stateChartL_range_mem : ∀ X : Word (PLetter L.period),
    stateChartL P words X * (stateChartL P words X)ᴴ ∈ (lineExtAlph P words).homSpan (rL P words X) (rL P words X)
  | .empty => by
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ ∈ _
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
    exact (lineExtAlph P words).one_mem _
  | .letter a => by
    obtain ⟨F, c, h⟩ := stateIota_range P words a
    change stateIota P words a * (stateIota P words a)ᴴ ∈ _
    rw [h]
    exact Submodule.smul_mem _ c ((lineExtAlph P words).read_mem F)
  | .tensor X Y => by
    change (stateChartL P words X ⊗ₖ stateChartL P words Y) * (stateChartL P words X ⊗ₖ stateChartL P words Y)ᴴ ∈ _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    exact (lineExtAlph P words).tensor_mem (stateChartL_range_mem X) (stateChartL_range_mem Y)

/-- **The palette with every field line on the range of its state**: the compressions by the charts of
the generated maps of the code alphabet with the extras between the realized words. -/
def statePalette : Alphabet (PLetter L.period) where
  dim := stateDim P
  Gen X Y := {f : Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y) //
    f ∈ (lineExtAlph P words).homSpan (rL P words X) (rL P words Y)}
  read {X Y} g := (stateChartL P words Y)ᴴ * g.1 * stateChartL P words X

/-- **The palette with every field line on the range of its state, as a typed realization** in the code
alphabet with the extras. -/
def stateRealization : TypedRealization (statePalette P words) (lineExtAlph P words) where
  letterWord := letterWordL P
  iota := stateIota P words
  iso := stateIota_iso P words
  range := stateIota_range P words

/-- The state realization realizes each word by its line word. -/
theorem stateRealization_realize : ∀ X : Word (PLetter L.period),
    (stateRealization P words).realize X = rL P words X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => congrArg₂ Word.tensor (stateRealization_realize X) (stateRealization_realize Y)

/-- The chart of a tensor word read along equalities of its two factors. -/
private theorem kron_cast {d : Unit → ℕ} {A B A' B' : Word Unit} (hA : A = A') (hB : B = B')
    {α β : Type} (CA : Matrix (Index d A') α ℂ) (CB : Matrix (Index d B') β ℂ) :
    CA.submatrix (Equiv.cast (congrArg (Index d) hA)) id ⊗ₖ CB.submatrix (Equiv.cast (congrArg (Index d) hB)) id =
      (CA ⊗ₖ CB).submatrix (Equiv.cast (congrArg (Index d) (congrArg₂ Word.tensor hA hB))) id := by
  subst hA hB
  rfl

/-- The chart of the state realization of each word is the state chart, reindexed. -/
theorem stateRealization_chart : ∀ X : Word (PLetter L.period),
    (stateRealization P words).chart X =
      (stateChartL P words X).submatrix
        (Equiv.cast (congrArg (Index (lineExtAlph P words).dim) (stateRealization_realize P words X))) id
  | .empty => by
    ext u v
    cases u; cases v
    rfl
  | .letter _ => by
    ext u v
    rfl
  | .tensor X Y => by
    exact (congrArg₂ (· ⊗ₖ ·) (stateRealization_chart X) (stateRealization_chart Y)).trans
      (kron_cast (stateRealization_realize P words X) (stateRealization_realize P words Y) _ _)

private theorem compress_cast {E : Alphabet Unit} {X X' Y Y' : Word Unit} (hX : X = X') (hY : Y = Y')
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

/-- **The maps of the palette expand to generated maps**: the compression of a generated map by the
range projections. -/
theorem stateRealization_expands : (stateRealization P words).ExpandsGenerated := by
  refine TypedRealization.expandsGenerated_of_gen _ fun {X Y} g => ?_
  show (stateRealization P words).chart Y * (statePalette P words).read g *
      ((stateRealization P words).chart X)ᴴ ∈ _
  rw [stateRealization_chart, stateRealization_chart]
  exact compress_cast (stateRealization_realize P words X) (stateRealization_realize P words Y)
    _ _ g.2 (stateChartL_range_mem P words X) (stateChartL_range_mem P words Y)

/-- **The reading of the palette with every field line on the range of its state in the ranges with the
extras.** -/
def stateAmbientReading : GeneratedReading (extRangeDagger (lineExtAlph P words)) (statePalette P words) :=
  GeneratedReading.ofRealization (stateRealization P words)
    (stateRealization_expands P words) (GeneratedReading.literal (lineExtAlph P words))

end SymPlGH.Evaluation.Ordinary.Palette
