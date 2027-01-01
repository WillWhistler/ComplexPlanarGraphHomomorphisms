module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZReadX
public import SymPlGH.Evaluation.Ordinary.Palette.ClassReads
public import SymPlGH.Evaluation.Ordinary.OddExtrasHZ

/-!
# The read projections of the letters and the sandwich of the generators

Theorem 17.23 (`X` on the range of its encoding; a coupon is the presented matrix of its role),
Lemmas 17.7 and 17.9 and Theorem 17.23 (the presenting isometry `j` of the odd strand, `E_k = j^* Π_k j`).

The palette with field lines on states keeps the whole realized word of every compiled letter, while the charts of the
physical palette embed each letter into its word (`chartS`, the charts with the lines on their line objects): the
identity on the strand, the presenting isometry `j` of an odd strand, the state of a line, the code chart. The **read
projection** of a word in state coordinates is the range projection of that chart (`stateWordProj`), the Kronecker
product over the letters (`stateWordProj_tensor`); it is the identity on the strand, on the lines and on the code letter
(`stateLetterProj_even`, `stateLetterProj_line`, `stateLetterProj_none`) and `j j*` on an odd strand. It is a
self-adjoint idempotent (`stateWordProj_idem`, `stateWordProj_adjoint`), since the chart of the state palette contains
the range of the physical chart (`stateChartL_range_chartS`).

Every generator of the palette is the expansion of its host between the physical charts, so it is sandwiched by the
read projections of its words on both sides (`statePaletteGen_wordProj`). The split of an odd strand reads as the class
copy (`read_split`), an isometry, so the split followed by its adjoint is the read projection of the odd strand
(`statePaletteGen_split_gram`, `splitDiag_gram`): the read projection of an odd strand is the reading of one diagram of
the enlarged record palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

/-! ## Sandwiches between two charts -/

section Sandwich

variable {a b c d e f : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e] [Fintype f]

/-- The compression of the range projection of an isometry into the range of a chart is idempotent. -/
theorem sandwich_idem [DecidableEq c] (S : Matrix a b ℂ) (C : Matrix a c ℂ) (hSC : S * (Sᴴ * C) = C)
    (hC : Cᴴ * C = 1) : Sᴴ * (C * Cᴴ) * S * (Sᴴ * (C * Cᴴ) * S) = Sᴴ * (C * Cᴴ) * S := by
  have hCS : Cᴴ * (S * Sᴴ) = Cᴴ := by
    have := congrArg conjTranspose hSC
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [← Matrix.mul_assoc]
    exact this
  calc Sᴴ * (C * Cᴴ) * S * (Sᴴ * (C * Cᴴ) * S) = Sᴴ * C * (Cᴴ * (S * Sᴴ)) * C * Cᴴ * S := by
        simp only [Matrix.mul_assoc]
    _ = Sᴴ * C * (Cᴴ * C) * Cᴴ * S := by rw [hCS]; simp only [Matrix.mul_assoc]
    _ = Sᴴ * (C * Cᴴ) * S := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A map between the ranges of two charts is absorbed by the compressed range projection of its source. -/
theorem sandwich_absorb_right [DecidableEq c] (SY : Matrix e f ℂ) (CY : Matrix e d ℂ) (G : Matrix d c ℂ)
    (SX : Matrix a b ℂ) (CX : Matrix a c ℂ) (hSC : SX * (SXᴴ * CX) = CX) (hC : CXᴴ * CX = 1) :
    SYᴴ * (CY * G * CXᴴ) * SX * (SXᴴ * (CX * CXᴴ) * SX) = SYᴴ * (CY * G * CXᴴ) * SX := by
  have hCS : CXᴴ * (SX * SXᴴ) = CXᴴ := by
    have := congrArg conjTranspose hSC
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [← Matrix.mul_assoc]
    exact this
  calc SYᴴ * (CY * G * CXᴴ) * SX * (SXᴴ * (CX * CXᴴ) * SX) =
        SYᴴ * CY * G * (CXᴴ * (SX * SXᴴ)) * CX * CXᴴ * SX := by simp only [Matrix.mul_assoc]
    _ = SYᴴ * CY * G * (CXᴴ * CX) * CXᴴ * SX := by rw [hCS]; simp only [Matrix.mul_assoc]
    _ = SYᴴ * (CY * G * CXᴴ) * SX := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A map between the ranges of two charts is absorbed by the compressed range projection of its target. -/
theorem sandwich_absorb_left [DecidableEq d] (SY : Matrix e f ℂ) (CY : Matrix e d ℂ) (G : Matrix d c ℂ)
    (SX : Matrix a b ℂ) (CX : Matrix a c ℂ) (hSC : SY * (SYᴴ * CY) = CY) (hC : CYᴴ * CY = 1) :
    SYᴴ * (CY * CYᴴ) * SY * (SYᴴ * (CY * G * CXᴴ) * SX) = SYᴴ * (CY * G * CXᴴ) * SX := by
  calc SYᴴ * (CY * CYᴴ) * SY * (SYᴴ * (CY * G * CXᴴ) * SX) =
        SYᴴ * CY * CYᴴ * (SY * (SYᴴ * CY)) * G * CXᴴ * SX := by simp only [Matrix.mul_assoc]
    _ = SYᴴ * CY * (CYᴴ * CY) * G * CXᴴ * SX := by rw [hSC]; simp only [Matrix.mul_assoc]
    _ = SYᴴ * (CY * G * CXᴴ) * SX := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The Gram matrix of an isometry between the ranges of two charts is the compressed range projection of its
source. -/
theorem sandwich_gram [DecidableEq c] [DecidableEq d] (SY : Matrix e f ℂ) (CY : Matrix e d ℂ) (G : Matrix d c ℂ)
    (SX : Matrix a b ℂ) (CX : Matrix a c ℂ) (hSC : SY * (SYᴴ * CY) = CY) (hC : CYᴴ * CY = 1) (hG : Gᴴ * G = 1) :
    (SYᴴ * (CY * G * CXᴴ) * SX)ᴴ * (SYᴴ * (CY * G * CXᴴ) * SX) = SXᴴ * (CX * CXᴴ) * SX := by
  calc (SYᴴ * (CY * G * CXᴴ) * SX)ᴴ * (SYᴴ * (CY * G * CXᴴ) * SX) =
        SXᴴ * CX * Gᴴ * CYᴴ * (SY * (SYᴴ * CY)) * G * CXᴴ * SX := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = SXᴴ * CX * Gᴴ * (CYᴴ * CY) * G * CXᴴ * SX := by rw [hSC]; simp only [Matrix.mul_assoc]
    _ = SXᴴ * CX * (Gᴴ * G) * CXᴴ * SX := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = SXᴴ * (CX * CXᴴ) * SX := by rw [hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- A reindexed isometry is an isometry. -/
theorem submatrix_isometry [DecidableEq c] [DecidableEq d] (A : Matrix a c ℂ) (hA : Aᴴ * A = 1) (e₁ : e ≃ a)
    (e₂ : d ≃ c) : (A.submatrix e₁ e₂)ᴴ * A.submatrix e₁ e₂ = 1 := by
  rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e₁.bijective, hA, submatrix_one_equiv]

end Sandwich

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-! ## The physical charts in the coordinates of the state palette -/

/-- **The physical chart of a word** with the lines on their line objects, in the coordinates of the code alphabet with
the extras. -/
def chartS (X : Word (PLetter L.period)) :
    Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ :=
  chartL P words X

/-- The state chart of every word is an isometry. -/
theorem chartS_isometry (X : Word (PLetter L.period)) : (chartS P words X)ᴴ * chartS P words X = 1 :=
  (linePaletteRealization P words).chart_isometry X

/-- **The chart of the state palette contains the range of the physical chart of a letter.** -/
theorem stateChartL_letter_range : ∀ a : PLetter L.period,
    stateChartL P words (.letter a) * ((stateChartL P words (.letter a))ᴴ * chartS P words (.letter a)) =
      chartS P words (.letter a)
  | some .even => by
    have hu : stateChartL P words (.letter (some .even)) * (stateChartL P words (.letter (some .even)))ᴴ = 1 :=
      ofEquiv_mul_adj_self _
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  | some (.odd o) => by
    have hu : stateChartL P words (.letter (some (.odd o))) * (stateChartL P words (.letter (some (.odd o))))ᴴ = 1 :=
      ofEquiv_mul_adj_self _
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  | some (.line r d) => by
    have e : stateChartL P words (.letter (some (.line r d))) * (stateChartL P words (.letter (some (.line r d))))ᴴ =
        chartS P words (.letter (some (.line r d))) * (chartS P words (.letter (some (.line r d))))ᴴ := by
      ext x y
      change (∑ u : Fin 1, (linePass P (r, d)).state x * star ((linePass P (r, d)).state y)) =
        ∑ u : Fin 1, (∑ v : Unit, (linePass P (r, d)).state x * (fun (_ : Unit) (_ : Fin 1) => (1 : ℂ)) v u) *
          star (∑ v : Unit, (linePass P (r, d)).state y * (fun (_ : Unit) (_ : Fin 1) => (1 : ℂ)) v u)
      simp
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, chartS_isometry, Matrix.mul_one]
  | none => by
    have e : stateChartL P words (.letter none) * (stateChartL P words (.letter none))ᴴ =
        chartS P words (.letter none) * (chartS P words (.letter none))ᴴ := by
      change codeIso P.atoms * (codeIso P.atoms)ᴴ =
        ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) * codeIso P.atoms) *
          ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) * codeIso P.atoms)ᴴ
      rw [Matrix.one_mul]
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, chartS_isometry, Matrix.mul_one]

/-- **The chart of the state palette contains the range of the physical chart of every word.** -/
theorem stateChartL_range_chartS : ∀ X : Word (PLetter L.period),
    stateChartL P words X * ((stateChartL P words X)ᴴ * chartS P words X) = chartS P words X
  | .empty => by
    change (1 : Matrix Unit Unit ℂ) * ((1 : Matrix Unit Unit ℂ)ᴴ * (1 : Matrix Unit Unit ℂ)) = 1
    simp
  | .letter a => stateChartL_letter_range P words a
  | .tensor X Y => by
    change (stateChartL P words X ⊗ₖ stateChartL P words Y) *
      ((stateChartL P words X ⊗ₖ stateChartL P words Y)ᴴ * (chartS P words X ⊗ₖ chartS P words Y)) =
      chartS P words X ⊗ₖ chartS P words Y
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, stateChartL_range_chartS X,
      stateChartL_range_chartS Y]

/-! ## The read projections -/

/-- **The read projection of a word** in state coordinates: the range projection of its physical chart. -/
def stateWordProj (X : Word (PLetter L.period)) : Mat (statePalette P words).dim X X :=
  (stateChartL P words X)ᴴ * (chartS P words X * (chartS P words X)ᴴ) * stateChartL P words X

/-- **The read projection of a letter** in state coordinates. -/
abbrev stateLetterProj (a : PLetter L.period) : Mat (statePalette P words).dim (.letter a) (.letter a) :=
  stateWordProj P words (.letter a)

/-- The state word projection of a tensor word is the Kronecker product of the projections of the
    two words. -/
theorem stateWordProj_tensor (X Y : Word (PLetter L.period)) :
    stateWordProj P words (.tensor X Y) = stateWordProj P words X ⊗ₖ stateWordProj P words Y := by
  change (stateChartL P words X ⊗ₖ stateChartL P words Y)ᴴ *
      ((chartS P words X ⊗ₖ chartS P words Y) * (chartS P words X ⊗ₖ chartS P words Y)ᴴ) *
      (stateChartL P words X ⊗ₖ stateChartL P words Y) = _
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  rfl

/-- The state word projection of the empty word is the identity. -/
theorem stateWordProj_empty : stateWordProj P words .empty = 1 := by
  change (1 : Matrix Unit Unit ℂ)ᴴ * ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ) *
    (1 : Matrix Unit Unit ℂ) = 1
  simp

/-- The state word projection is idempotent. -/
theorem stateWordProj_idem (X : Word (PLetter L.period)) :
    stateWordProj P words X * stateWordProj P words X = stateWordProj P words X :=
  sandwich_idem _ _ (stateChartL_range_chartS P words X) (chartS_isometry P words X)

/-- The read projection of a letter whose state chart has the range of its physical chart is the identity. -/
theorem stateLetterProj_eq_one (a : PLetter L.period)
    (h : stateChartL P words (.letter a) * (stateChartL P words (.letter a))ᴴ =
      chartS P words (.letter a) * (chartS P words (.letter a))ᴴ) : stateLetterProj P words a = 1 := by
  have hi : (stateChartL P words (.letter a))ᴴ * stateChartL P words (.letter a) = 1 := stateIota_iso P words a
  change (stateChartL P words (.letter a))ᴴ * (chartS P words (.letter a) * (chartS P words (.letter a))ᴴ) *
    stateChartL P words (.letter a) = 1
  rw [← h, ← Matrix.mul_assoc, hi, Matrix.one_mul, hi]

/-- The read projection of the strand is the identity. -/
theorem stateLetterProj_even : stateLetterProj P words (some .even) = 1 := by
  refine stateLetterProj_eq_one P words _ ?_
  have hu : stateChartL P words (.letter (some .even)) * (stateChartL P words (.letter (some .even)))ᴴ = 1 :=
    ofEquiv_mul_adj_self _
  rw [hu]
  change (1 : Matrix (Fin L.order) (Fin L.order) ℂ) =
    ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ))ᴴ
  simp

/-- The read projection of a line is the identity. -/
theorem stateLetterProj_line (r : Fin L.period) (d : Bool) : stateLetterProj P words (some (.line r d)) = 1 := by
  refine stateLetterProj_eq_one P words _ ?_
  ext x y
  change (∑ u : Fin 1, (linePass P (r, d)).state x * star ((linePass P (r, d)).state y)) =
    ∑ u : Fin 1, (∑ v : Unit, (linePass P (r, d)).state x * (fun (_ : Unit) (_ : Fin 1) => (1 : ℂ)) v u) *
      star (∑ v : Unit, (linePass P (r, d)).state y * (fun (_ : Unit) (_ : Fin 1) => (1 : ℂ)) v u)
  simp

/-! ## The sandwich of the generators -/

/-! ## The split of an odd strand -/

/-- **The split reads as an isometry** in the physical palette: the class copy. -/
theorem palette_split_isometry (o : Bool) (hk : RoleParity (CompiledRole.split o : CompiledRole L.period W)) :
    ((palette P words).read (PalGen.role (.split o) hk))ᴴ * (palette P words).read (PalGen.role (.split o) hk) =
      1 := by
  rw [read_split]
  exact submatrix_isometry _ classCopy_isometry _ _

/-- **The split followed by its adjoint is the read projection of its input word.** -/
theorem statePaletteGen_split_gram (o : Bool) (hk : RoleParity (CompiledRole.split o : CompiledRole L.period W)) :
    ((statePalette P words).read (statePaletteGen P words (PalGen.role (.split o) hk)))ᴴ *
        (statePalette P words).read (statePaletteGen P words (PalGen.role (.split o) hk)) =
      stateWordProj P words (roleWord (CompiledRole.split o : CompiledRole L.period W).input) :=
  sandwich_gram
    (stateChartL P words (roleWord (CompiledRole.output words (CompiledRole.split o : CompiledRole L.period W))))
    (chartS P words (roleWord (CompiledRole.output words (CompiledRole.split o : CompiledRole L.period W))))
    ((palette P words).read (PalGen.role (.split o) hk))
    (stateChartL P words (roleWord (CompiledRole.split o : CompiledRole L.period W).input))
    (chartS P words (roleWord (CompiledRole.split o : CompiledRole L.period W).input))
    (stateChartL_range_chartS P words _) (chartS_isometry P words _) (palette_split_isometry P words o hk)

/-- Conjugating a Kronecker product with the unit matrix by the right unitor of the index type gives back the
matrix. -/
theorem ofEquiv_prodUnique_conj {α : Type} [Fintype α] [DecidableEq α] (N : Matrix α α ℂ) :
    ofEquiv (Equiv.prodUnique α Unit) * (N ⊗ₖ (1 : Matrix Unit Unit ℂ)) * (ofEquiv (Equiv.prodUnique α Unit))ᴴ =
      N := by
  rw [ofEquiv_mul, ofEquiv_adj, mul_ofEquiv]
  ext i j
  simp

/-- The Gram matrix of an isometry followed by a matrix and a reindexing. -/
theorem gram_isometry_comp {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β]
    (V : Matrix γ β ℂ)
    (S : Matrix β α ℂ) (T : Matrix α δ ℂ) (hV : Vᴴ * V = 1) :
    (V * S * T)ᴴ * (V * S * T) = Tᴴ * (Sᴴ * S) * T := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

/-- The Gram matrix of a map on a word followed by the empty word, conjugated by the right unitor. -/
theorem conj_gram_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (S : Matrix β (α × Unit) ℂ)
    (N : Matrix α α ℂ) (h : Sᴴ * S = N ⊗ₖ (1 : Matrix Unit Unit ℂ)) :
    ((ofEquiv (Equiv.prodUnique α Unit))ᴴ)ᴴ * (Sᴴ * S) * (ofEquiv (Equiv.prodUnique α Unit))ᴴ = N := by
  rw [h, conjTranspose_conjTranspose, ofEquiv_prodUnique_conj]

/-- **The split of an odd strand followed by its adjoint is the read projection of the odd strand**, as a diagram of
the enlarged record palette. -/
theorem splitDiag_gram (Pz : (statePalette P words).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))) (o : Bool) :
    ((recordPaletteX P words Pz).read' (splitDiag L words o))ᴴ *
        (recordPaletteX P words Pz).read' (splitDiag L words o) =
      stateLetterProj P words (some (CompiledLetter.odd o)) := by
  have hg : ((statePalette P words).read (statePaletteGen P words (PalGen.role (.split o) trivial)))ᴴ *
      (statePalette P words).read (statePaletteGen P words (PalGen.role (.split o) trivial)) =
      stateWordProj P words (.tensor (.letter (some (CompiledLetter.odd o))) .empty) :=
    statePaletteGen_split_gram P words o trivial
  rw [stateWordProj_tensor, stateWordProj_empty] at hg
  have hV : ((recordPaletteX P words Pz).read' (.tensor (.id (.letter (some (CompiledLetter.odd o))))
      (.unitR (.letter (some CompiledLetter.even)))))ᴴ *
      (recordPaletteX P words Pz).read' (.tensor (.id (.letter (some (CompiledLetter.odd o))))
        (.unitR (.letter (some CompiledLetter.even)))) = 1 := by
    change ((1 : Matrix _ _ ℂ) ⊗ₖ ofEquiv _)ᴴ * ((1 : Matrix _ _ ℂ) ⊗ₖ ofEquiv _) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, ofEquiv_adj_mul_self,
      one_kronecker_one]
  refine (gram_isometry_comp _ _ _ hV).trans ?_
  exact conj_gram_eq _ _ hg


/-! ## The read projection of an odd strand in the record palette -/

variable {P words}

/-- **The read projection of an odd strand in the record palette at refined tags**: the split of the odd strand
followed by its adjoint, one diagram of the enlarged record palette. -/
def recordZReadProjX (Z : ZChart P words) (o : Bool) :
    Mat (recordZPalette P words Z).dim (.letter (some (CompiledLetter.odd o)))
      (.letter (some (CompiledLetter.odd o))) :=
  (recordZPalette P words Z).read' (X := .letter (some (CompiledLetter.odd o)))
    (Y := .letter (some (CompiledLetter.odd o))) (.gen (.comp (splitDiag L words o) (.adjoint (splitDiag L words o))))

/-- The read projection of an odd strand at refined tags is real for the record legs. -/
theorem recordZReadProjX_real (Z : ZChart P words) (o : Bool) :
    TypedRecord.CodeLegs.RReal (F := recordZPalette P words Z) (recordZReadProjX Z o) :=
  ⟨1, _, (one_smul ℂ _).symm⟩

/-- A compression by a coisometry keeps idempotents. -/
theorem compress_idem {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (C : Matrix α β ℂ) (T : Matrix α α ℂ)
    (hC : C * Cᴴ = 1) (hT : T * T = T) : Cᴴ * T * C * (Cᴴ * T * C) = Cᴴ * T * C := by
  calc Cᴴ * T * C * (Cᴴ * T * C) = Cᴴ * T * (C * Cᴴ) * T * C := by simp only [Matrix.mul_assoc]
    _ = Cᴴ * (T * T) * C := by rw [hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Cᴴ * T * C := by rw [hT]

/-- The read projection of an odd strand at refined tags is idempotent. -/
theorem recordZReadProjX_idem (Z : ZChart P words) (o : Bool) :
    recordZReadProjX Z o * recordZReadProjX Z o = recordZReadProjX Z o :=
  compress_idem (zChartX Z (.letter (some (CompiledLetter.odd o))))
    (((recordPaletteX P words Z.proj).read' (splitDiag L words o))ᴴ *
      (recordPaletteX P words Z.proj).read' (splitDiag L words o))
    (by
      change (1 : Matrix (Fin (stateDim P (some (CompiledLetter.odd o))))
        (Fin (stateDim P (some (CompiledLetter.odd o)))) ℂ) *
        (1 : Matrix (Fin (stateDim P (some (CompiledLetter.odd o))))
          (Fin (stateDim P (some (CompiledLetter.odd o)))) ℂ)ᴴ = 1
      rw [conjTranspose_one, Matrix.one_mul])
    (by rw [splitDiag_gram]; exact stateWordProj_idem P words _)

end SymPlGH.Evaluation.Ordinary.Palette
