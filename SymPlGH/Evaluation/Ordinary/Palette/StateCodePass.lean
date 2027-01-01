module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteMaps
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodeCross
public import SymPlGH.Evaluation.Symmetric.CodeOpening

/-!
# The passage of the code past the code is the braiding of the code range

Theorem 17.5 and Lemmas 17.6, 17.7 and 17.16 and
Lemma 17.15. Let a typed family of the code alphabet of an ordinary sheet pass the pair past the pair by the
cabled four-cycle, and let a code opening input have the code projection `P_K`. The code range `(V V, P_K)`
with the extras is the range of the code letter of the palette with field lines on states (`codeRangeIso`,
a unitary whose matrix is `P_K`). Through it, the reading of the passage of the code past the code in the
ranges with the extras is the braiding of the code range with itself (`stateAmbient_codePass`): both read
as `(P_K ⊗ P_K) c (P_K ⊗ P_K)` with `c` the crossing of the pair past the pair
(`crossPairM_eq_crossing`).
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

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The compression of a sandwich of compressions by an isometry `c` and its square: the reading of a
generator of the palette on the code letter twice, between the ranges of the code. -/
theorem code_compress_read (c : Matrix α β ℂ) (hc : cᴴ * c = 1) (H : Matrix (α × α) (α × α) ℂ) :
    ((1 * ((c ⊗ₖ c) * (c ⊗ₖ c)ᴴ)) *
        ((c ⊗ₖ c) * ((c ⊗ₖ c)ᴴ * ((((1 : Matrix α α ℂ) * c) ⊗ₖ ((1 : Matrix α α ℂ) * c)) *
          ((c ⊗ₖ c)ᴴ * H * (c ⊗ₖ c)) * (((1 : Matrix α α ℂ) * c) ⊗ₖ ((1 : Matrix α α ℂ) * c))ᴴ) * (c ⊗ₖ c)) *
          (c ⊗ₖ c)ᴴ)) * (1 * ((c * cᴴ) ⊗ₖ (c * cᴴ))) =
      ((c * cᴴ) ⊗ₖ (c * cᴴ)) * H * ((c * cᴴ) ⊗ₖ (c * cᴴ)) := by
  have iso : (c ⊗ₖ c)ᴴ * (c ⊗ₖ c) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hc, Matrix.one_kronecker_one]
  have proj : (c * cᴴ) ⊗ₖ (c * cᴴ) = (c ⊗ₖ c) * (c ⊗ₖ c)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have cancel : ∀ A : Matrix (α × α) (β × β) ℂ, A * (c ⊗ₖ c)ᴴ * (c ⊗ₖ c) = A := fun A => by
    rw [Matrix.mul_assoc, iso, Matrix.mul_one]
  simp only [Matrix.one_mul, proj]
  simp only [← Matrix.mul_assoc, cancel]

/-- A braiding cut down by a projection on both sides, with its projected input and output. -/
theorem proj_cross_read {γ : Type} [Fintype γ] (Q c K₂ H : Matrix γ γ ℂ) (hQ : Q * Q = Q) (hK : K₂ = Q)
    (hcH : c = H) : (Q * ((K₂ * (c * K₂)) * K₂)) * Q = Q * H * Q := by
  have hQ' : ∀ {δ : Type} [Fintype δ] (Y : Matrix γ δ ℂ), Q * (Q * Y) = Q * Y := fun Y => by
    rw [← Matrix.mul_assoc, hQ]
  rw [hK, hcH]
  simp only [Matrix.mul_assoc, hQ, hQ']

/-- The square of an idempotent is idempotent. -/
theorem kron_self_idem (Q : Matrix α α ℂ) (h : Q * Q = Q) : (Q ⊗ₖ Q) * (Q ⊗ₖ Q) = Q ⊗ₖ Q := by
  rw [← Matrix.mul_kronecker_mul, h]

end Matrices

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}

/-- The code projection lies in the extended span. -/
theorem codePK_mem_ext : codePK P.atoms ∈ (lineExtAlph P words).homSpan pair pair :=
  code_mem_ext P words (code_mem _ _)

/-- The code projection is idempotent, in the form `P * P * P = P`. -/
theorem codePK_triple : codePK P.atoms * codePK P.atoms * codePK P.atoms = codePK P.atoms := by
  rw [(codePK_proj P.atoms).idempotent, (codePK_proj P.atoms).idempotent]

/-- The projection of the code range with the extras reads as the code projection. -/
theorem codeRange_read_p (hK : Kin.code = codePK P.atoms) :
    Obj.read ((rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj (codeRange Φ Kin)).obj.p =
      codePK P.atoms :=
  hK

/-- The code range with the extras onto the range of the code letter: the code projection. -/
def codeRangeHom (hK : Kin.code = codePK P.atoms) :
    (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj (codeRange Φ Kin) ⟶
      (stateAmbientReading P words).w (.letter none) :=
  ObjectProperty.homMk ⟨Obj.ofMem (X := ⟨pair⟩) (Y := ⟨pair⟩) (codePK P.atoms) (codePK_mem_ext P words), by
    apply Obj.read_injective
    refine (congrArg (fun x : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ =>
      codePK P.atoms * codePK P.atoms * x) (codeRange_read_p P words hK)).trans ?_
    exact codePK_triple P⟩

/-- The range of the code letter onto the code range with the extras: the code projection. -/
def codeRangeInv (hK : Kin.code = codePK P.atoms) :
    (stateAmbientReading P words).w (.letter none) ⟶
      (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj (codeRange Φ Kin) :=
  ObjectProperty.homMk ⟨Obj.ofMem (X := ⟨pair⟩) (Y := ⟨pair⟩) (codePK P.atoms) (codePK_mem_ext P words), by
    apply Obj.read_injective
    refine (congrArg (fun x : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ =>
      x * codePK P.atoms * codePK P.atoms) (codeRange_read_p P words hK)).trans ?_
    exact codePK_triple P⟩

/-- **The code range with the extras is the range of the code letter**, by the code projection. -/
def codeRangeIso (hK : Kin.code = codePK P.atoms) :
    (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).obj (codeRange Φ Kin) ≅
      (stateAmbientReading P words).w (.letter none) where
  hom := codeRangeHom P words hK
  inv := codeRangeInv P words hK
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    refine Eq.trans ?_ (codeRange_read_p P words hK).symm
    exact (codePK_proj P.atoms).idempotent
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact (codePK_proj P.atoms).idempotent

/-- The identification of the code ranges is unitary. -/
theorem codeRangeIso_unitary (hK : Kin.code = codePK P.atoms) :
    (extRangeDagger (lineExtAlph P words)).adjoint (codeRangeIso P words hK).hom = (codeRangeIso P words hK).inv := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact (codePK_proj P.atoms).hermitian

local notation "κ" => (Word.letter (none : PLetter L.period))

/-- **The passage of the code past the code is the braiding of the code range** Lemmas 17.6 and 17.7;
Theorem 17.5 and Lemma 17.15: read in the ranges with the extras and carried to the code range with the extras by the
code projection, the passage of the code letter past itself is the braiding of the code range with itself,
`(P_K ⊗ P_K) c (P_K ⊗ P_K)` with `c` the crossing of the pair past the pair. -/
theorem stateAmbient_codePass (hK : Kin.code = codePK P.atoms)
    (hc : Φ.passage.c pair pair = crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) pair pair) :
    ((stateAmbientReading P words).e κ κ).inv ≫ (stateAmbientReading P words).G (statePassage P words κ) ≫
        ((stateAmbientReading P words).e κ κ).hom =
      ((codeRangeIso P words hK).inv ⊗ₘ (codeRangeIso P words hK).inv) ≫
        ((Functor.Monoidal.μIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)
            (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫
          (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ).map
            (β_ (codeRange Φ Kin) (codeRange Φ Kin)).hom ≫
          (Functor.Monoidal.μIso (rangeInclusion (LineExtra P words) (lineExtraMat P words) Φ)
            (codeRange Φ Kin) (codeRange Φ Kin)).inv) ≫
        ((codeRangeIso P words hK).hom ⊗ₘ (codeRangeIso P words hK).hom) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  have hK₂ := congrArg (fun x : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ => x ⊗ₖ x) hK
  have hcH : Φ.passage.c pair pair = crossPairM P.tri :=
    hc.trans (crossPairM_eq_crossing P.tri (codePK P.atoms)).symm
  exact (code_compress_read (codeIso P.atoms) (codeIso_isometry P.atoms) (crossPairM P.tri)).trans
    (proj_cross_read _ _ _ _ (kron_self_idem _ (codePK_proj P.atoms).idempotent) hK₂ hcH).symm

end SymPlGH.Evaluation.Ordinary.Palette
