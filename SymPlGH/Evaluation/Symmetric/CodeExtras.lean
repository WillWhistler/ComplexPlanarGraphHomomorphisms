module

public import SymPlGH.Evaluation.Symmetric.ExtensionFunctor
public import SymPlGH.Evaluation.Symmetric.CodeSectors

/-!
# Extras passed by the code

See Section 17. Extras of the odd side are literal matrices on
strand words that the code passes: the passage matrix of the code past the words commutes with each
extra (`CodeExtras.code_passes`, the naturality `(K ◁ g) ≫ β = β ≫ (g ▷ K)` read as matrices, with
the identity on the code word). Then the code range passes the extras (`codeRange_passesExtras`:
the passage absorbs the code idempotent on either side, `Ordinary.Palette.codePass_mul_code` and
`Ordinary.Palette.code_mul_codePass`), and so does every sector of a realization
of the literal code category (`CodeRealization.sector_passesExtras`): a sector is a retract of a
word in the code letter and its conjugate, the conjugate letter is isomorphic to the code letter,
and the central functor is monoidal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces CodeOpeningData SymPlGH.CompactOpening
open scoped Kronecker Matrix

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁) (Kin : Structural.CodeOpeningInput Φ.passage)

/-- The passage matrix of the code past a word of strands. -/
def codePass (W : Word Unit) : Word.Mat F₁.dim (.tensor Structural.pair W) (.tensor W Structural.pair) :=
  Obj.read (β_ (codeRange Φ Kin) (strictWord Φ W)).hom.hom.f

variable {Φ Kin} in
/-- The passage matrix of the code absorbs the code projection on its input. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.Palette.codePass_mul_code (B : Word Unit) :
    codePass Φ Kin B * (Kin.code ⊗ₖ (1 : Matrix (Word.Index F₁.dim B) (Word.Index F₁.dim B) ℂ)) =
      codePass Φ Kin B := by
  have hw : Obj.read (wordP (F₁ := F₁) B) = 1 := by rw [wordP_eq]; rfl
  have h := congrArg Obj.read (Karoubi.p_comp (β_ (codeRange Φ Kin) (strictWord Φ B)).hom.hom)
  rw [Obj.read_comp] at h
  change codePass Φ Kin B * (Kin.code ⊗ₖ Obj.read (wordP (F₁ := F₁) B)) = _ at h
  rwa [hw] at h

variable {Φ Kin} in
/-- The passage matrix of the code absorbs the code projection on its output. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.Palette.code_mul_codePass (A : Word Unit) :
    ((1 : Matrix (Word.Index F₁.dim A) (Word.Index F₁.dim A) ℂ) ⊗ₖ Kin.code) * codePass Φ Kin A =
      codePass Φ Kin A := by
  have hw : Obj.read (wordP (F₁ := F₁) A) = 1 := by rw [wordP_eq]; rfl
  have h := congrArg Obj.read (Karoubi.comp_p (β_ (codeRange Φ Kin) (strictWord Φ A)).hom.hom)
  rw [Obj.read_comp] at h
  change (Obj.read (wordP (F₁ := F₁) A) ⊗ₖ Kin.code) * codePass Φ Kin A = _ at h
  rwa [hw] at h

/-- **Extras passed by the code**: literal matrices on strand words commuting with the passage
matrix of the code. -/
structure CodeExtras where
  E : Word Unit → Word Unit → Type
  t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y
  code_passes : ∀ {X Y : Word Unit} (g : E X Y),
    codePass Φ Kin Y *
        ((1 : Matrix (Word.Index F₁.dim Structural.pair) (Word.Index F₁.dim Structural.pair) ℂ) ⊗ₖ t g) =
      (t g ⊗ₖ (1 : Matrix (Word.Index F₁.dim Structural.pair) (Word.Index F₁.dim Structural.pair) ℂ)) *
        codePass Φ Kin X

variable {Φ Kin}

/-- **The code range passes the extras.** -/
theorem codeRange_passesExtras (X : CodeExtras Φ Kin) :
    PassesExtras (Φ := Φ) (E := X.E) (t := X.t) (codeRange Φ Kin) := by
  intro A B e
  have hsrc := Ordinary.Palette.codePass_mul_code (Φ := Φ) (Kin := Kin) B
  have htgt := Ordinary.Palette.code_mul_codePass (Φ := Φ) (Kin := Kin) A
  unfold Passes
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change codePass Φ Kin B * (Kin.code ⊗ₖ X.t e) =
    (X.t e ⊗ₖ Kin.code) * codePass Φ Kin A
  calc codePass Φ Kin B * (Kin.code ⊗ₖ X.t e)
      = (codePass Φ Kin B *
          (Kin.code ⊗ₖ (1 : Matrix (Word.Index F₁.dim B) (Word.Index F₁.dim B) ℂ))) *
          ((1 : Matrix (Word.Index F₁.dim Structural.pair) (Word.Index F₁.dim Structural.pair) ℂ) ⊗ₖ
            X.t e) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = (X.t e ⊗ₖ (1 : Matrix (Word.Index F₁.dim Structural.pair)
          (Word.Index F₁.dim Structural.pair) ℂ)) *
          (((1 : Matrix (Word.Index F₁.dim A) (Word.Index F₁.dim A) ℂ) ⊗ₖ Kin.code) *
            codePass Φ Kin A) := by
        rw [hsrc, htgt]
        exact X.code_passes e
    _ = (X.t e ⊗ₖ Kin.code) * codePass Φ Kin A := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

namespace CodeRealization

variable {n : ℕ} {x₀ : Fin n} (R : CodeRealization Φ Kin n x₀) (X : CodeExtras Φ Kin)

/-- **Every sector of a realization of the literal code category passes the extras.** -/
theorem sector_passesExtras (A : CodeCategory n x₀) :
    PassesExtras (Φ := Φ) (E := X.E) (t := X.t) ((centralImage R.J).obj A) := by
  have hcode : PassesExtras (Φ := Φ) (E := X.E) (t := X.t) (codeRange Φ Kin) :=
    codeRange_passesExtras X
  have hword : ∀ W : Word Bool,
      PassesExtras (Φ := Φ) (E := X.E) (t := X.t) ((centralImage R.J).obj (codeWordObject W)) := by
    intro W
    induction W with
    | empty =>
      exact passesExtras_of_iso (Φ := Φ) (E := X.E) (t := X.t) (Y := (centralImage R.J).obj (codeWordObject .empty))
        (Y' := 𝟙_ Φ.Ranges) ((centralImage R.J).mapIso codeWordEmptyIso ≪≫
        (Functor.Monoidal.εIso _).symm) (passesExtras_unit (Φ := Φ) (E := X.E) (t := X.t))
    | letter c =>
      cases c
      · exact passesExtras_of_iso (Φ := Φ) (E := X.E) (t := X.t) (Y := (centralImage R.J).obj (codeWordObject (.letter false)))
          (Y' := codeRange Φ Kin) ((centralImage R.J).mapIso codeBarIso ≪≫ R.codeIso) hcode
      · exact passesExtras_of_iso (Φ := Φ) (E := X.E) (t := X.t) (Y := (centralImage R.J).obj (codeWordObject (.letter true)))
          (Y' := codeRange Φ Kin) R.codeIso hcode
    | tensor W₁ W₂ h₁ h₂ =>
      exact passesExtras_of_iso (Φ := Φ) (E := X.E) (t := X.t) (Y := (centralImage R.J).obj (codeWordObject (.tensor W₁ W₂)))
        (Y' := (centralImage R.J).obj (codeWordObject W₁) ⊗ (centralImage R.J).obj (codeWordObject W₂))
        ((centralImage R.J).mapIso (codeWordTensorIso W₁ W₂) ≪≫
        (Functor.Monoidal.μIso _ _ _).symm) (passesExtras_tensor (Φ := Φ) (E := X.E) (t := X.t) h₁ h₂)
  have hA : PassesExtras (Φ := Φ) (E := X.E) (t := X.t)
      ((centralImage R.J).obj (codeWordObject A.obj.X.word)) := hword _
  intro A₁ B₁ e
  exact passesExtras_of_retract (Φ := Φ) (E := X.E) (t := X.t) (Y := (centralImage R.J).obj A)
    (Y' := (centralImage R.J).obj (codeWordObject A.obj.X.word)) ((centralImage R.J).map (toCodeWord A))
    ((centralImage R.J).map (fromCodeWord A))
    (by rw [← CategoryTheory.Functor.map_comp, toCodeWord_fromCodeWord, CategoryTheory.Functor.map_id])
    hA e

end CodeRealization

end SymPlGH.Evaluation.Symmetric
