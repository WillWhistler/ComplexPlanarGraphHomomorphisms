module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRoleForms
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The readings at the cut of the coupons from two letters to one and to two

For a role `h : S → T` the matrix `i_T h i_S^*` between the whole words is used, and tensor products
concatenate charts (Lemmas 17.20 and 17.27).

A generator of the palette between the right-nested words of two letters and of one letter, read as a map `g` from
the tensor product of the letters after regrouping by the unitors (`gen21_read`), reads at the cut as `g` conjugated
by the inclusions and the projections of the ranges of the letters (`conjAt21`, `cut_form_21`, from the pure monoidal
identity `form21_coherence`); likewise for a generator between words of two letters (`gen22_read`, `conjAt22`,
`cut_form_22`, `form22_coherence`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}

/-- **A generator from two letters to one, regrouped by the unitors, determines its reading.** -/
theorem gen21_read {X Y Z : Word (PLetter L.period)}
    (g : (statePalette P words).Gen (.tensor X (.tensor Y .empty)) (.tensor Z .empty))
    (h : R.w X ⊗ R.w Y ⟶ R.w Z)
    (hg : (R.e X Y).inv ≫ R.diag (fun g => stateGenH P words g) (.comp (.adjoint (.tensor (.id X) (.unitR Y)))
      (.comp (.gen g) (.unitR Z))) = h) :
    R.G (stateGenH P words g) = (R.e X (.tensor Y .empty)).hom ≫ (R.w X ◁ (wordOneIso R Y).hom) ≫ h ≫
      (wordOneIso R Z).inv := by
  rw [← hg]
  simp only [GeneratedReading.diag]
  change _ = (R.e X (.tensor Y .empty)).hom ≫ (R.w X ◁ (wordOneIso R Y).hom) ≫ ((R.e X Y).inv ≫
    d.adjoint ((R.e X (.tensor Y .empty)).hom ≫ (𝟙 (R.w X) ⊗ₘ (wordOneIso R Y).hom) ≫ (R.e X Y).inv) ≫
      R.G (stateGenH P words g) ≫ (wordOneIso R Z).hom) ≫ (wordOneIso R Z).inv
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  rw [d.adjoint_comp, d.adjoint_comp, he, R.e_unitary, id_tensorHom, d.adjoint_whiskerLeft, adjoint_wordOneIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **A generator between words of two letters, regrouped by the unitors, determines its reading.** -/
theorem gen22_read {X Y Z V : Word (PLetter L.period)}
    (g : (statePalette P words).Gen (.tensor X (.tensor Y .empty)) (.tensor Z (.tensor V .empty)))
    (h : R.w X ⊗ R.w Y ⟶ R.w Z ⊗ R.w V)
    (hg : (R.e X Y).inv ≫ R.diag (fun g => stateGenH P words g) (.comp (.adjoint (.tensor (.id X) (.unitR Y)))
      (.comp (.gen g) (.tensor (.id Z) (.unitR V)))) ≫ (R.e Z V).hom = h) :
    R.G (stateGenH P words g) = (R.e X (.tensor Y .empty)).hom ≫ (R.w X ◁ (wordOneIso R Y).hom) ≫ h ≫
      (R.w Z ◁ (wordOneIso R V).inv) ≫ (R.e Z (.tensor V .empty)).inv := by
  rw [← hg]
  simp only [GeneratedReading.diag]
  change _ = (R.e X (.tensor Y .empty)).hom ≫ (R.w X ◁ (wordOneIso R Y).hom) ≫ ((R.e X Y).inv ≫
    (d.adjoint ((R.e X (.tensor Y .empty)).hom ≫ (𝟙 (R.w X) ⊗ₘ (wordOneIso R Y).hom) ≫ (R.e X Y).inv) ≫
      R.G (stateGenH P words g) ≫ (R.e Z (.tensor V .empty)).hom ≫ (𝟙 (R.w Z) ⊗ₘ (wordOneIso R V).hom) ≫
        (R.e Z V).inv) ≫ (R.e Z V).hom) ≫ (R.w Z ◁ (wordOneIso R V).inv) ≫ (R.e Z (.tensor V .empty)).inv
  have he : ∀ X Y : Word (PLetter L.period), d.adjoint (R.e X Y).inv = (R.e X Y).hom := fun X Y => by
    rw [← R.e_unitary, d.adjoint_adjoint]
  rw [d.adjoint_comp, d.adjoint_comp, he, R.e_unitary, id_tensorHom, id_tensorHom, d.adjoint_whiskerLeft,
    adjoint_wordOneIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coherence of the two-input coupon readings at the cut. -/
theorem input2_coherence {b z tb B Z TB : C} (ezb : tb ≅ b ⊗ z) (e0 : z ≅ 𝟙_ C) (eZB : TB ≅ B ⊗ Z)
    (eO : Z ≅ 𝟙_ C) (i₂ : b ⟶ B) :
    (ezb.hom ≫ (i₂ ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZB.inv) ≫ eZB.hom ≫ (B ◁ eO.hom) ≫ (ρ_ B).hom =
      ezb.hom ≫ (b ◁ e0.hom) ≫ (ρ_ b).hom ≫ i₂ := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]

/-- The coherence of the one-output coupon readings at the cut. -/
theorem output1_coherence {c z tc Cc Z TC : C} (ezc : tc ≅ c ⊗ z) (e0 : z ≅ 𝟙_ C) (eZC : TC ≅ Cc ⊗ Z)
    (eO : Z ≅ 𝟙_ C) (o : Cc ⟶ c) :
    ((ρ_ Cc).inv ≫ (Cc ◁ eO.inv) ≫ eZC.inv) ≫ eZC.hom ≫ (o ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ezc.inv =
      o ≫ (ρ_ c).inv ≫ (c ◁ e0.inv) ≫ ezc.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]

/-- **The coherence of a map from two letters to one through the ranges.** -/
theorem form21_coherence {a b c z tb tt tc A B Cc Z TB TT TC : C} (ett : tt ≅ a ⊗ tb) (ezb : tb ≅ b ⊗ z)
    (e0 : z ≅ 𝟙_ C) (ezc : tc ≅ c ⊗ z) (eTT : TT ≅ A ⊗ TB) (eZB : TB ≅ B ⊗ Z) (eO : Z ≅ 𝟙_ C)
    (eZC : TC ≅ Cc ⊗ Z) (i₁ : a ⟶ A) (i₂ : b ⟶ B) (o : Cc ⟶ c) (g : A ⊗ B ⟶ Cc) :
    (ett.hom ≫ (i₁ ⊗ₘ (ezb.hom ≫ (i₂ ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZB.inv)) ≫ eTT.inv) ≫
        (eTT.hom ≫ (A ◁ (eZB.hom ≫ (B ◁ eO.hom) ≫ (ρ_ B).hom)) ≫ g ≫ (ρ_ Cc).inv ≫ (Cc ◁ eO.inv) ≫ eZC.inv) ≫
          eZC.hom ≫ (o ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ezc.inv =
      ett.hom ≫ (a ◁ (ezb.hom ≫ (b ◁ e0.hom) ≫ (ρ_ b).hom)) ≫ ((i₁ ⊗ₘ i₂) ≫ g ≫ o) ≫ (ρ_ c).inv ≫
        (c ◁ e0.inv) ≫ ezc.inv := by
  have p2 := output1_coherence ezc e0 eZC eO o
  simp only [Category.assoc] at p2 ⊢
  rw [p2]
  simp only [Iso.inv_hom_id_assoc]
  congr 1
  rw [← id_tensorHom A, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [input2_coherence ezb e0 eZB eO i₂, ← id_tensorHom a, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  simp only [Category.assoc]

/-- **The coherence of a map between two letters through the ranges.** -/
theorem form22_coherence {a b c e z tb tt tc tu A B Cc E Z TB TT TC TU : C} (ett : tt ≅ a ⊗ tb)
    (ezb : tb ≅ b ⊗ z) (e0 : z ≅ 𝟙_ C) (etu : tu ≅ c ⊗ tc) (ezc : tc ≅ e ⊗ z) (eTT : TT ≅ A ⊗ TB)
    (eZB : TB ≅ B ⊗ Z) (eO : Z ≅ 𝟙_ C) (eTU : TU ≅ Cc ⊗ TC) (eZC : TC ≅ E ⊗ Z) (i₁ : a ⟶ A) (i₂ : b ⟶ B)
    (o₁ : Cc ⟶ c) (o₂ : E ⟶ e) (g : A ⊗ B ⟶ Cc ⊗ E) :
    (ett.hom ≫ (i₁ ⊗ₘ (ezb.hom ≫ (i₂ ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZB.inv)) ≫ eTT.inv) ≫
        (eTT.hom ≫ (A ◁ (eZB.hom ≫ (B ◁ eO.hom) ≫ (ρ_ B).hom)) ≫ g ≫
          (Cc ◁ ((ρ_ E).inv ≫ (E ◁ eO.inv) ≫ eZC.inv)) ≫ eTU.inv) ≫
          eTU.hom ≫ (o₁ ⊗ₘ (eZC.hom ≫ (o₂ ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ezc.inv)) ≫ etu.inv =
      ett.hom ≫ (a ◁ (ezb.hom ≫ (b ◁ e0.hom) ≫ (ρ_ b).hom)) ≫ ((i₁ ⊗ₘ i₂) ≫ g ≫ (o₁ ⊗ₘ o₂)) ≫
        (c ◁ ((ρ_ e).inv ≫ (e ◁ e0.inv) ≫ ezc.inv)) ≫ etu.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have p2 : Cc ◁ ((ρ_ E).inv ≫ E ◁ eO.inv ≫ eZC.inv) ≫ (o₁ ⊗ₘ (eZC.hom ≫ (o₂ ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ezc.inv)) =
      (o₁ ⊗ₘ o₂) ≫ c ◁ ((ρ_ e).inv ≫ e ◁ e0.inv ≫ ezc.inv) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom c, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    congr 1
    have := output1_coherence ezc e0 eZC eO o₂
    simpa only [Category.assoc] using this
  rw [reassoc_of% p2]
  congr 1
  rw [← id_tensorHom A, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [input2_coherence ezb e0 eZB eO i₂, ← id_tensorHom a, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  simp only [Category.assoc]

end Coherence

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))

open scoped Notation.PD_PW

/-- **A map from two letters to one of the reading, read in the ranges of letters equal to them.** -/
def conjAt21 (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀)
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ Rd.w (.letter (some d₀))) :
    (cutReadingB pd Rd).w (.letter (some c₁)) ⊗ (cutReadingB pd Rd).w (.letter (some c₂)) ⟶
      (cutReadingB pd Rd).w (.letter (some c₀)) := by
  subst h₀ h₁ h₂
  exact (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ g ≫ cutOut pd Rd c₀

/-- **A map between two letters of the reading, read in the ranges of letters equal to them.** -/
def conjAt22 (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (c₃ d₃ : CompiledLetter Lf.period) (h₃ : c₃ = d₃) (c₄ d₄ : CompiledLetter Lf.period) (h₄ : c₄ = d₄)
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ Rd.w (.letter (some d₃)) ⊗ Rd.w (.letter (some d₄))) :
    (cutReadingB pd Rd).w (.letter (some c₁)) ⊗ (cutReadingB pd Rd).w (.letter (some c₂)) ⟶
      (cutReadingB pd Rd).w (.letter (some c₃)) ⊗ (cutReadingB pd Rd).w (.letter (some c₄)) := by
  subst h₁ h₂ h₃ h₄
  exact (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ g ≫ (cutOut pd Rd c₃ ⊗ₘ cutOut pd Rd c₄)

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **A generator from two letters to one reads at the cut as its map conjugated in the ranges**, between the
readings of the words of two letters and one letter. -/
theorem cut_form_21 (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period)
    (h₂ : c₂ = d₂) (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀)
    (gen : (statePalette (PD) (PW)).Gen (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty))
      (.tensor (.letter (some d₀)) .empty))
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ Rd.w (.letter (some d₀)))
    (hg : (Rd.e _ _).inv ≫ Rd.diag (fun g => stateGenH (PD) (PW) g) (.comp (.adjoint (.tensor (.id _) (.unitR _)))
      (.comp (.gen gen) (.unitR _))) = g)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))) =
      Rd.w (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty)))
    (e2 : Rd.w (.tensor (.letter (some d₀)) .empty) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c₀)) .empty))) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) ≫ eqToHom e1 ≫
          Rd.G (stateGenH (PD) (PW) gen) ≫ eqToHom e2 ≫
            Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
              (.tensor (.letter (some c₀)) .empty) =
      ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ ((cutReadingB pd Rd).e _ _ ≪≫
          whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _)).hom ≫
        conjAt21 pd Rd c₁ d₁ h₁ c₂ d₂ h₂ c₀ d₀ h₀ g ≫
        ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _).inv := by
  subst h₀ h₁ h₂
  have hi : Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) ≫ eqToHom e1 =
        wordInclC pd Rd (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))
          ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫ Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z)
      (Palette.stateZRealization_expands pd.Z) (.tensor (.letter (some c₀)) .empty) =
        wordOutC pd Rd (.tensor (.letter (some c₀)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have hc : conjAt21 pd Rd c₁ c₁ rfl c₂ c₂ rfl c₀ c₀ rfl g =
      (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ g ≫ cutOut pd Rd c₀ := rfl
  rw [← Category.assoc, hi, ho, Palette.gen21_read gen g hg, hc,
    wordInclC_tensor pd Rd (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty) (Option.some_ne_none _)
      ⟨Option.some_ne_none _, trivial⟩,
    wordInclC_tensor pd Rd (.letter (some c₂)) .empty (Option.some_ne_none _) trivial, wordInclC_empty,
    wordInclC_letter, wordInclC_letter,
    wordOutC_tensor pd Rd (.letter (some c₀)) .empty (Option.some_ne_none _) trivial, wordOutC_empty,
    wordOutC_letter]
  simp only [Palette.wordOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  refine (form21_coherence ((cutReadingB pd Rd).e _ _) ((cutReadingB pd Rd).e _ _) (cutReadingB pd Rd).e₀
    ((cutReadingB pd Rd).e _ _) (Rd.e _ _) (Rd.e _ _) Rd.e₀ (Rd.e _ _) (cutIncl pd Rd c₁) (cutIncl pd Rd c₂)
    (cutOut pd Rd c₀) g).trans ?_
  simp only [Category.assoc]

/-- **A generator between two letters reads at the cut as its map conjugated in the ranges**, between the readings
of the words of two letters. -/
theorem cut_form_22 (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period)
    (h₂ : c₂ = d₂) (c₃ d₃ : CompiledLetter Lf.period) (h₃ : c₃ = d₃) (c₄ d₄ : CompiledLetter Lf.period)
    (h₄ : c₄ = d₄)
    (gen : (statePalette (PD) (PW)).Gen (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty))
      (.tensor (.letter (some d₃)) (.tensor (.letter (some d₄)) .empty)))
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ Rd.w (.letter (some d₃)) ⊗ Rd.w (.letter (some d₄)))
    (hg : (Rd.e _ _).inv ≫ Rd.diag (fun g => stateGenH (PD) (PW) g) (.comp (.adjoint (.tensor (.id _) (.unitR _)))
      (.comp (.gen gen) (.tensor (.id _) (.unitR _)))) ≫ (Rd.e _ _).hom = g)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))) =
      Rd.w (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty)))
    (e2 : Rd.w (.tensor (.letter (some d₃)) (.tensor (.letter (some d₄)) .empty)) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize
        (.tensor (.letter (some c₃)) (.tensor (.letter (some c₄)) .empty)))) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) ≫ eqToHom e1 ≫
          Rd.G (stateGenH (PD) (PW) gen) ≫ eqToHom e2 ≫
            Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
              (.tensor (.letter (some c₃)) (.tensor (.letter (some c₄)) .empty)) =
      ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ ((cutReadingB pd Rd).e _ _ ≪≫
          whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _)).hom ≫
        conjAt22 pd Rd c₁ d₁ h₁ c₂ d₂ h₂ c₃ d₃ h₃ c₄ d₄ h₄ g ≫
        ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ ((cutReadingB pd Rd).e _ _ ≪≫
          whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _)).inv := by
  subst h₁ h₂ h₃ h₄
  have hi : Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) ≫ eqToHom e1 =
        wordInclC pd Rd (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))
          ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫ Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z)
      (Palette.stateZRealization_expands pd.Z) (.tensor (.letter (some c₃)) (.tensor (.letter (some c₄)) .empty)) =
        wordOutC pd Rd (.tensor (.letter (some c₃)) (.tensor (.letter (some c₄)) .empty))
          ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ := rfl
  have hc : conjAt22 pd Rd c₁ c₁ rfl c₂ c₂ rfl c₃ c₃ rfl c₄ c₄ rfl g =
      (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ g ≫ (cutOut pd Rd c₃ ⊗ₘ cutOut pd Rd c₄) := rfl
  rw [← Category.assoc, hi, ho, Palette.gen22_read gen g hg, hc,
    wordInclC_tensor pd Rd (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty) (Option.some_ne_none _)
      ⟨Option.some_ne_none _, trivial⟩,
    wordInclC_tensor pd Rd (.letter (some c₂)) .empty (Option.some_ne_none _) trivial, wordInclC_empty,
    wordInclC_letter, wordInclC_letter,
    wordOutC_tensor pd Rd (.letter (some c₃)) (.tensor (.letter (some c₄)) .empty) (Option.some_ne_none _)
      ⟨Option.some_ne_none _, trivial⟩,
    wordOutC_tensor pd Rd (.letter (some c₄)) .empty (Option.some_ne_none _) trivial, wordOutC_empty,
    wordOutC_letter, wordOutC_letter]
  simp only [Palette.wordOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  refine (form22_coherence ((cutReadingB pd Rd).e _ _) ((cutReadingB pd Rd).e _ _) (cutReadingB pd Rd).e₀
    ((cutReadingB pd Rd).e _ _) ((cutReadingB pd Rd).e _ _) (Rd.e _ _) (Rd.e _ _) Rd.e₀ (Rd.e _ _) (Rd.e _ _)
    (cutIncl pd Rd c₁) (cutIncl pd Rd c₂) (cutOut pd Rd c₃) (cutOut pd Rd c₄) g).trans ?_
  simp only [Category.assoc]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
