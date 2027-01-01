module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsA
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The readings at the cut of the coupons from one letter to two

For a role `h : S → T` the matrix `i_T h i_S^*` between the whole words is used, and tensor products
concatenate charts (Lemmas 17.20 and 17.27).

A generator of the palette between the right-nested words of one and of two letters, read as a map `g` between the
letters after regrouping by the unitors (`gen12_read`), reads at the cut as `g` conjugated by the inclusions and the
projections of the ranges of the letters (`conjAt12`), between the readings of the words of one and two letters
(`cut_form_12`, from the pure monoidal identity `form12_coherence`).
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
  (R : GeneratedReading d (statePalette P words))

/-- The reading of a right-nested word of one letter is the reading of the letter. -/
abbrev wordOneIso (X : Word (PLetter L.period)) : R.w (.tensor X .empty) ≅ R.w X :=
  R.e X .empty ≪≫ whiskerLeftIso (R.w X) R.e₀ ≪≫ ρ_ (R.w X)

/-- The adjoint of the one-letter word isomorphism is its inverse. -/
theorem adjoint_wordOneIso_hom (X : Word (PLetter L.period)) :
    d.adjoint (wordOneIso R X).hom = (wordOneIso R X).inv := by
  simp only [wordOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, d.adjoint_comp,
    R.e_unitary, d.adjoint_whiskerLeft, R.e₀_unitary, d.adjoint_rightUnitor, Category.assoc]

variable {R}

/-- **A generator from one letter to two, regrouped by the unitors, determines its reading**: if the diagram of the
generator between the letters reads as `h` through the tensor comparison, the generator reads as `h` between the
readings of the right-nested words. -/
theorem gen12_read {X Y Z : Word (PLetter L.period)}
    (g : (statePalette P words).Gen (.tensor X .empty) (.tensor Y (.tensor Z .empty)))
    (h : R.w X ⟶ R.w Y ⊗ R.w Z)
    (hg : R.diag (fun g => stateGenH P words g) (.comp (.adjoint (.unitR X)) (.comp (.gen g) (.tensor (.id Y)
      (.unitR Z)))) ≫ (R.e Y Z).hom = h) :
    R.G (stateGenH P words g) = (wordOneIso R X).hom ≫ h ≫ (R.w Y ◁ (wordOneIso R Z).inv) ≫
      (R.e Y (.tensor Z .empty)).inv := by
  rw [← hg]
  simp only [GeneratedReading.diag]
  change _ = (wordOneIso R X).hom ≫ ((d.adjoint (wordOneIso R X).hom ≫ R.G (stateGenH P words g) ≫
    (R.e Y (.tensor Z .empty)).hom ≫ (𝟙 (R.w Y) ⊗ₘ (wordOneIso R Z).hom) ≫ (R.e Y Z).inv) ≫ (R.e Y Z).hom) ≫
      (R.w Y ◁ (wordOneIso R Z).inv) ≫ (R.e Y (.tensor Z .empty)).inv
  rw [adjoint_wordOneIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id, Category.comp_id]

/-- **A generator from two letters to none, regrouped by the unitor, determines its reading.** -/
theorem gen20_read {X Y : Word (PLetter L.period)}
    (g : (statePalette P words).Gen (.tensor X (.tensor Y .empty)) .empty) (h : R.w X ⊗ R.w Y ⟶ 𝟙_ Q)
    (hg : (R.e X Y).inv ≫ R.diag (fun g => stateGenH P words g) (.comp (.tensor (.id X) (.adjoint (.unitR Y)))
      (.gen g)) ≫ R.e₀.hom = h) :
    R.G (stateGenH P words g) = (R.e X (.tensor Y .empty)).hom ≫ (R.w X ◁ (wordOneIso R Y).hom) ≫ h ≫ R.e₀.inv := by
  rw [← hg]
  simp only [GeneratedReading.diag]
  change _ = (R.e X (.tensor Y .empty)).hom ≫ (R.w X ◁ (wordOneIso R Y).hom) ≫ ((R.e X Y).inv ≫
    (((R.e X Y).hom ≫ (𝟙 (R.w X) ⊗ₘ d.adjoint (wordOneIso R Y).hom) ≫ (R.e X (.tensor Y .empty)).inv) ≫
      R.G (stateGenH P words g)) ≫ R.e₀.hom) ≫ R.e₀.inv
  rw [adjoint_wordOneIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (Iso.hom_inv_id_assoc _ _).symm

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

/-- **The coherence of a map from one letter to two through the ranges**: a map `g` read between the words of one
and two letters through one family of comparisons is, through a second family isomorphic to it by `i`, `o₁`, `o₂` on
the letters, the conjugate `i ≫ g ≫ (o₁ ⊗ o₂)` between the words read through the second. -/
theorem form12_coherence {a z ta tt a₁ a₂ ta₂ A Z TA TT A₁ A₂ TA₂ : C} (ez : ta ≅ a ⊗ z) (eZ : TA ≅ A ⊗ Z)
    (e0 : z ≅ 𝟙_ C) (eO : Z ≅ 𝟙_ C) (ez₂ : ta₂ ≅ a₂ ⊗ z) (eZ₂ : TA₂ ≅ A₂ ⊗ Z) (ett : tt ≅ a₁ ⊗ ta₂)
    (eTT : TT ≅ A₁ ⊗ TA₂) (i : a ⟶ A) (o₁ : A₁ ⟶ a₁) (o₂ : A₂ ⟶ a₂) (g : A ⟶ A₁ ⊗ A₂) :
    (ez.hom ≫ (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZ.inv) ≫
        (eZ.hom ≫ (A ◁ eO.hom) ≫ (ρ_ A).hom ≫ g ≫ (A₁ ◁ ((ρ_ A₂).inv ≫ (A₂ ◁ eO.inv) ≫ eZ₂.inv)) ≫ eTT.inv) ≫
          eTT.hom ≫ (o₁ ⊗ₘ (eZ₂.hom ≫ (o₂ ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ez₂.inv)) ≫ ett.inv =
      ez.hom ≫ (a ◁ e0.hom) ≫ (ρ_ a).hom ≫ i ≫ g ≫ (o₁ ⊗ₘ o₂) ≫
        (a₁ ◁ ((ρ_ a₂).inv ≫ (a₂ ◁ e0.inv) ≫ ez₂.inv)) ≫ ett.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have p1 : (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ A ◁ eO.hom ≫ (ρ_ A).hom = a ◁ e0.hom ≫ (ρ_ a).hom ≫ i := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]
  have p2 : A₁ ◁ ((ρ_ A₂).inv ≫ A₂ ◁ eO.inv ≫ eZ₂.inv) ≫
      (o₁ ⊗ₘ (eZ₂.hom ≫ (o₂ ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ez₂.inv)) =
      (o₁ ⊗ₘ o₂) ≫ a₁ ◁ ((ρ_ a₂).inv ≫ a₂ ◁ e0.inv ≫ ez₂.inv) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, ← id_tensorHom a₁, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    congr 1
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% p1, reassoc_of% p2]

/-- **The coherence of a map from two letters to none through the ranges.** -/
theorem form20_coherence {a b z tb tt A B Z TB TT : C} (ett : tt ≅ a ⊗ tb) (ezb : tb ≅ b ⊗ z) (e0 : z ≅ 𝟙_ C)
    (eTT : TT ≅ A ⊗ TB) (eZB : TB ≅ B ⊗ Z) (eO : Z ≅ 𝟙_ C) (i₁ : a ⟶ A) (i₂ : b ⟶ B) (g : A ⊗ B ⟶ 𝟙_ C)
    (e₀' : z ≅ 𝟙_ C) :
    (ett.hom ≫ (i₁ ⊗ₘ (ezb.hom ≫ (i₂ ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZB.inv)) ≫ eTT.inv) ≫
        (eTT.hom ≫ (A ◁ (eZB.hom ≫ (B ◁ eO.hom) ≫ (ρ_ B).hom)) ≫ g ≫ eO.inv) ≫ eO.hom ≫ e₀'.inv =
      ett.hom ≫ (a ◁ (ezb.hom ≫ (b ◁ e0.hom) ≫ (ρ_ b).hom)) ≫ (i₁ ⊗ₘ i₂) ≫ g ≫ e₀'.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have p1 : (i₂ ⊗ₘ (e0.hom ≫ eO.inv)) ≫ B ◁ eO.hom ≫ (ρ_ B).hom = b ◁ e0.hom ≫ (ρ_ b).hom ≫ i₂ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]
  rw [← id_tensorHom A, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, p1, ← id_tensorHom a, tensorHom_comp_tensorHom_assoc, Category.id_comp]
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

/-- **A map from one letter to two of the reading, read in the ranges of letters equal to them.** -/
def conjAt12 (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀) (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁)
    (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (g : Rd.w (.letter (some d₀)) ⟶ Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂))) :
    (cutReadingB pd Rd).w (.letter (some c₀)) ⟶
      (cutReadingB pd Rd).w (.letter (some c₁)) ⊗ (cutReadingB pd Rd).w (.letter (some c₂)) := by
  subst h₀ h₁ h₂
  exact cutIncl pd Rd c₀ ≫ g ≫ (cutOut pd Rd c₁ ⊗ₘ cutOut pd Rd c₂)

/-- **A map from two letters to none of the reading, read in the ranges of letters equal to them.** -/
def conjAt20 (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ 𝟙_ _) :
    (cutReadingB pd Rd).w (.letter (some c₁)) ⊗ (cutReadingB pd Rd).w (.letter (some c₂)) ⟶ 𝟙_ _ := by
  subst h₁ h₂
  exact (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ g

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **A generator from one letter to two reads at the cut as its map conjugated in the ranges**, between the
readings of the words of one and two letters. -/
theorem cut_form_12 (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀) (c₁ d₁ : CompiledLetter Lf.period)
    (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (gen : (statePalette (PD) (PW)).Gen (.tensor (.letter (some d₀)) .empty)
      (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty)))
    (g : Rd.w (.letter (some d₀)) ⟶ Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)))
    (hg : Rd.diag (fun g => stateGenH (PD) (PW) g) (.comp (.adjoint (.unitR _)) (.comp (.gen gen)
      (.tensor (.id _) (.unitR _)))) ≫ (Rd.e _ _).hom = g)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c₀)) .empty)) =
      Rd.w (.tensor (.letter (some d₀)) .empty))
    (e2 : Rd.w (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty)) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)))) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (.tensor (.letter (some c₀)) .empty) ≫ eqToHom e1 ≫ Rd.G (stateGenH (PD) (PW) gen) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) =
      ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _).hom ≫
        conjAt12 pd Rd c₀ d₀ h₀ c₁ d₁ h₁ c₂ d₂ h₂ g ≫
        ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ ((cutReadingB pd Rd).e _ _ ≪≫
          whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _)).inv := by
  subst h₀ h₁ h₂
  have hi : Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some c₀)) .empty) ≫ eqToHom e1 =
        wordInclC pd Rd (.tensor (.letter (some c₀)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫ Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z)
      (Palette.stateZRealization_expands pd.Z) (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) =
        wordOutC pd Rd (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))
          ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ := rfl
  have hc : conjAt12 pd Rd c₀ c₀ rfl c₁ c₁ rfl c₂ c₂ rfl g =
      cutIncl pd Rd c₀ ≫ g ≫ (cutOut pd Rd c₁ ⊗ₘ cutOut pd Rd c₂) := rfl
  rw [← Category.assoc, hi, ho, Palette.gen12_read gen g hg, hc,
    wordInclC_tensor pd Rd (.letter (some c₀)) .empty (Option.some_ne_none _) trivial, wordInclC_empty,
    wordInclC_letter,
    wordOutC_tensor pd Rd (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty) (Option.some_ne_none _)
      ⟨Option.some_ne_none _, trivial⟩,
    wordOutC_tensor pd Rd (.letter (some c₂)) .empty (Option.some_ne_none _) trivial, wordOutC_empty,
    wordOutC_letter, wordOutC_letter]
  simp only [Palette.wordOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  refine (form12_coherence ((cutReadingB pd Rd).e _ _) (Rd.e _ _) (cutReadingB pd Rd).e₀ Rd.e₀
    ((cutReadingB pd Rd).e _ _) (Rd.e _ _) ((cutReadingB pd Rd).e _ _) (Rd.e _ _)
    (cutIncl pd Rd c₀) (cutOut pd Rd c₁) (cutOut pd Rd c₂) g).trans ?_
  rfl

/-- **A generator from two letters to none reads at the cut as its map conjugated in the ranges**, between the
readings of the words of two letters and of the empty word. -/
theorem cut_form_20 (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period)
    (h₂ : c₂ = d₂)
    (gen : (statePalette (PD) (PW)).Gen (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty)) .empty)
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ 𝟙_ _)
    (hg : (Rd.e _ _).inv ≫ Rd.diag (fun g => stateGenH (PD) (PW) g) (.comp (.tensor (.id _) (.adjoint (.unitR _)))
      (.gen gen)) ≫ Rd.e₀.hom = g)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))) =
      Rd.w (.tensor (.letter (some d₁)) (.tensor (.letter (some d₂)) .empty)))
    (e2 : Rd.w .empty = Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize .empty)) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) ≫ eqToHom e1 ≫
          Rd.G (stateGenH (PD) (PW) gen) ≫ eqToHom e2 ≫
            Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) .empty =
      ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ ((cutReadingB pd Rd).e _ _ ≪≫
          whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _)).hom ≫
        conjAt20 pd Rd c₁ d₁ h₁ c₂ d₂ h₂ g ≫ (cutReadingB pd Rd).e₀.inv := by
  subst h₁ h₂
  have hi : Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty)) ≫ eqToHom e1 =
        wordInclC pd Rd (.tensor (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty))
          ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫ Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z)
      (Palette.stateZRealization_expands pd.Z) .empty = wordOutC pd Rd .empty trivial := rfl
  have hc : conjAt20 pd Rd c₁ c₁ rfl c₂ c₂ rfl g = (cutIncl pd Rd c₁ ⊗ₘ cutIncl pd Rd c₂) ≫ g := rfl
  rw [← Category.assoc, hi, ho, Palette.gen20_read gen g hg, hc,
    wordInclC_tensor pd Rd (.letter (some c₁)) (.tensor (.letter (some c₂)) .empty) (Option.some_ne_none _)
      ⟨Option.some_ne_none _, trivial⟩,
    wordInclC_tensor pd Rd (.letter (some c₂)) .empty (Option.some_ne_none _) trivial, wordInclC_empty,
    wordInclC_letter, wordInclC_letter, wordOutC_empty]
  simp only [Palette.wordOneIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  refine (form20_coherence ((cutReadingB pd Rd).e _ _) ((cutReadingB pd Rd).e _ _) (cutReadingB pd Rd).e₀
    (Rd.e _ _) (Rd.e _ _) Rd.e₀ (cutIncl pd Rd c₁) (cutIncl pd Rd c₂) g (cutReadingB pd Rd).e₀).trans ?_
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
