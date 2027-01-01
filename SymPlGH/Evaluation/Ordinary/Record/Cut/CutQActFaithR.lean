module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActFaith
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The curried right actions at the cut are isometries

See Lemmas 17.20 and 17.27.

The cup of an odd letter is also the whole-pair cup followed by the right action through the split on its second leg
(`cupReadX_eq_split`, from the slide of the whole-pair cup `slide_route`). The right action of the strand on an odd
letter at the cut, curried with the cup of the letter (`cutCurryR = (1 ⊗ actRX) α (ω ⊗ 1) λ⁻¹`), reads in the ranges
of the letters as this cup (`G_cutCurryR`, `curryR_conj`), an isometry (`cupReadX_iso`); since the reading is faithful,
the curried map is an isometry in the palette (`cutCurryR_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

section Reading

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The cup of an odd letter reads as the right action through the split on the second leg of the whole-pair
cup.** -/
theorem cupReadX_eq_split (o : Bool) :
    cupReadX P words R o =
      (λ_ _).inv ≫ (pairCupGenR P words R o (!o) ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some (CompiledLetter.odd o))) ◁ d.adjoint (splitReadX P words R (!o))) := by
  unfold cupReadX
  rw [diag_eq_of_read' P words R ((cup_route P words o).trans
    (slide_route P words o (!o) (Bool.not_not o).symm).symm), diag_slideSplit, splitReadX, d.adjoint_comp,
    R.e_unitary]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette splitReadX leftReadX mulReadA
  unitReadA pairCupGenR)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

universe u v

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A curried right action read in ranges** is the curried right action between the inclusion and the
projections. -/
theorem curryR_conj {a A x X x' X' : C} (iA : a ⟶ A) (oX : X ⟶ x) (iX : x ⟶ X) (oX' : X' ⟶ x')
    (pc : 𝟙_ C ⟶ X' ⊗ X) (S : X ⊗ A ⟶ X) (h : oX ≫ iX = 𝟙 X) :
    (λ_ a).inv ≫ ((pc ≫ (oX' ⊗ₘ oX)) ▷ a) ≫ (α_ x' x a).hom ≫ (x' ◁ ((iX ⊗ₘ iA) ≫ S ≫ oX)) =
      iA ≫ ((λ_ A).inv ≫ (pc ▷ A) ≫ (α_ X' X A).hom ≫ (X' ◁ S)) ≫ (oX' ⊗ₘ oX) := by
  have e1 : ((oX' ⊗ₘ oX) ▷ a) ≫ (α_ x' x a).hom ≫ (x' ◁ ((iX ⊗ₘ iA) ≫ S ≫ oX)) =
      (α_ X' X a).hom ≫ (oX' ⊗ₘ ((X ◁ iA) ≫ S ≫ oX)) := by
    rw [← tensorHom_id, ← id_tensorHom, associator_naturality_assoc, tensorHom_comp_tensorHom,
      Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, h, id_tensorHom]
  have e2 : iA ≫ (λ_ A).inv ≫ (pc ▷ A) ≫ (α_ X' X A).hom =
      (λ_ a).inv ≫ (pc ▷ a) ≫ (α_ X' X a).hom ≫ (X' ◁ (X ◁ iA)) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]
  rw [comp_whiskerRight, Category.assoc, e1]
  simp only [Category.assoc]
  rw [reassoc_of% e2]
  simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A composite through an identification and back cancels. -/
theorem comp_cancel_mid {X₀ X₁ X₂ X₃ X₄ X₅ : C} (a : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (E₁ : X₂ ⟶ X₃) (G₂ : X₂ ⟶ X₅)
    (k : X₀ ⟶ X₄) (v : X₄ ⟶ X₃) (v' : X₃ ⟶ X₄) (E₂ : X₅ ≅ X₄) (hω : a ≫ g ≫ E₁ = k ≫ v)
    (hρ : G₂ = E₁ ≫ v' ≫ E₂.inv) (hv : v ≫ v' = 𝟙 _) : a ≫ (g ≫ G₂) ≫ E₂.hom = k := by
  rw [hρ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hω, hv, Category.comp_id]

end Coherence

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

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
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

open scoped Notation.DK

/-- Conjugation of a one-to-two map along equal letters, at given equalities. -/
theorem conjAt12_eq_at (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀) (c₁ d₁ : CompiledLetter Lf.period)
    (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (g : Rd.w (.letter (some d₀)) ⟶ Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂))) :
    conjAt12 pd Rd c₀ d₀ h₀ c₁ d₁ h₁ c₂ d₂ h₂ g =
      cutInclAt pd Rd c₀ d₀ h₀ ≫ g ≫ (cutOutAt pd Rd c₁ d₁ h₁ ⊗ₘ cutOutAt pd Rd c₂ d₂ h₂) := by
  subst h₀ h₁ h₂
  rfl

/-- The adjoint of a map from one letter to two read in the ranges of letters equal to them. -/
theorem adjoint_conjAt12 (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀) (c₁ d₁ : CompiledLetter Lf.period)
    (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (g : Rd.w (.letter (some d₀)) ⟶ Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂))) :
    (DK).adjoint (conjAt12 pd Rd c₀ d₀ h₀ c₁ d₁ h₁ c₂ d₂ h₂ g) =
      (cutInclAt pd Rd c₁ d₁ h₁ ⊗ₘ cutInclAt pd Rd c₂ d₂ h₂) ≫ (DK).adjoint g ≫ cutOutAt pd Rd c₀ d₀ h₀ := by
  rw [conjAt12_eq_at, (DK).adjoint_comp, (DK).adjoint_comp, SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom,
    cutOutAt_adjoint_eq, cutOutAt_adjoint_eq, cutInclAt_adjoint_eq, Category.assoc]

/-- The right unitor of the dual word of an odd letter beside the letter of its dual at the cut. -/
def cutDualUnitR (o : Bool) : (cutPalB pd).homSpan (.tensor (.letter (cutL (.odd (!o)))) (cutDualW T R o))
    (.tensor (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))) :=
  ⟨(1 : Mat (cutPalB pd).dim (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd (!o))))) ⊗ₖ
      ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) Unit),
    (cutPalB pd).tensor_mem ((cutPalB pd).one_mem _) ((cutPalB pd).read_mem (.unitR (.letter (cutL (.odd o)))))⟩

/-- The cup of the odd letter at the cut with its dual word read as the letter. -/
def cutCupXR (o : Bool) :
    (cutPalB pd).homSpan .empty (.tensor (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))) :=
  qcomp (cutCupX pd T R o) (cutDualUnitR pd T R o)

/-- The cup of the odd letter beside the strand at the cut. -/
def cutCupBesideR (o : Bool) : (cutPalB pd).homSpan (.tensor .empty (.letter (cutL .even)))
    (.tensor (.tensor (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))) (.letter (cutL .even))) :=
  ⟨(cutCupXR pd T R o).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))),
    (cutPalB pd).tensor_mem (cutCupXR pd T R o).2 ((cutPalB pd).one_mem _)⟩

/-- The associator of the cup beside the strand at the cut. -/
def cutAssocR (o : Bool) : (cutPalB pd).homSpan
    (.tensor (.tensor (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))) (.letter (cutL .even)))
    (.tensor (.letter (cutL (.odd (!o)))) (.tensor (.letter (cutL (.odd o))) (.letter (cutL .even)))) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index (cutPalB pd).dim (.letter (cutL (.odd (!o)))))
      (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) (Index (cutPalB pd).dim (.letter (cutL .even)))),
    (cutPalB pd).read_mem (.assoc _ _ _)⟩

/-- The right action of the strand on the odd letter beside the letter of its dual at the cut. -/
def cutActBesideR (o : Bool) : (cutPalB pd).homSpan
    (.tensor (.letter (cutL (.odd (!o)))) (.tensor (.letter (cutL (.odd o))) (.letter (cutL .even))))
    (.tensor (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))) :=
  ⟨(1 : Mat (cutPalB pd).dim (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd (!o))))) ⊗ₖ (actRX pd o).1,
    (cutPalB pd).tensor_mem ((cutPalB pd).one_mem _) (actRX pd o).2⟩

/-- **The curried right action of the strand on an odd letter at the cut**, through the cup of the letter:
`(1 ⊗ actRX) α (ω ⊗ 1) λ⁻¹`. -/
def cutCurryR (o : Bool) : (cutPalB pd).homSpan (.letter (cutL .even))
    (.tensor (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))) :=
  qcomp (qcomp (qcomp (RegularFibre.unitLInv (F := cutPalB pd) (.letter (cutL .even))) (cutCupBesideR pd T R o))
    (cutAssocR pd o)) (cutActBesideR pd o)

include T R in
/-- The cup of the odd letter at the cut with its dual word read as the letter, between the comparisons, is the
whole-pair cup projected onto the ranges of its legs. -/
theorem G_cutCupXR (o : Bool) :
    (cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G (cutCupXR pd T R o) ≫ ((cutReadingB pd Rd).e _ _).hom =
      Palette.pairCupGenR _ _ Rd (!o) o ≫
        (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) := by
  have hω := cutCupF_odd pd Rd T R o
  have hρ : (cutReadingB pd Rd).G (cutDualUnitR pd T R o) = ((cutReadingB pd Rd).e _ _).hom ≫
      (_ ◁ (oneWordIso (cutReadingB pd Rd) (.letter (cutL (.odd o)))).hom) ≫ ((cutReadingB pd Rd).e _ _).inv := by
    have h := G_oneKron (cutReadingB pd Rd) (.letter (cutL (.odd (!o))))
      (⟨ofEquiv (Equiv.prodUnique (Index (cutPalB pd).dim (.letter (cutL (.odd o)))) Unit),
        (cutPalB pd).read_mem (.unitR (.letter (cutL (.odd o))))⟩ :
          (cutPalB pd).homSpan (.tensor (.letter (cutL (.odd o))) .empty) (.letter (cutL (.odd o))))
    rw [(cutReadingB pd Rd).G_unitR] at h
    exact h
  rw [show (cutReadingB pd Rd).G (cutCupXR pd T R o) = (cutReadingB pd Rd).G (cutCupX pd T R o) ≫
    (cutReadingB pd Rd).G (cutDualUnitR pd T R o) from (cutReadingB pd Rd).G_comp _ _]
  exact comp_cancel_mid _ _ _ _ _ _ _ _ hω hρ (MonoidalCategory.whiskerLeft_inv_hom _ _)

include T R in
/-- **The reading of the curried right action at the cut is the cup of the odd letter in the ranges.** -/
theorem G_cutCurryR (o : Bool) :
    (cutReadingB pd Rd).G (cutCurryR pd T R o) =
      ((λ_ _).inv ≫ ((Palette.pairCupGenR _ _ Rd (!o) o ≫
          (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o)))) ▷ _) ≫
        (α_ _ _ _).hom ≫
        (_ ◁ ((cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ⊗ₘ cutInclAt pd Rd _ _ (cutL_eq .even)) ≫
          (DK).adjoint (Palette.splitReadX _ _ Rd o) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))))) ≫
        ((cutReadingB pd Rd).e _ _).inv := by
  rw [← G_cutCupXR pd Rd T R o, ← adjoint_conjAt12]
  unfold cutCurryR cutCupBesideR cutAssocR cutActBesideR
  rw [(cutReadingB pd Rd).G_comp, (cutReadingB pd Rd).G_comp, (cutReadingB pd Rd).G_comp, G_unitLInv,
    G_kronOne, (cutReadingB pd Rd).G_assoc, G_oneKron, G_actRX pd Rd T R o]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_inv_hom_assoc]

include Rd T R in
/-- **The curried right action of the strand on an odd letter at the cut is an isometry** in the
palette (Lemma 17.20): it reads as the cup of the odd letter in the ranges (`G_cutCurryR`,
`curryR_conj`, `cupReadX_eq_split`), an
isometry (`cupReadX_iso`), and the reading is faithful. -/
theorem cutCurryR_iso (o : Bool) : (cutCurryR pd T R o).1ᴴ * (cutCurryR pd T R o).1 = 1 := by
  have hiA : cutInclAt pd Rd _ _ (cutL_eq .even) ≫ (DK).adjoint (cutInclAt pd Rd _ _ (cutL_eq .even)) = 𝟙 _ := by
    rw [cutInclAt_adjoint_eq, cutInclAt_outAt]
  have hM : ((λ_ _).inv ≫ (Palette.pairCupGenR _ _ Rd (!o) o ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (DK).adjoint (Palette.splitReadX _ _ Rd o))) ≫ (DK).adjoint ((λ_ _).inv ≫
        (Palette.pairCupGenR _ _ Rd (!o) o ▷ _) ≫ (α_ _ _ _).hom ≫
          (_ ◁ (DK).adjoint (Palette.splitReadX _ _ Rd o))) = 𝟙 _ := by
    have h := Palette.cupReadX_iso _ _ Rd (!o)
    rw [Palette.cupReadX_eq_split] at h
    cases o <;> exact h
  have hT : (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) ≫
      (DK).adjoint (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) = 𝟙 _ := by
    rw [SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom, tensorHom_comp_tensorHom, cutOutAt_adjoint_eq,
      cutOutAt_adjoint_eq, cutOutAt_inclAt, cutOutAt_inclAt, tensorHom_id, id_whiskerRight]
  have hE : ((cutReadingB pd Rd).e (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))).inv ≫
      (DK).adjoint ((cutReadingB pd Rd).e (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))).inv = 𝟙 _ := by
    have ha : (DK).adjoint ((cutReadingB pd Rd).e (.letter (cutL (.odd (!o)))) (.letter (cutL (.odd o)))).inv =
        ((cutReadingB pd Rd).e _ _).hom := by
      rw [← (cutReadingB pd Rd).e_unitary, (DK).adjoint_adjoint]
    rw [ha, Iso.inv_hom_id]
  have hG : (cutReadingB pd Rd).G (cutCurryR pd T R o) ≫ (DK).adjoint ((cutReadingB pd Rd).G (cutCurryR pd T R o)) =
      𝟙 _ := by
    rw [G_cutCurryR pd Rd T R o, curryR_conj _ _ _ _ _ _ (cutOutAt_inclAt pd Rd _ _ (cutL_eq (.odd o)))]
    exact coiso_comp _ _ (coiso_comp _ _ hiA (coiso_comp _ _ hM hT)) hE
  have h : (cutReadingB pd Rd).G (⟨(cutCurryR pd T R o).1ᴴ * (cutCurryR pd T R o).1,
      (cutPalB pd).comp_mem (cutCurryR pd T R o).2 ((cutPalB pd).adjoint_mem (cutCurryR pd T R o).2)⟩ :
        (cutPalB pd).homSpan _ _) = (cutReadingB pd Rd).G ⟨1, (cutPalB pd).one_mem _⟩ := by
    rw [(cutReadingB pd Rd).G_comp (cutCurryR pd T R o) ⟨_, (cutPalB pd).adjoint_mem (cutCurryR pd T R o).2⟩,
      (cutReadingB pd Rd).G_adjoint, (cutReadingB pd Rd).G_one, hG]
  exact congrArg Subtype.val (Palette.reading_G_injective (cutReadingB pd Rd) h)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
