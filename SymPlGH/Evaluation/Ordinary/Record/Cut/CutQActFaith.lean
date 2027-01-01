module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBends
public import SymPlGH.Evaluation.Ordinary.FibreActFaith
public import SymPlGH.Evaluation.Ordinary.Palette.StateXCupIsometry
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The curried actions at the cut are isometries

See Lemmas 17.20 and 17.27.

The left action of the strand on an odd letter at the cut, curried with the cup of the letter
(`cutCurryL = (actLX ⊗ 1) α⁻¹ (1 ⊗ ω) ρ⁻¹`), reads in the ranges of the letters as the cup of the odd letter
(`curry_conj`, `cupReadX_eq`), an isometry (`cupReadX_iso`); since the reading is faithful, the curried map is an
isometry in the palette (`cutCurryL_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **A curried action read in ranges** is the curried action between the inclusion and the projections. -/
theorem curry_conj {a A x X x' X' : C} (iA : a ⟶ A) (oX : X ⟶ x) (iX : x ⟶ X) (oX' : X' ⟶ x')
    (pc : 𝟙_ C ⟶ X ⊗ X') (L : A ⊗ X ⟶ X) (h : oX ≫ iX = 𝟙 X) :
    (ρ_ a).inv ≫ (a ◁ (pc ≫ (oX ⊗ₘ oX'))) ≫ (α_ a x x').inv ≫ (((iA ⊗ₘ iX) ≫ L ≫ oX) ▷ x') =
      iA ≫ ((ρ_ A).inv ≫ (A ◁ pc) ≫ (α_ A X X').inv ≫ (L ▷ X')) ≫ (oX ⊗ₘ oX') := by
  have e1 : (a ◁ (oX ⊗ₘ oX')) ≫ (α_ a x x').inv ≫ (((iA ⊗ₘ iX) ≫ L ≫ oX) ▷ x') =
      (α_ a X X').inv ≫ (((iA ▷ X) ≫ L ≫ oX) ⊗ₘ oX') := by
    rw [← tensorHom_id, ← id_tensorHom, associator_inv_naturality_assoc, tensorHom_comp_tensorHom,
      Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, h, tensorHom_id]
  have e2 : iA ≫ (ρ_ A).inv ≫ (A ◁ pc) ≫ (α_ A X X').inv = (ρ_ a).inv ≫ (a ◁ pc) ≫ (α_ a X X').inv ≫
      ((iA ▷ X) ▷ X') := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, e1]
  simp only [Category.assoc]
  rw [reassoc_of% e2]
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]

/-- **The coherence of a curried action read through comparisons**: the comparisons cancel and the identification
of the last word slides past the action. -/
theorem curry_read_coherence {a y w x' E0 T S A X X' T' : C} (e0i : 𝟙_ C ⟶ E0) (e0h : E0 ⟶ 𝟙_ C)
    (pc : 𝟙_ C ⟶ X ⊗ X') (oX : X ⟶ y) (oX' : X' ⟶ x') (k : x' ⟶ w) (ei : y ⊗ w ⟶ T) (eh : T ⟶ y ⊗ w)
    (fi : a ⊗ y ⟶ S) (fh : S ⟶ a ⊗ y) (iA : a ⟶ A) (iX : y ⟶ X) (L : A ⊗ X ⟶ X) (ej : y ⊗ w ⟶ T')
    (h0 : e0i ≫ e0h = 𝟙 _) (he : ei ≫ eh = 𝟙 _) (hf : fi ≫ fh = 𝟙 _) :
    (ρ_ a).inv ≫ (a ◁ e0i) ≫ (a ◁ (e0h ≫ pc ≫ (oX ⊗ₘ oX') ≫ (y ◁ k) ≫ ei)) ≫ (a ◁ eh) ≫ (α_ a y w).inv ≫
        (fi ▷ w) ≫ (fh ▷ w) ≫ ((iA ⊗ₘ iX) ▷ w) ≫ (L ▷ w) ≫ (oX ▷ w) ≫ ej =
      (ρ_ a).inv ≫ (a ◁ pc) ≫ (a ◁ (oX ⊗ₘ oX')) ≫ (α_ a y x').inv ≫ ((iA ⊗ₘ iX) ▷ x') ≫ (L ▷ x') ≫ (oX ▷ x') ≫
        (y ◁ k) ≫ ej := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h0,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, he, Category.comp_id]
  rw [← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]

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

/-- A composite of two coisometries is a coisometry. -/
theorem coiso_comp {X Y Z : DaggerKaroubi d.toComplexDagger} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f ≫ (DK).adjoint f = 𝟙 X) (hg : g ≫ (DK).adjoint g = 𝟙 Y) : (f ≫ g) ≫ (DK).adjoint (f ≫ g) = 𝟙 X := by
  rw [(DK).adjoint_comp, Category.assoc, reassoc_of% hg, hf]

/-- Conjugation of a two-to-one map along equal letters, at given equalities. -/
theorem conjAt21_eq_at (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period)
    (h₂ : c₂ = d₂) (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀)
    (g : Rd.w (.letter (some d₁)) ⊗ Rd.w (.letter (some d₂)) ⟶ Rd.w (.letter (some d₀))) :
    conjAt21 pd Rd c₁ d₁ h₁ c₂ d₂ h₂ c₀ d₀ h₀ g =
      (cutInclAt pd Rd c₁ d₁ h₁ ⊗ₘ cutInclAt pd Rd c₂ d₂ h₂) ≫ g ≫ cutOutAt pd Rd c₀ d₀ h₀ := by
  subst h₀ h₁ h₂
  rfl

/-- The cut inclusion followed by the cut outclusion is the identity. -/
theorem cutInclAt_outAt (c e : CompiledLetter Lf.period) (h : c = e) :
    cutInclAt pd Rd c e h ≫ cutOutAt pd Rd c e h = 𝟙 _ := by
  subst h
  exact cutIncl_out pd Rd c

/-- The adjoint of the cut outclusion is the cut inclusion. -/
theorem cutOutAt_adjoint_eq (c e : CompiledLetter Lf.period) (h : c = e) :
    (DK).adjoint (cutOutAt pd Rd c e h) = cutInclAt pd Rd c e h := by
  subst h
  exact adjoint_cutOut c

/-- The adjoint of the cut inclusion is the cut outclusion. -/
theorem cutInclAt_adjoint_eq (c e : CompiledLetter Lf.period) (h : c = e) :
    (DK).adjoint (cutInclAt pd Rd c e h) = cutOutAt pd Rd c e h := by
  subst h
  exact adjoint_cutIncl c

/-- The word of the dual letter of an odd letter at the cut. -/
abbrev cutDualW (o : Bool) : Word (PLetter Lf.period) :=
  ofList (someL (physLetterT T R)) [(physRoles T R).letter (.odd o)]

/-- The cup of the odd letter at the cut. -/
def cutCupX (o : Bool) : (cutPalB pd).homSpan .empty (.tensor (.letter (cutL (.odd (!o)))) (cutDualW T R o)) :=
  ⟨(cutLB T R).cupF (.odd o), ((cutLB T R).cupF_real (.odd o)).mem⟩

/-- The cup of the letter of the odd strand beside the strand at the cut. -/
def cutCupBeside (o : Bool) : (cutPalB pd).homSpan (.tensor (.letter (cutL .even)) .empty)
    (.tensor (.letter (cutL .even)) (.tensor (.letter (cutL (.odd (!o)))) (cutDualW T R o))) :=
  ⟨(1 : Mat (cutPalB pd).dim (.letter (cutL .even)) (.letter (cutL .even))) ⊗ₖ (cutCupX pd T R o).1,
    (cutPalB pd).tensor_mem ((cutPalB pd).one_mem _) (cutCupX pd T R o).2⟩

/-- The left action of the strand on the odd letter beside the dual word at the cut. -/
def cutActBeside (o : Bool) : (cutPalB pd).homSpan
    (.tensor (.tensor (.letter (cutL .even)) (.letter (cutL (.odd (!o))))) (cutDualW T R o))
    (.tensor (.letter (cutL (.odd (!o)))) (cutDualW T R o)) :=
  ⟨(actLX pd (!o)).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (cutDualW T R o) (cutDualW T R o)),
    (cutPalB pd).tensor_mem (actLX pd (!o)).2 ((cutPalB pd).one_mem _)⟩

/-- **The curried left action of the strand on an odd letter at the cut**, through the cup of the letter:
`(actLX ⊗ 1) α⁻¹ (1 ⊗ ω) ρ⁻¹`. -/
def cutCurryL (o : Bool) : (cutPalB pd).homSpan (.letter (cutL .even))
    (.tensor (.letter (cutL (.odd (!o)))) (cutDualW T R o)) :=
  qcomp (qcomp (qcomp (RegularFibre.unitRInv (F := cutPalB pd) (.letter (cutL .even))) (cutCupBeside pd T R o))
    (RegularFibre.assocInv (F := cutPalB pd) _ _ _)) (cutActBeside pd T R o)

include T R in
/-- **The reading of the curried left action at the cut is the cup of the odd letter in the ranges.** -/
theorem G_cutCurryL (o : Bool) :
    (cutReadingB pd Rd).G (cutCurryL pd T R o) =
      ((ρ_ _).inv ≫ (_ ◁ (Palette.pairCupGenR _ _ Rd (!o) o ≫
          (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o))))) ≫ (α_ _ _ _).inv ≫
        (((cutInclAt pd Rd _ _ (cutL_eq .even) ⊗ₘ cutInclAt pd Rd _ _ (cutL_eq (.odd (!o)))) ≫
          Palette.leftReadX _ _ Rd (!o) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd (!o)))) ▷ _)) ≫
        (_ ◁ (oneWordIso (cutReadingB pd Rd) _).inv) ≫ ((cutReadingB pd Rd).e _ _).inv := by
  have hω := cutCupF_odd pd Rd T R o
  have hGω : (cutReadingB pd Rd).G (cutCupX pd T R o) =
      (cutReadingB pd Rd).e₀.hom ≫ ((Palette.pairCupGenR _ _ Rd (!o) o ≫
        (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o)))) ≫
        (_ ◁ (oneWordIso (cutReadingB pd Rd) _).inv)) ≫ ((cutReadingB pd Rd).e _ _).inv := by
    calc (cutReadingB pd Rd).G (cutCupX pd T R o) = (cutReadingB pd Rd).e₀.hom ≫ ((cutReadingB pd Rd).e₀.inv ≫
          (cutReadingB pd Rd).G (cutCupX pd T R o) ≫ ((cutReadingB pd Rd).e _ _).hom) ≫
            ((cutReadingB pd Rd).e _ _).inv := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by rw [show (cutReadingB pd Rd).G (cutCupX pd T R o) = (cutReadingB pd Rd).G
          ⟨(cutLB T R).cupF (.odd o), ((cutLB T R).cupF_real (.odd o)).mem⟩ from rfl]; erw [hω]; rfl
  unfold cutCurryL
  rw [(cutReadingB pd Rd).G_comp, (cutReadingB pd Rd).G_comp, (cutReadingB pd Rd).G_comp]
  unfold cutCupBeside cutActBeside
  rw [G_unitRInv, G_oneKron, G_assocInv, G_kronOne, G_actLX pd Rd T R (!o), hGω, conjAt21_eq_at pd Rd]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  exact curry_read_coherence _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Iso.inv_hom_id _) (Iso.inv_hom_id _) (Iso.inv_hom_id _)

include Rd T R in
/-- **The curried left action of the strand on an odd letter at the cut is an isometry** in the palette (Lemma 17.20):
it reads as the cup of the odd letter in the ranges (`G_cutCurryL`, `curry_conj`), an isometry (`cupReadX_iso`), and
the reading is faithful. -/
theorem cutCurryL_iso (o : Bool) : (cutCurryL pd T R o).1ᴴ * (cutCurryL pd T R o).1 = 1 := by
  have hiA : cutInclAt pd Rd _ _ (cutL_eq .even) ≫ (DK).adjoint (cutInclAt pd Rd _ _ (cutL_eq .even)) = 𝟙 _ := by
    rw [cutInclAt_adjoint_eq, cutInclAt_outAt]
  have hM : ((ρ_ _).inv ≫ (_ ◁ Palette.pairCupGenR _ _ Rd (!o) o) ≫ (α_ _ _ _).inv ≫
      (Palette.leftReadX _ _ Rd (!o) ▷ _)) ≫ (DK).adjoint ((ρ_ _).inv ≫ (_ ◁ Palette.pairCupGenR _ _ Rd (!o) o) ≫
        (α_ _ _ _).inv ≫ (Palette.leftReadX _ _ Rd (!o) ▷ _)) = 𝟙 _ := by
    have h := Palette.cupReadX_iso _ _ Rd (!o)
    rw [Palette.cupReadX_eq] at h
    cases o <;> exact h
  have hT : (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) ≫
      (DK).adjoint (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) = 𝟙 _ := by
    rw [SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom, tensorHom_comp_tensorHom, cutOutAt_adjoint_eq,
      cutOutAt_adjoint_eq, cutOutAt_inclAt, cutOutAt_inclAt, tensorHom_id, id_whiskerRight]
  have hW : (_ ◁ (oneWordIso (cutReadingB pd Rd) (.letter (cutL (.odd o)))).inv) ≫
      (DK).adjoint (_ ◁ (oneWordIso (cutReadingB pd Rd) (.letter (cutL (.odd o)))).inv) =
        𝟙 ((cutReadingB pd Rd).w (.letter (cutL (.odd (!o)))) ⊗ (cutReadingB pd Rd).w (.letter (cutL (.odd o)))) := by
    have ha : (DK).adjoint (oneWordIso (cutReadingB pd Rd) (.letter (cutL (.odd o)))).inv =
        (oneWordIso (cutReadingB pd Rd) _).hom := by
      rw [← adjoint_oneWordIso_hom, (DK).adjoint_adjoint]
    rw [(DK).adjoint_whiskerLeft, ha, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
  have hE : ((cutReadingB pd Rd).e (.letter (cutL (.odd (!o)))) (cutDualW T R o)).inv ≫
      (DK).adjoint ((cutReadingB pd Rd).e (.letter (cutL (.odd (!o)))) (cutDualW T R o)).inv = 𝟙 _ := by
    have ha : (DK).adjoint ((cutReadingB pd Rd).e (.letter (cutL (.odd (!o)))) (cutDualW T R o)).inv =
        ((cutReadingB pd Rd).e _ _).hom := by
      rw [← (cutReadingB pd Rd).e_unitary, (DK).adjoint_adjoint]
    rw [ha, Iso.inv_hom_id]
  have hG : (cutReadingB pd Rd).G (cutCurryL pd T R o) ≫ (DK).adjoint ((cutReadingB pd Rd).G (cutCurryL pd T R o)) =
      𝟙 _ := by
    rw [G_cutCurryL pd Rd T R o, curry_conj _ _ _ _ _ _ (cutOutAt_inclAt pd Rd _ _ (cutL_eq (.odd (!o))))]
    exact coiso_comp _ _ (coiso_comp _ _ hiA (coiso_comp _ _ hM hT)) (coiso_comp _ _ hW hE)
  have h : (cutReadingB pd Rd).G (⟨(cutCurryL pd T R o).1ᴴ * (cutCurryL pd T R o).1,
      (cutPalB pd).comp_mem (cutCurryL pd T R o).2 ((cutPalB pd).adjoint_mem (cutCurryL pd T R o).2)⟩ :
        (cutPalB pd).homSpan _ _) = (cutReadingB pd Rd).G ⟨1, (cutPalB pd).one_mem _⟩ := by
    rw [(cutReadingB pd Rd).G_comp (cutCurryL pd T R o) ⟨_, (cutPalB pd).adjoint_mem (cutCurryL pd T R o).2⟩,
      (cutReadingB pd Rd).G_adjoint, (cutReadingB pd Rd).G_one, hG]
  exact congrArg Subtype.val (Palette.reading_G_injective (cutReadingB pd Rd) h)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
