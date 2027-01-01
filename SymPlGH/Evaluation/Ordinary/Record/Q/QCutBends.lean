module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBendRead
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutLines

/-!
# The module laws of the pure bends at the cut

The $A$ cup is the coproduct of the unit, with the cup of `X^∨ X` (Lemmas 17.20 and 17.27).

At a reading the cup of the strand, the coproduct of its unit, slides the product on its first leg to the product on
its last (`cupA_outer`, both being the coproduct) and its adjoint is balanced by associativity (`cupA_mid`). The
whole-pair cup of the odd letter and its dual slides the left action on its first leg to the right action through the
split on its last (`pairCup_outer`, the internal slide) and its adjoint is balanced (`pairCup_mid`, the mate of the
slide of the other whole-pair cup across the zig-zags). Read in the ranges (`conj_bendOuter`) these are the module laws
of the pure bends at the cut (`cut_bendOuter`, `cut_bendMid`), the cups of the letters being the cup states projected
onto the ranges of their legs (`cutCupState_even`, `cutCupState_odd`).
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

section StateBends

variable {q' : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q') (Fin q') K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P' : Palette.PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P' words))

/-- **The cup of the strand slides the product on its first leg to the product on its last** at a reading. -/
theorem cupA_outer :
    (λ_ _).inv ≫ ((unitReadA P' words R ≫ d.adjoint (mulReadA P' words R)) ▷
        R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
      (R.w (.letter (some CompiledLetter.even)) ◁ mulReadA P' words R) =
    (ρ_ _).inv ≫ (R.w (.letter (some CompiledLetter.even)) ◁
        (unitReadA P' words R ≫ d.adjoint (mulReadA P' words R))) ≫ (α_ _ _ _).inv ≫
      (mulReadA P' words R ▷ R.w (.letter (some CompiledLetter.even))) :=
  (mulRead_cup_coprodL P' words R).trans (mulRead_cup_coprod P' words R).symm

/-- **The adjoint cup of the strand is balanced** at a reading (associativity). -/
theorem cupA_mid :
    (α_ _ _ _).inv ≫ (mulReadA P' words R ▷ R.w (.letter (some CompiledLetter.even))) ≫
        d.adjoint (unitReadA P' words R ≫ d.adjoint (mulReadA P' words R)) =
      (R.w (.letter (some CompiledLetter.even)) ◁ mulReadA P' words R) ≫
        d.adjoint (unitReadA P' words R ≫ d.adjoint (mulReadA P' words R)) := by
  rw [d.adjoint_comp, d.adjoint_adjoint, reassoc_of% (Palette.mulReadA_assoc P' words R), Iso.inv_hom_id_assoc]

/-- **The whole-pair cup slides the left action on its first leg to the right action through the split on its last**
at a reading. -/
theorem pairCup_outer (o : Bool) :
    (λ_ _).inv ≫ (pairCupGenR P' words R (!o) o ▷ R.w (.letter (some CompiledLetter.even))) ≫ (α_ _ _ _).hom ≫
        (R.w (.letter (some (CompiledLetter.odd (!o)))) ◁ d.adjoint (splitReadX P' words R o)) =
      (ρ_ _).inv ≫ (R.w (.letter (some CompiledLetter.even)) ◁ pairCupGenR P' words R (!o) o) ≫ (α_ _ _ _).inv ≫
        (leftReadX P' words R (!o) ▷ R.w (.letter (some (CompiledLetter.odd o)))) :=
  pairCup_slide P' words R (!o) o rfl

/-- **The adjoint whole-pair cup is balanced** between the right action through the split on its first leg and the
left action on its last, at a reading. -/
theorem pairCup_mid (o : Bool) :
    (α_ _ _ _).inv ≫ (d.adjoint (splitReadX P' words R (!o)) ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
        d.adjoint (pairCupGenR P' words R (!o) o) =
      (R.w (.letter (some (CompiledLetter.odd (!o)))) ◁ leftReadX P' words R o) ≫
        d.adjoint (pairCupGenR P' words R (!o) o) :=
  mate_middle (pairCupGenR P' words R o (!o)) (d.adjoint (pairCupGenR P' words R (!o) o))
    (Palette.pairCupGenR_zigR P' words R o (!o)) (Palette.pairCupGenR_zigL P' words R o (!o)) _ _
    (pairCup_slide P' words R o (!o) (Bool.not_not o).symm)

end StateBends

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A cup sliding a left action to a right action, read in the ranges.** -/
theorem conj_bendOuter {n y x n' y' x' : C} (in_ : n' ⟶ n) (iy : y' ⟶ y) (oy : y ⟶ y') (ix : x' ⟶ x)
    (ox : x ⟶ x') (hy : oy ≫ iy = 𝟙 y) (hx : ox ≫ ix = 𝟙 x) (hy' : iy ≫ oy = 𝟙 y') (hx' : ix ≫ ox = 𝟙 x')
    (ly : n ⊗ y ⟶ y) (rx : x ⊗ n ⟶ x) (c : 𝟙_ C ⟶ y ⊗ x)
    (h : (λ_ _).inv ≫ (c ▷ n) ≫ (α_ _ _ _).hom ≫ (y ◁ rx) = (ρ_ _).inv ≫ (n ◁ c) ≫ (α_ _ _ _).inv ≫ (ly ▷ x)) :
    (λ_ _).inv ≫ ((c ≫ (oy ⊗ₘ ox)) ▷ n') ≫ (α_ _ _ _).hom ≫ (y' ◁ ((ix ⊗ₘ in_) ≫ rx ≫ ox)) =
      (ρ_ _).inv ≫ (n' ◁ (c ≫ (oy ⊗ₘ ox))) ≫ (α_ _ _ _).inv ≫ (((in_ ⊗ₘ iy) ≫ ly ≫ oy) ▷ x') := by
  have eL : ((oy ⊗ₘ ox) ▷ n') ≫ (α_ _ _ _).hom ≫ (iy ⊗ₘ (ix ⊗ₘ in_)) = (α_ _ _ _).hom ≫ (y ◁ x ◁ in_) := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hy, hx,
      Category.id_comp, id_tensorHom, id_tensorHom]
  have eR : (n' ◁ (oy ⊗ₘ ox)) ≫ (α_ _ _ _).inv ≫ ((in_ ⊗ₘ iy) ⊗ₘ ix) = (α_ _ _ _).inv ≫ ((in_ ▷ y) ▷ x) := by
    rw [← id_tensorHom, associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hy,
      hx, Category.id_comp, tensorHom_id, tensorHom_id]
  have L : (λ_ _).inv ≫ ((c ≫ (oy ⊗ₘ ox)) ▷ n') ≫ (α_ _ _ _).hom ≫ (y' ◁ ((ix ⊗ₘ in_) ≫ rx ≫ ox)) =
      in_ ≫ ((λ_ _).inv ≫ (c ▷ n) ≫ (α_ _ _ _).hom ≫ (y ◁ rx)) ≫ (oy ⊗ₘ ox) := by
    rw [conj_whiskerLeft (ix ⊗ₘ in_) ox iy oy hy' rx, comp_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% eL, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc]
  have R : (ρ_ _).inv ≫ (n' ◁ (c ≫ (oy ⊗ₘ ox))) ≫ (α_ _ _ _).inv ≫ (((in_ ⊗ₘ iy) ≫ ly ≫ oy) ▷ x') =
      in_ ≫ ((ρ_ _).inv ≫ (n ◁ c) ≫ (α_ _ _ _).inv ≫ (ly ▷ x)) ≫ (oy ⊗ₘ ox) := by
    rw [conj_whiskerRight (in_ ⊗ₘ iy) oy ix ox hx' ly, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [reassoc_of% eR, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  rw [L, R, h]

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

/-- The cut outclusion at a reflexive equality is the cut outclusion. -/
theorem cutOutAt_rfl (c : CompiledLetter Lf.period) : cutOutAt pd Rd c c rfl = cutOut pd Rd c := rfl

/-- **The cup of `A` at the cut slides the product on its first leg to the product on its last**, at a letter equal
to `A`. -/
theorem cut_bendOuter_even_at (c : CompiledLetter Lf.period) (h : c = .even) :
    (λ_ _).inv ≫ (((unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
        (cutOutAt pd Rd c _ h ⊗ₘ cutOutAt pd Rd c _ h)) ▷ (cutReadingB pd Rd).w (.letter (some c))) ≫
        (α_ _ _ _).hom ≫ ((cutReadingB pd Rd).w (.letter (some c)) ◁ mulCutAt pd Rd c h) =
      (ρ_ _).inv ≫ ((cutReadingB pd Rd).w (.letter (some c)) ◁
        ((unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
          (cutOutAt pd Rd c _ h ⊗ₘ cutOutAt pd Rd c _ h))) ≫ (α_ _ _ _).inv ≫
        (mulCutAt pd Rd c h ▷ (cutReadingB pd Rd).w (.letter (some c))) := by
  subst h
  rw [cutOutAt_rfl]
  exact conj_bendOuter (cutIncl pd Rd .even) (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutIncl pd Rd .even)
    (cutOut pd Rd .even) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) (cutIncl_out pd Rd _) _ _ _
    (cupA_outer _ _ Rd)

/-- **The whole-pair cup at the cut slides the left action on its first leg to the right action through the split on
its last**, at letters equal to the odd letter and its dual. -/
theorem cut_bendOuter_odd_at (o : Bool) (c₁ c₂ cA : CompiledLetter Lf.period) (h₁ : c₁ = .odd (!o))
    (h₂ : c₂ = .odd o) (hA : cA = .even) :
    (λ_ _).inv ≫ ((pairCupGenR _ _ Rd (!o) o ≫ (cutOutAt pd Rd c₁ _ h₁ ⊗ₘ cutOutAt pd Rd c₂ _ h₂)) ▷
        (cutReadingB pd Rd).w (.letter (some cA))) ≫ (α_ _ _ _).hom ≫
        ((cutReadingB pd Rd).w (.letter (some c₁)) ◁
          (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd c₂ _ h₂ c₂ _ h₂ cA _ hA (splitReadX _ _ Rd o))) =
      (ρ_ _).inv ≫ ((cutReadingB pd Rd).w (.letter (some cA)) ◁
        (pairCupGenR _ _ Rd (!o) o ≫ (cutOutAt pd Rd c₁ _ h₁ ⊗ₘ cutOutAt pd Rd c₂ _ h₂))) ≫
        (α_ _ _ _).inv ≫ (conjAt21 pd Rd cA _ hA c₁ _ h₁ c₁ _ h₁ (leftReadX _ _ Rd (!o)) ▷
          (cutReadingB pd Rd).w (.letter (some c₂))) := by
  subst h₁ h₂ hA
  rw [adjoint_conj12, cutOutAt_rfl, cutOutAt_rfl]
  exact conj_bendOuter (cutIncl pd Rd .even) (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _)
    (cutOut pd Rd _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) (cutIncl_out pd Rd _) _ _ _
    (pairCup_outer _ _ Rd o)

/-- **The adjoint cup of `A` at the cut is balanced**, at a letter equal to `A`. -/
theorem cut_bendMid_even_at (c : CompiledLetter Lf.period) (h : c = .even) :
    (α_ _ _ _).inv ≫ (mulCutAt pd Rd c h ▷ (cutReadingB pd Rd).w (.letter (some c))) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          ((unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
            (cutOutAt pd Rd c _ h ⊗ₘ cutOutAt pd Rd c _ h)) =
      ((cutReadingB pd Rd).w (.letter (some c)) ◁ mulCutAt pd Rd c h) ≫ (DaggerKaroubi.monoidalDagger d).adjoint
        ((unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
          (cutOutAt pd Rd c _ h ⊗ₘ cutOutAt pd Rd c _ h)) := by
  subst h
  have hm := conj_mid12 (cutIncl pd Rd .even) (𝟙 _) (cutIncl pd Rd .even) (cutOut pd Rd .even)
    (cutIncl pd Rd .even) (cutOut pd Rd .even) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _
    (cupA_mid _ _ Rd)
  rw [cutOutAt_rfl, (DaggerKaroubi.monoidalDagger d).adjoint_comp, SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom,
    adjoint_cutOut]
  simp only [Category.comp_id] at hm
  exact hm

/-- **The adjoint whole-pair cup at the cut is balanced**, at letters equal to the dual of the odd letter and the odd
letter. -/
theorem cut_bendMid_odd_at (o : Bool) (c₁ c₂ cA : CompiledLetter Lf.period) (h₁ : c₁ = .odd (!o))
    (h₂ : c₂ = .odd o) (hA : cA = .even) :
    (α_ _ _ _).inv ≫ ((DaggerKaroubi.monoidalDagger d).adjoint
        (conjAt12 pd Rd c₁ _ h₁ c₁ _ h₁ cA _ hA (splitReadX _ _ Rd (!o))) ▷ (cutReadingB pd Rd).w (.letter (some c₂))) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (pairCupGenR _ _ Rd (!o) o ≫ (cutOutAt pd Rd c₁ _ h₁ ⊗ₘ cutOutAt pd Rd c₂ _ h₂)) =
      ((cutReadingB pd Rd).w (.letter (some c₁)) ◁ conjAt21 pd Rd cA _ hA c₂ _ h₂ c₂ _ h₂ (leftReadX _ _ Rd o)) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (pairCupGenR _ _ Rd (!o) o ≫ (cutOutAt pd Rd c₁ _ h₁ ⊗ₘ cutOutAt pd Rd c₂ _ h₂)) := by
  subst h₁ h₂ hA
  have hm := conj_mid12 (cutIncl pd Rd .even) (𝟙 _) (cutIncl pd Rd _) (cutOut pd Rd _) (cutIncl pd Rd _)
    (cutOut pd Rd _) (cutOut_incl' _) (cutOut_incl' _) (cutIncl_out pd Rd _) _ _ _ (pairCup_mid _ _ Rd o)
  rw [adjoint_conj12, cutOutAt_rfl, cutOutAt_rfl, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    SymPlGH.Decision.Spaces.Graded.adjoint_tensorHom, adjoint_cutOut, adjoint_cutOut]
  simp only [Category.comp_id] at hm
  exact hm

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))

/-- A tensor product followed by a map on the right factor. -/
theorem tensorHom_comp_right {C : Type u} [Category.{v} C] [MonoidalCategory C] {S a b c e : C} (s : S ⟶ _)
    (f : a ⟶ b) (g : c ⟶ e) {e' : C} (k : e ⟶ e') : s ≫ (f ⊗ₘ (g ≫ k)) = (s ≫ (f ⊗ₘ g)) ≫ (b ◁ k) := by
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- The cup of `A` at the cut, read between the comparisons. -/
theorem cutCupF_even :
    (cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨(cutLB T R).cupF .even, ((cutLB T R).cupF_real .even).mem⟩ ≫
        ((cutReadingB pd Rd).e _ _).hom =
      ((unitReadA _ _ Rd ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd)) ≫
        (cutOutAt pd Rd _ _ (cutL_eq .even) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq .even))) ≫
        (_ ◁ (oneWordIso (cutReadingB pd Rd) _).inv) := by
  have e1 : (cutLB T R).cupF .even = (Palette.recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF
        .even := rfl
  have e2 := e1.trans (Palette.recordZLetterBends_cupF_even (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z)
  exact (cutCupState_even pd Rd _ _ (cutL_eq .even) (cutL_eq .even) _ ((heq_of_eq e2).trans (cast_word_heq _ _))
    ((cutLB T R).cupF_real .even).mem).trans (tensorHom_comp_right _ _ _ _)

/-- The cup of the odd letter at the cut, read between the comparisons. -/
theorem cutCupF_odd (o : Bool) :
    (cutReadingB pd Rd).e₀.inv ≫ (cutReadingB pd Rd).G ⟨(cutLB T R).cupF (.odd o),
        ((cutLB T R).cupF_real (.odd o)).mem⟩ ≫ ((cutReadingB pd Rd).e _ _).hom =
      (pairCupGenR _ _ Rd (!o) o ≫
        (cutOutAt pd Rd _ _ (cutL_eq (.odd (!o))) ⊗ₘ cutOutAt pd Rd _ _ (cutL_eq (.odd o)))) ≫
        (_ ◁ (oneWordIso (cutReadingB pd Rd) _).inv) := by
  have e1 : (cutLB T R).cupF (.odd o) = (Palette.recordZLetterBends (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z).cupF
        (.odd o) := rfl
  have e2 := e1.trans (Palette.recordZLetterBends_cupF_odd_eq (cutRoles₀ Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (compiledLetterIdx Lf.period).symm (fun x => (compiledLetterIdx Lf.period).symm_apply_apply x) pd.Z o)
  have h := cutCupState_odd pd Rd o _ _ (cutL_eq (.odd (!o))) (cutL_eq (.odd o)) _
    ((heq_of_eq e2).trans (cast_word_heq (dim := (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).dim) _ _)) ((cutLB T R).cupF_real (.odd o)).mem
  rw [Palette.pairCupR_eq] at h
  exact h.trans (tensorHom_comp_right _ _ _ _)

include Rd in
/-- **The cups of the letters acted on are central for the strand at the cut** (`QBendOuter`), for the product of the
strand on `A` and the left action and the adjoint split on the odd letters. -/
theorem cut_bendOuter (hLA : actL (cutL .even) = mulF pd) (hRA : actR (cutL .even) = mulF pd)
    (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o)
    (x : CompiledLetter Lf.period) (hx : ActsOn x) : QBendOuter T actL actR R x := by
  rcases hx with rfl | ⟨o, rfl⟩
  · have hGL : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
      rw [hLA]; exact G_mulF pd Rd T R
    have hGR : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
      rw [hRA]; exact G_mulF pd Rd T R
    exact bendOuter_of_read (cutReadingB pd Rd) (someL (physLetterT T R)) _ _
      ⟨(cutLB T R).cupF .even, ((cutLB T R).cupF_real .even).mem⟩ (fun z => actL (someL (physLetterT T R) z))
      (fun z => actR (someL (physLetterT T R) z)) (mulCut pd Rd) (mulCut pd Rd) _ hGL hGR (cutCupF_even pd Rd T R)
      (cut_bendOuter_even_at pd Rd _ (cutL_eq .even))
  · have hGL : (cutReadingB pd Rd).G (actL (cutL (.odd (!o)))) = ((cutReadingB pd Rd).e _ _).hom ≫
        conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd (!o))) _ _ (cutL_eq (.odd (!o)))
          (leftReadX _ _ Rd (!o)) := by
      rw [hLX]; exact G_actLX pd Rd T R (!o)
    have hGR : (cutReadingB pd Rd).G (actR (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) _ _
          (cutL_eq .even) (splitReadX _ _ Rd o)) := by
      rw [hRX]; exact G_actRX pd Rd T R o
    exact bendOuter_of_read (cutReadingB pd Rd) (someL (physLetterT T R)) _ _
      ⟨(cutLB T R).cupF (.odd o), ((cutLB T R).cupF_real (.odd o)).mem⟩ (fun z => actL (someL (physLetterT T R) z))
      (fun z => actR (someL (physLetterT T R) z)) _ _ _ hGL hGR (cutCupF_odd pd Rd T R o)
      (cut_bendOuter_odd_at pd Rd o _ _ _ (cutL_eq (.odd (!o))) (cutL_eq (.odd o)) (cutL_eq .even))

include Rd in
/-- **The adjoint cups of the letters acted on are balanced in the middle at the cut** (`QBendMid`). -/
theorem cut_bendMid (hLA : actL (cutL .even) = mulF pd) (hRA : actR (cutL .even) = mulF pd)
    (hLX : ∀ o, actL (cutL (.odd o)) = actLX pd o) (hRX : ∀ o, actR (cutL (.odd o)) = actRX pd o)
    (x : CompiledLetter Lf.period) (hx : ActsOn x) : QBendMid T actL actR R x := by
  rcases hx with rfl | ⟨o, rfl⟩
  · have hGL : (cutReadingB pd Rd).G (actL (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
      rw [hLA]; exact G_mulF pd Rd T R
    have hGR : (cutReadingB pd Rd).G (actR (cutL .even)) = ((cutReadingB pd Rd).e _ _).hom ≫ mulCut pd Rd := by
      rw [hRA]; exact G_mulF pd Rd T R
    exact bendMid_of_read (cutReadingB pd Rd) (someL (physLetterT T R)) _ _
      ⟨(cutLB T R).cupF .even, ((cutLB T R).cupF_real .even).mem⟩ (fun z => actL (someL (physLetterT T R) z))
      (fun z => actR (someL (physLetterT T R) z)) (mulCut pd Rd) (mulCut pd Rd) _ hGL hGR (cutCupF_even pd Rd T R)
      (cut_bendMid_even_at pd Rd _ (cutL_eq .even))
  · have hGL : (cutReadingB pd Rd).G (actL (cutL (.odd o))) = ((cutReadingB pd Rd).e _ _).hom ≫
        conjAt21 pd Rd _ _ (cutL_eq .even) _ _ (cutL_eq (.odd o)) _ _ (cutL_eq (.odd o)) (leftReadX _ _ Rd o) := by
      rw [hLX]; exact G_actLX pd Rd T R o
    have hGR : (cutReadingB pd Rd).G (actR (cutL (.odd (!o)))) = ((cutReadingB pd Rd).e _ _).hom ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd Rd _ _ (cutL_eq (.odd (!o))) _ _
          (cutL_eq (.odd (!o))) _ _ (cutL_eq .even) (splitReadX _ _ Rd (!o))) := by
      rw [hRX]; exact G_actRX pd Rd T R (!o)
    exact bendMid_of_read (cutReadingB pd Rd) (someL (physLetterT T R)) _ _
      ⟨(cutLB T R).cupF (.odd o), ((cutLB T R).cupF_real (.odd o)).mem⟩ (fun z => actL (someL (physLetterT T R) z))
      (fun z => actR (someL (physLetterT T R) z)) _ _ _ hGL hGR (cutCupF_odd pd Rd T R o)
      (cut_bendMid_odd_at pd Rd o _ _ _ (cutL_eq (.odd (!o))) (cutL_eq (.odd o)) (cutL_eq .even))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
