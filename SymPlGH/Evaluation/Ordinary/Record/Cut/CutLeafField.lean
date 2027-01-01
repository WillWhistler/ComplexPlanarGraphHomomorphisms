module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineLeaf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineFields
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The unit law of the odd leaf at the cut

See Section 17.

The odd leaf of a line sees the right units of the odd letter as the left units of their neutral images at the dual line
(`Palette.leaf_units`). At the cut the left units of the neutral image are, on the fibres at `(a, c)`, the left units
conjugated by the implementer of the neutral isomorphism of the dual line whose coefficients are moved across the line
of the leaf to its left and evaluated at `a` (`fibre_lineAlpha_unitsX_snd`). This gives the field `hmOddLeaf` in the
form of the implementers of the gates (`cutUnits_oddLeaf`).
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
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette stateGenH StateMatrixUnits lmulA rmulA
  leftActX splitActX PointsOrth statePaletteGen PalGen)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

/-- A map from two letters to none conjugated by split inclusions balances conjugated actions on its second input. -/
theorem conj20_snd {C : Type u} [Category.{v} C] [MonoidalCategory C] {a b A B : C} (i₁ : a ⟶ A) (i₂ : b ⟶ B)
    (o₂ : B ⟶ b) (hoi₂ : o₂ ≫ i₂ = 𝟙 B) (g : A ⊗ B ⟶ 𝟙_ C) (u u' : B ⟶ B) (h : (A ◁ u) ≫ g = (A ◁ u') ≫ g) :
    (𝟙 a ⊗ₘ (i₂ ≫ u ≫ o₂)) ≫ ((i₁ ⊗ₘ i₂) ≫ g) = (𝟙 a ⊗ₘ (i₂ ≫ u' ≫ o₂)) ≫ ((i₁ ⊗ₘ i₂) ≫ g) := by
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, hoi₂, Category.comp_id, Category.id_comp]
  have hr : ∀ v : B ⟶ B, i₁ ⊗ₘ (i₂ ≫ v) = (i₁ ⊗ₘ i₂) ≫ (A ◁ v) := fun v => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [hr, hr, Category.assoc, Category.assoc, h]

namespace Ribbon

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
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
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

open scoped Notation.PD_PW

section Leaf

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

/-- The input word of the odd leaf is the line and the odd letter. -/
theorem lineSigIn_oddLeaf (r : Fin Lf.period) (o : Bool) :
    cutSigIn T R (.oddLeaf r o) = [(physRoles T R).letter (.line r o), (physRoles T R).letter (.odd o)] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the odd leaf is empty. -/
theorem lineSigOut_oddLeaf (r : Fin Lf.period) (o : Bool) : cutSigOut T R (.oddLeaf r o) = [] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- At the cut, the odd leaf coupon satisfies its unit law. -/
theorem cutOddLeaf_form_list (r : Fin Lf.period) (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters))
    (hw₁ : w₁ = [(physRoles T R).letter (.line r o), (physRoles T R).letter (.odd o)]) (hw₂ : w₂ = [])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .oddLeaf r o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) =
      Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (PW))) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    ∃ hk' : RoleParity (CompiledRole.oddLeaf r o : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (ofList (someL (physLetterT T R)) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (ofList (someL (physLetterT T R)) w₂) =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ _ hw₁).hom ≫
        conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.line r o))) _ (cutL_eq (.line r o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.leafReadX Rd r o hk') ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact ⟨hpar, cut_form_20 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.leafGenS _ _ r o hpar) _ rfl e1 e2⟩

/-- **The odd leaf at the cut reads as a multiple of the odd leaf of the reading** conjugated in the ranges of its
letters, between the readings of its words of two letters and of the empty word. -/
theorem cutReadingB_G_oddLeaf (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddLeaf r o)))) :
    ∃ (s : ℂ) (hk' : RoleParity (CompiledRole.oddLeaf r o :
        CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))),
      (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.oddLeaf r o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).hom ≫
        conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.line r o))) _ (cutL_eq (.line r o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.leafReadX Rd r o hk') ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (lineSigOut_oddLeaf T R r o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  obtain ⟨hk', e⟩ := cutOddLeaf_form_list pd Rd T R r o _ _ (lineSigIn_oddLeaf T R r o) (lineSigOut_oddLeaf T R r o) _
    (physRoles_roleOf_coupon T R (.oddLeaf r o)) h _ _
  exact ⟨s, hk', hs.trans (congrArg (s • ·) e)⟩

end Leaf

section LeafField

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **A closed scalar on the right of a line at the cut acts as its transport on the left.** -/
theorem cut_lineTheta (rL : Fin Lf.period) (dL : Bool) (cL : CompiledLetter Lf.period) (hL : cL = .line rL dL)
    (κ : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger)) :
    Palette.ract κ ((cutReadingB pd Rd).w (.letter (some cL))) =
      Palette.lact (Palette.lineTheta Rd rL dL κ) ((cutReadingB pd Rd).w (.letter (some cL))) := by
  subst hL
  exact (lact_ract_retract (cutIncl pd Rd _) (cutOut pd Rd _)
    (Rd.rangeIncl_out (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) _) _ κ
    (Palette.lineTheta_ract Rd rL dL κ).symm).symm

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- Implementer conjugation on the second factor of a tensor product. -/
theorem implConj_tensor_snd {Y Z : DaggerKaroubi d.toComplexDagger} (I : UnitImpl Blk B)
    (m : Blk → Fin B → Fin B → (Y ⟶ Y)) (i : Blk) (p q : Fin B) :
    𝟙 Z ⊗ₘ implConj I m i p q = implConj I (fun j r s => 𝟙 Z ⊗ₘ m j r s) i p q := by
  simp only [implConj, id_tensorHom, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **Closed scalars before a family of maps beside an identity act at the end**, when they act on the identity's
object from the right as other scalars from the left. -/
theorem lact_comb_tensor_snd {T' : Type} [Fintype T'] {X Y Z : DaggerKaroubi d.toComplexDagger} (W : X ≅ Z ⊗ Y)
    (κ κ'' : T' → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger)))
    (hκ : ∀ w, Palette.ract (κ w) Z = Palette.lact (κ'' w) Z) (U : T' → (Y ⟶ Y)) :
    W.hom ≫ (𝟙 Z ⊗ₘ ∑ w, Palette.lact (κ w) Y ≫ U w) ≫ W.inv =
      ∑ w, (W.hom ≫ (𝟙 Z ⊗ₘ U w) ≫ W.inv) ≫ Palette.lact (κ'' w) X := by
  rw [tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : 𝟙 Z ⊗ₘ (Palette.lact (κ w) Y ≫ U w) = Palette.lact (κ'' w) (Z ⊗ Y) ≫ (𝟙 Z ⊗ₘ U w) := by
    have e1 : 𝟙 Z ⊗ₘ (Palette.lact (κ w) Y ≫ U w) = (𝟙 Z ⊗ₘ Palette.lact (κ w) Y) ≫ (𝟙 Z ⊗ₘ U w) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [e1, id_tensorHom, ← Palette.ract_whiskerRight_lact, hκ, Palette.lact_whiskerRight]
  rw [e, Category.assoc, lact_sandwich]

variable {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (horth : PointsOrth Rd u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hf : StateMatrixUnits _ _ Rd fun i p q => coordPt u (cc (i, p, q)))
  {x : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))}
  {c₀ : ℂ} (hc : c₀ ≠ 0) (hx : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w (.letter (some CompiledLetter.even)),
    a ≫ Rd.G x = c₀ • (a ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u)) (hB : 0 < B)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

/-- **The left units of the neutral image on the odd letter after a line, read on the fibres at `(a, c)`, are the units
conjugated by the line implementer whose coefficients are moved across the line and evaluated at `a`.** -/
theorem fibre_lineAlpha_unitsX_snd (r : Fin Lf.period) (dd o o' : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o') (rL : Fin Lf.period) (dL : Bool) (cL : CompiledLetter Lf.period) (hL : cL = .line rL dL)
    {X : Word (PLetter Lf.period)}
    (W : (cutReadingB pd Rd).w X ≅ (cutReadingB pd Rd).w (.letter (some cL)) ⊗
      (cutReadingB pd Rd).w (.letter (some cX))) (i : Blk) (p q : Fin B) (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd
        (fun i p q => Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) (some cX) i p q) ≫ W.inv) a c =
      (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (𝟙 _ ⊗ₘ implConj (Palette.lineImpl horth hMD hDM hf hc hx
        (Palette.evLLine Rd Pl rL dL a) (Palette.evLLine_comp Rd Pl rL dL a) (Palette.evLLine_id Rd Pl rL dL a)
        (Palette.evLLine_adjoint Rd Pl rL dL a) hB r dd o)
          (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cX)) i p q) ≫ W.inv) a c := by
  rw [implConj_tensor_snd, implConj_iso, fibreMor_implConj]
  refine Eq.trans ?_ (Palette.lineImpl_spec horth hMD hDM hf hc hx _ (Palette.evLLine_comp Rd Pl rL dL a)
    (Palette.evLLine_id Rd Pl rL dL a) (Palette.evLLine_adjoint Rd Pl rL dL a) hB r dd o _ i p q)
  rw [cutUnitX_lineAlpha_expand horth hDM hc hx r dd o o' cX hX,
    lact_comb_tensor_snd W _ (fun w => Palette.lineTheta Rd rL dL
      (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) w))
      (fun w => cut_lineTheta pd Rd rL dL cL hL _), GeneratedReading.fibreMor_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Palette.fibreMor_comp_lact]
  rfl

include hf in
/-- **The odd leaf at the cut sees the right units of the odd letter as the left units of their neutral images at the
dual line.** -/
theorem cut_leaf_at (r : Fin Lf.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (o' : Bool) (cL : CompiledLetter Lf.period) (hL : cL = .line r o) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) (i : Blk) (p q : Fin B) :
    (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd (-r) (!o) o' (coordPt u (cc (i, p, q))))
        (some cX) i p q) ≫ conjAt20 pd Rd cL _ hL cX _ hX (Palette.leafReadX Rd r o hk) =
      (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cX) i p q) ≫
        conjAt20 pd Rd cL _ hL cX _ hX (Palette.leafReadX Rd r o hk) := by
  subst hL hX
  exact conj20_snd _ _ _ (cutOut_incl' _) _ _ _ (Palette.leaf_units hf r o hk o' i p q).symm

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

include hf in
/-- **The unit law of the odd leaf at the cut** (Section 17): the field `hmOddLeaf`, the left units conjugated by the
implementer of the neutral isomorphism of the dual line, its coefficients moved across the line of the leaf and
evaluated at the left label. -/
theorem cutUnits_oddLeaf {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddLeaf r o)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutRoleF T R (cutPlain pd Rd Pl) (.oddLeaf r o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (unitConjF (Palette.lineImpl horth hMD hDM hf hc hx
          (Palette.evLLine Rd Pl r o a) (Palette.evLLine_comp Rd Pl r o a) (Palette.evLLine_id Rd Pl r o a)
          (Palette.evLLine_adjoint Rd Pl r o a) hB (-r) (!o) false)
          (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))) (cutSigIn T R (.oddLeaf r o)) 1 i p q a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.oddLeaf r o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
          (cutSigIn T R (.oddLeaf r o)) 1 i p q a c := by
  obtain ⟨s, hk', hs⟩ := cutReadingB_G_oddLeaf pd Rd T R r o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.oddLeaf r o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).hom ≫
        conjAt20 pd Rd (physLetterT T R ((physRoles T R).letter (.line r o))) _ (cutL_eq (.line r o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.leafReadX Rd r o hk') ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (lineSigOut_oddLeaf T R r o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  set I := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLLine Rd Pl r o a) (Palette.evLLine_comp Rd Pl r o a)
    (Palette.evLLine_id Rd Pl r o a) (Palette.evLLine_adjoint Rd Pl r o a) hB (-r) (!o) false with hI
  have hH : ∀ a' b', unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q a' b' =
      (cutReadingB pd Rd).fibreMor Pl (implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q) a' b' := fun a' b' =>
    (fibreMor_implConj Pl (cutReadingB pd Rd) I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q a' b').symm
  have hL2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) x) i p q a b) _ _ _ (lineSigIn_oddLeaf T R r o) _ hH a c
  have hR2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitR pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_oddLeaf T R r o) (cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q) (fun _ _ => rfl) a c
  have hrep := fibre_lineAlpha_unitsX_snd pd Rd horth hMD hDM hf hc hx hB Pl (-r) (!o) false o _ (cutL_eq (.odd o))
    r o _ (cutL_eq (.line r o)) (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _
      (lineSigIn_oddLeaf T R r o)) i p q a c
  have hrep' : (cutReadingB pd Rd).fibreMor Pl
      ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).hom ≫
        (𝟙 _ ⊗ₘ implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).inv) a c =
      (cutReadingB pd Rd).fibreMor Pl
      ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).hom ≫
        (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd (-r) (!o) false (coordPt u (cc (i, p, q))))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddLeaf T R r o)).inv) a c :=
    hrep.symm
  have k := cut_leaf_at pd Rd hf r o hk' false _ (cutL_eq (.line r o)) _ (cutL_eq (.odd o)) i p q
  change _ * shapeAt _ _ _ _ 1 a c = _ * shapeAt _ _ _ _ 1 a c
  rw [hF, hL2, hR2, hrep']
  exact fibreMor_eq_before (cutReadingB pd Rd) Pl _ s _ _ (conj_word_before _ _ _ _ _ k) a c

end LeafField

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
