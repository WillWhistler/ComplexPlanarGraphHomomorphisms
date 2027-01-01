module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineForms
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineScalars
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The unit laws of the weights of a field line at the cut

See Lemmas 17.19, 17.8 and 17.27.

The even weight of a line is read at the cut as its map conjugated in the ranges of its letters (`cut_form_21`). By
(4.3) at the reading (`evenField_lmulA_read`) it carries the left units of its input `A` to the left multiplication by
the neutral image, which is the combination of the units by the coefficients of the neutral image (`lineAlpha_expand`).
On the fibres at the labels `(a, c)` the closed scalars of these coefficients act by their values at `a`
(`fibreMor_comp_lact`), so the output units are conjugated by the line implementer at `a` (`lineImpl_spec`): the left
half of the field `hmEvenField` (`cutUnits_evenFieldL`). The right units pass the weight unchanged
(`evenField_rmulA_read`): the right half, with the trivial implementer (`cutUnits_evenFieldR`).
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

section Conj21

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a a₁ a₂ A A₁ A₂ : C} (i₁ : a₁ ⟶ A₁) (i₂ : a₂ ⟶ A₂)
  (o₂ : A₂ ⟶ a₂) (i : a ⟶ A) (o : A ⟶ a) (g : A₁ ⊗ A₂ ⟶ A)

/-- A map from two letters to one conjugated by split inclusions carries a conjugated action on its second input. -/
theorem conj21_R (hoi : o ≫ i = 𝟙 A) (hoi₂ : o₂ ≫ i₂ = 𝟙 A₂) (u : A₂ ⟶ A₂) (u' : A ⟶ A)
    (h : (A₁ ◁ u) ≫ g = g ≫ u') :
    ((i₁ ⊗ₘ i₂) ≫ g ≫ o) ≫ (i ≫ u' ≫ o) = (𝟙 a₁ ⊗ₘ (i₂ ≫ u ≫ o₂)) ≫ ((i₁ ⊗ₘ i₂) ≫ g ≫ o) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, reassoc_of% hoi, hoi₂, Category.id_comp,
    Category.comp_id]
  rw [← reassoc_of% h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A map between two letters conjugated by split inclusions carries an action on its second input to an action on
its first output. -/
theorem conj22_RL {a₃ a₄ A₃ A₄ : C} (i₃ : a₃ ⟶ A₃) (o₃ : A₃ ⟶ a₃) (o₄ : A₄ ⟶ a₄) (g' : A₁ ⊗ A₂ ⟶ A₃ ⊗ A₄)
    (hoi₂ : o₂ ≫ i₂ = 𝟙 A₂) (hoi₃ : o₃ ≫ i₃ = 𝟙 A₃) (u : A₂ ⟶ A₂) (u' : A₃ ⟶ A₃)
    (h : (A₁ ◁ u) ≫ g' = g' ≫ (u' ▷ A₄)) :
    ((i₁ ⊗ₘ i₂) ≫ g' ≫ (o₃ ⊗ₘ o₄)) ≫ ((i₃ ≫ u' ≫ o₃) ⊗ₘ 𝟙 a₄) =
      (𝟙 a₁ ⊗ₘ (i₂ ≫ u ≫ o₂)) ≫ ((i₁ ⊗ₘ i₂) ≫ g' ≫ (o₃ ⊗ₘ o₄)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc, reassoc_of% hoi₃, hoi₂,
    Category.id_comp, Category.comp_id]
  have e1 : (u' ≫ o₃) ⊗ₘ o₄ = (u' ▷ A₄) ≫ (o₃ ⊗ₘ o₄) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : i₁ ⊗ₘ (i₂ ≫ u) = (i₁ ⊗ₘ i₂) ≫ (A₁ ◁ u) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e1, e2, Category.assoc, reassoc_of% h]

end Conj21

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

section Words

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the even field coupon at the cut. -/
theorem lineSigIn_evenField (r : Fin Lf.period) :
    cutSigIn T R (.evenField r) = [(physRoles T R).letter (.line r false), (physRoles T R).letter .even] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the even field coupon at the cut. -/
theorem lineSigOut_evenField (r : Fin Lf.period) : cutSigOut T R (.evenField r) = [(physRoles T R).letter .even] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- The input word of the odd field coupon at the cut. -/
theorem lineSigIn_oddField (r : Fin Lf.period) (o : Bool) :
    cutSigIn T R (.oddField r o) = [(physRoles T R).letter (.line r (!o)), (physRoles T R).letter .even] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the odd field coupon at the cut. -/
theorem lineSigOut_oddField (r : Fin Lf.period) (o : Bool) :
    cutSigOut T R (.oddField r o) = [(physRoles T R).letter (.odd o)] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

/-- The input word of the exchange coupon at the cut. -/
theorem lineSigIn_exch (ℓ : LineLetter Lf.period) (o : Bool) :
    cutSigIn T R (.exch ℓ o) = [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd o)] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the exchange coupon at the cut. -/
theorem lineSigOut_exch (ℓ : LineLetter Lf.period) (o : Bool) :
    cutSigOut T R (.exch ℓ o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

end Words

section EvenField

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- At the cut, the even field coupon satisfies its unit law. -/
theorem cutEvenField_form_list (r : Fin Lf.period) (w₁ w₂ : List (Fin (physTables T R).letters))
    (hw₁ : w₁ = [(physRoles T R).letter (.line r false), (physRoles T R).letter .even])
    (hw₂ : w₂ = [(physRoles T R).letter .even]) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .evenField r) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) =
      Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (PW))) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    ∃ hk' : RoleParity (CompiledRole.evenField r : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (ofList (someL (physLetterT T R)) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (ofList (someL (physLetterT T R)) w₂) =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ _ hw₁).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r false))) _ (cutL_eq (.line r false))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (Palette.evenFieldRead Rd r hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact ⟨hpar, cut_form_21 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.evenFieldGenS _ _ r hpar) _
    rfl e1 e2⟩

/-- **The even weight at the cut reads as a multiple of the even weight of the reading** conjugated in the ranges of
its letters, between the readings of its words of two letters and one letter. -/
theorem cutReadingB_G_evenField (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) :
    ∃ (s : ℂ) (hk' : RoleParity (CompiledRole.evenField r :
        CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))),
      (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.evenField r)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_evenField T R r)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r false))) _ (cutL_eq (.line r false))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (Palette.evenFieldRead Rd r hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  obtain ⟨hk', e⟩ := cutEvenField_form_list pd Rd T R r _ _ (lineSigIn_evenField T R r) (lineSigOut_evenField T R r) _
    (physRoles_roleOf_coupon T R (.evenField r)) h _ _
  exact ⟨s, hk', hs.trans (congrArg (s • ·) e)⟩

end EvenField

section OddField

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

/-- At the cut, the odd field coupon satisfies its unit law. -/
theorem cutOddField_form_list (r : Fin Lf.period) (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters))
    (hw₁ : w₁ = [(physRoles T R).letter (.line r (!o)), (physRoles T R).letter .even])
    (hw₂ : w₂ = [(physRoles T R).letter (.odd o)])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .oddField r o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) =
      Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (PW))) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    ∃ hk' : RoleParity (CompiledRole.oddField r o : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (ofList (someL (physLetterT T R)) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (ofList (someL (physLetterT T R)) w₂) =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ _ hw₁).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact ⟨hpar, cut_form_21 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.oddFieldGenS _ _ r o hpar) _
    rfl e1 e2⟩

/-- **The odd weight at the cut reads as a multiple of the odd weight of the reading** conjugated in the ranges of
its letters, between the readings of its words of two letters and one letter. -/
theorem cutReadingB_G_oddField (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) :
    ∃ (s : ℂ) (hk' : RoleParity (CompiledRole.oddField r o :
        CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))),
      (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.oddField r o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddField T R r o)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  obtain ⟨hk', e⟩ := cutOddField_form_list pd Rd T R r o _ _ (lineSigIn_oddField T R r o)
    (lineSigOut_oddField T R r o) _
    (physRoles_roleOf_coupon T R (.oddField r o)) h _ _
  exact ⟨s, hk', hs.trans (congrArg (s • ·) e)⟩

end OddField

section Exch

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

/-- At the cut, the exchange coupon satisfies its unit law. -/
theorem cutExch_form_list (ℓ : LineLetter Lf.period) (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters))
    (hw₁ : w₁ = [(physRoles T R).letter (.line ℓ.1 ℓ.2), (physRoles T R).letter (.odd o)])
    (hw₂ : w₂ = [(physRoles T R).letter (.odd o), (physRoles T R).letter (.line ℓ.1 ℓ.2)])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .exch ℓ o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) =
      Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (PW))) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (ofList (someL (physLetterT T R)) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (statePaletteGen (PD) (PW) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (ofList (someL (physLetterT T R)) w₂) =
      (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ _ hw₁).hom ≫
        conjAt22 pd Rd (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (Palette.exchRead Rd ℓ o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ _ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cut_form_22 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.exchGenS _ _ ℓ o) _
    rfl e1 e2

/-- **The line exchange at the cut reads as a multiple of the exchange of the reading** conjugated in the ranges of
its letters, between the readings of its words of two letters. -/
theorem cutReadingB_G_exch (ℓ : LineLetter Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) :
    ∃ s : ℂ,
      (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.exch ℓ o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_exch T R ℓ o)).hom ≫
        conjAt22 pd Rd (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (Palette.exchRead Rd ℓ o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  exact ⟨s, hs.trans (congrArg (s • ·) (cutExch_form_list pd Rd T R ℓ o _ _ (lineSigIn_exch T R ℓ o)
    (lineSigOut_exch T R ℓ o) _ (physRoles_roleOf_coupon T R (.exch ℓ o)) h _ _))⟩

end Exch

section Transfer

variable {pd Rd}

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- A closed scalar acting in the middle of a composite acts at its end. -/
theorem lact_sandwich (κ : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger))
    {X Y Z : DaggerKaroubi d.toComplexDagger} (v₁ : X ⟶ Y) (v₂ : Y ⟶ Z) :
    v₁ ≫ Palette.lact κ Y ≫ v₂ = (v₁ ≫ v₂) ≫ Palette.lact κ Z := by
  rw [← Category.assoc, Palette.lact_natural, Category.assoc, ← Palette.lact_natural]

/-- The conjugation by an implementer of a family in any module. -/
def implConj (I : UnitImpl Blk B) {N : Type*} [AddCommMonoid N] [Module ℂ N] (m : Blk → Fin B → Fin B → N)
    (i : Blk) (p q : Fin B) : N :=
  ∑ r, ∑ s, (I.W i r p * I.Wi i q s) • m (I.blk i) r s

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- A conjugation by an implementer commutes with composition by isomorphisms on both sides. -/
theorem implConj_iso {X Y : DaggerKaroubi d.toComplexDagger} (I : UnitImpl Blk B) (W : X ≅ Y)
    (m : Blk → Fin B → Fin B → (Y ⟶ Y)) (i : Blk) (p q : Fin B) :
    W.hom ≫ implConj I m i p q ≫ W.inv = implConj I (fun j r s => W.hom ≫ m j r s ≫ W.inv) i p q := by
  unfold implConj
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

/-- **The fibre of a conjugation by an implementer is the conjugation of the fibres.** -/
theorem fibreMor_implConj {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab) {L' : Type} {F : Alphabet L'}
    (R' : GeneratedReading (DaggerKaroubi.monoidalDagger d) F) {X Y : Word L'} (I : UnitImpl Blk B)
    (m : Blk → Fin B → Fin B → (R'.w X ⟶ R'.w Y)) (i : Blk) (p q : Fin B) (a c : Lab) :
    R'.fibreMor Pl (implConj I m i p q) a c = I.conj (fun j r s => R'.fibreMor Pl (m j r s) a c) i p q := by
  unfold implConj UnitImpl.conj
  simp only [GeneratedReading.fibreMor_sum, GeneratedReading.fibreMor_smul]

/-- **The left units move through the even weight at the cut onto the units of the neutral image.** -/
theorem cut_evenFieldL_at (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (r : Fin Lf.period) (hk : RoleParity (CompiledRole.evenField r :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))) (o : Bool)
    (cL : CompiledLetter Lf.period) (hL : cL = .line r false) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (i : Blk) (p q : Fin B) :
    conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) ≫
        cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd r false o (f i p q)) (some cA) i p q =
      (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some cA) i p q) ≫
        conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) := by
  subst hL hA
  exact conj21_R _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.evenField_lmulA_read Rd r hk o (f i p q))

/-- **The right units pass the even weight at the cut.** -/
theorem cut_evenFieldR_at (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (r : Fin Lf.period) (hk : RoleParity (CompiledRole.evenField r :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r false) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (i : Blk) (p q : Fin B) :
    conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) ≫ cutLetterUnitR pd Rd f (some cA) i p q =
      (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some cA) i p q) ≫
        conjAt21 pd Rd cL _ hL cA _ hA cA _ hA (Palette.evenFieldRead Rd r hk) := by
  subst hL hA
  exact conj21_R _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.evenField_rmulA_read Rd r hk (f i p q))

/-- **The left units move through the odd weight at the cut onto the left action of the neutral image.** -/
theorem cut_oddFieldL_at (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (r : Fin Lf.period) (o : Bool) (hk : RoleParity (CompiledRole.oddField r o :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))) (o' : Bool)
    (cL : CompiledLetter Lf.period) (hL : cL = .line r (!o)) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (i : Blk) (p q : Fin B) :
    conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) ≫
        cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd r (!o) o' (f i p q)) (some cX) i p q =
      (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some cA) i p q) ≫
        conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) := by
  subst hL hA hX
  exact conj21_R _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.oddField_lmulA_read Rd r o hk o' (f i p q))

/-- **The right units pass the odd weight at the cut onto the right action through the split.** -/
theorem cut_oddFieldR_at (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (r : Fin Lf.period) (o : Bool) (hk : RoleParity (CompiledRole.oddField r o :
      CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    (cL : CompiledLetter Lf.period) (hL : cL = .line r (!o)) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (i : Blk) (p q : Fin B) :
    conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) ≫ cutLetterUnitR pd Rd f (some cX) i p q =
      (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some cA) i p q) ≫
        conjAt21 pd Rd cL _ hL cA _ hA cX _ hX (Palette.oddFieldRead Rd r o hk) := by
  subst hL hA hX
  exact conj21_R _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.oddField_splitActX_read Rd r o hk (f i p q))

/-- **The left units move through the line exchange at the cut onto the left action of the neutral image.** -/
theorem cut_exchL_at (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (ℓ : LineLetter Lf.period) (o o' : Bool) (cL : CompiledLetter Lf.period) (hL : cL = .line ℓ.1 ℓ.2)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (i : Blk) (p q : Fin B) :
    conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) ≫
        (cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd ℓ.1 ℓ.2 o' (f i p q)) (some cX) i p q ⊗ₘ 𝟙 _) =
      (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some cX) i p q) ≫
        conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) := by
  subst hL hX
  exact conj22_RL _ _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.exch_leftActX_read Rd ℓ o o' (f i p q))

/-- **The right units move through the line exchange at the cut onto the right action of the neutral image.** -/
theorem cut_exchR_at (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (ℓ : LineLetter Lf.period) (o o' : Bool) (cL : CompiledLetter Lf.period) (hL : cL = .line ℓ.1 ℓ.2)
    (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (i : Blk) (p q : Fin B) :
    conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) ≫
        (cutLetterUnitR pd Rd (fun i p q => Palette.lineAlpha Rd ℓ.1 ℓ.2 o' (f i p q)) (some cX) i p q ⊗ₘ 𝟙 _) =
      (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some cX) i p q) ≫
        conjAt22 pd Rd cL _ hL cX _ hX cX _ hX cL _ hL (Palette.exchRead Rd ℓ o) := by
  subst hL hX
  exact conj22_RL _ _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.exch_splitActX_read Rd ℓ o o' (f i p q))

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **Closed scalars before a family of maps tensored with an identity act at the end.** -/
theorem lact_comb_tensor {T' : Type} [Fintype T'] {X Y Z : DaggerKaroubi d.toComplexDagger} (W : X ≅ Y ⊗ Z)
    (κ : T' → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger))) (U : T' → (Y ⟶ Y)) :
    W.hom ≫ ((∑ w, Palette.lact (κ w) Y ≫ U w) ⊗ₘ 𝟙 Z) ≫ W.inv =
      ∑ w, (W.hom ≫ (U w ⊗ₘ 𝟙 Z) ≫ W.inv) ≫ Palette.lact (κ w) X := by
  rw [sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (Palette.lact (κ w) Y ≫ U w) ⊗ₘ 𝟙 Z = Palette.lact (κ w) (Y ⊗ Z) ≫ (U w ⊗ₘ 𝟙 Z) := by
    rw [← Palette.lact_whiskerRight, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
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

/-- **The left units of the neutral image on `A`, read on the fibres at `(a, c)`, are the units conjugated by the
line implementer at `a`.** -/
theorem fibre_lineAlpha_units (r : Fin Lf.period) (dd o : Bool) (cA : CompiledLetter Lf.period) (hA : cA = .even)
    {X : Word (PLetter Lf.period)} (W : (cutReadingB pd Rd).w X ≅ (cutReadingB pd Rd).w (.letter (some cA)))
    (i : Blk) (p q : Fin B) (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ cutLetterUnitL pd Rd
        (fun i p q => Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) (some cA) i p q ≫ W.inv) a c =
      (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ implConj (Palette.lineImpl horth hMD hDM hf hc hx
        (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r dd
          o) (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cA)) i p q ≫
        W.inv) a c := by
  subst hA
  rw [implConj_iso, fibreMor_implConj]
  refine Eq.trans ?_ (Palette.lineImpl_spec horth hMD hDM hf hc hx _ (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a)
    (Palette.evL_adjoint _ Pl a) hB r dd o _ i p q)
  change (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (cutIncl pd Rd .even ≫
    lmulA _ _ Rd (Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) ≫ cutOut pd Rd .even) ≫ W.inv) a c = _
  rw [Palette.lineAlpha_expand horth hDM hc hx, Palette.lmulA_sum]
  simp only [Palette.lmulA_scalar, Preadditive.comp_sum, Preadditive.sum_comp, GeneratedReading.fibreMor_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s _ => ?_
  have hmove : W.hom ≫ (cutIncl pd Rd .even ≫ (Palette.lact (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o)
      (i, p, q) (j, r', s)) _ ≫ lmulA _ _ Rd (coordPt u (cc (j, r', s)))) ≫ cutOut pd Rd .even) ≫ W.inv =
      (W.hom ≫ (cutIncl pd Rd .even ≫ lmulA _ _ Rd (coordPt u (cc (j, r', s))) ≫ cutOut pd Rd .even) ≫
        W.inv) ≫ Palette.lact (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) (j, r', s)) _ := by
    calc _ = (W.hom ≫ cutIncl pd Rd .even) ≫ Palette.lact (Palette.autCoeff Rd u cc D
          (Palette.lineAlpha Rd r dd o) (i, p, q) (j, r', s)) _ ≫
          (lmulA _ _ Rd (coordPt u (cc (j, r', s))) ≫ cutOut pd Rd .even ≫ W.inv) := by
          simp only [Category.assoc]
      _ = ((W.hom ≫ cutIncl pd Rd .even) ≫ (lmulA _ _ Rd (coordPt u (cc (j, r', s))) ≫ cutOut pd Rd .even ≫
          W.inv)) ≫ Palette.lact (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) (j, r', s)) _ :=
          lact_sandwich _ _ _
      _ = _ := by simp only [Category.assoc]
  rw [hmove, Palette.fibreMor_comp_lact]
  rfl

/-- **The left units of the neutral image on an odd strand, read on the fibres at `(a, c)`, are the units conjugated by
the
line implementer at `a`.** -/
theorem fibre_lineAlpha_unitsX (r : Fin Lf.period) (dd o : Bool) (o' : Bool) (cA : CompiledLetter Lf.period)
    (hA : cA = .odd o')
    {X : Word (PLetter Lf.period)} (W : (cutReadingB pd Rd).w X ≅ (cutReadingB pd Rd).w (.letter (some cA)))
    (i : Blk) (p q : Fin B) (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ cutLetterUnitL pd Rd
        (fun i p q => Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) (some cA) i p q ≫ W.inv) a c =
      (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ implConj (Palette.lineImpl horth hMD hDM hf hc hx
        (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r dd
          o) (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cA)) i p q ≫
        W.inv) a c := by
  subst hA
  rw [implConj_iso, fibreMor_implConj]
  refine Eq.trans ?_ (Palette.lineImpl_spec horth hMD hDM hf hc hx _ (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a)
    (Palette.evL_adjoint _ Pl a) hB r dd o _ i p q)
  change (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (cutIncl pd Rd (.odd o') ≫
    leftActX _ _ Rd o' (Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) ≫ cutOut pd Rd (.odd o')) ≫ W.inv) a c =
      _
  rw [Palette.lineAlpha_expand horth hDM hc hx, Palette.leftActX_sum]
  simp only [Palette.leftActX_scalar, Preadditive.comp_sum, Preadditive.sum_comp, GeneratedReading.fibreMor_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s _ => ?_
  have hmove : W.hom ≫ (cutIncl pd Rd (.odd o') ≫ (Palette.lact (Palette.autCoeff Rd u cc D
      (Palette.lineAlpha Rd r dd o)
      (i, p, q) (j, r', s)) _ ≫ leftActX _ _ Rd o' (coordPt u (cc (j, r', s)))) ≫ cutOut pd Rd (.odd o')) ≫ W.inv =
      (W.hom ≫ (cutIncl pd Rd (.odd o') ≫ leftActX _ _ Rd o' (coordPt u (cc (j, r', s))) ≫ cutOut pd Rd (.odd o')) ≫
        W.inv) ≫ Palette.lact (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) (j, r', s)) _ := by
    calc _ = (W.hom ≫ cutIncl pd Rd (.odd o')) ≫ Palette.lact (Palette.autCoeff Rd u cc D
          (Palette.lineAlpha Rd r dd o) (i, p, q) (j, r', s)) _ ≫
          (leftActX _ _ Rd o' (coordPt u (cc (j, r', s))) ≫ cutOut pd Rd (.odd o') ≫ W.inv) := by
          simp only [Category.assoc]
      _ = ((W.hom ≫ cutIncl pd Rd (.odd o')) ≫ (leftActX _ _ Rd o' (coordPt u (cc (j, r', s))) ≫
          cutOut pd Rd (.odd o') ≫
          W.inv)) ≫ Palette.lact (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) (j, r', s)) _ :=
          lact_sandwich _ _ _
      _ = _ := by simp only [Category.assoc]
  rw [hmove, Palette.fibreMor_comp_lact]
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- Implementer conjugation on a tensor product. -/
theorem implConj_tensor {Y Z : DaggerKaroubi d.toComplexDagger} (I : UnitImpl Blk B)
    (m : Blk → Fin B → Fin B → (Y ⟶ Y)) (i : Blk) (p q : Fin B) :
    implConj I m i p q ⊗ₘ 𝟙 Z = implConj I (fun j r s => m j r s ⊗ₘ 𝟙 Z) i p q := by
  simp only [implConj, tensorHom_id, sum_whiskerRight, MonoidalLinear.smul_whiskerRight]

include horth hDM hc hx in
/-- **The left units of the neutral image on an odd strand are the units with the closed-scalar coefficients of the
neutral image.** -/
theorem cutUnitX_lineAlpha_expand (r : Fin Lf.period) (dd o o' : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o') (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) (some cX) i p q =
      ∑ w : Blk × Fin B × Fin B, Palette.lact (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) w) _ ≫
        cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cX) w.1 w.2.1 w.2.2 := by
  subst hX
  change cutIncl pd Rd (.odd o') ≫ leftActX _ _ Rd o' (Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) ≫
    cutOut pd Rd (.odd o') = _
  rw [Palette.lineAlpha_expand horth hDM hc hx, Palette.leftActX_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Palette.leftActX_scalar, ← Category.assoc, ← Category.assoc, Palette.lact_natural, Category.assoc,
    Category.assoc]
  rfl

/-- **The left units of the neutral image on the first letter of two, read on the fibres at `(a, c)`, are the units
conjugated by the line implementer at `a`.** -/
theorem fibre_lineAlpha_unitsX_fst (r : Fin Lf.period) (dd o o' : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o') {Y : DaggerKaroubi d.toComplexDagger} {X : Word (PLetter Lf.period)}
    (W : (cutReadingB pd Rd).w X ≅ (cutReadingB pd Rd).w (.letter (some cX)) ⊗ Y) (i : Blk) (p q : Fin B)
    (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (cutLetterUnitL pd Rd
        (fun i p q => Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) (some cX) i p q ⊗ₘ 𝟙 Y) ≫ W.inv) a c =
      (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (implConj (Palette.lineImpl horth hMD hDM hf hc hx
        (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r dd
          o) (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cX)) i p q ⊗ₘ 𝟙 Y) ≫
        W.inv) a c := by
  rw [implConj_tensor, implConj_iso, fibreMor_implConj]
  refine Eq.trans ?_ (Palette.lineImpl_spec horth hMD hDM hf hc hx _ (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a)
    (Palette.evL_adjoint _ Pl a) hB r dd o _ i p q)
  rw [cutUnitX_lineAlpha_expand horth hDM hc hx r dd o o' cX hX, lact_comb_tensor, GeneratedReading.fibreMor_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Palette.fibreMor_comp_lact]
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- A closed scalar acting from the right in the middle of a composite acts at its end. -/
theorem ract_sandwich (κ : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger))
    {X Y Z : DaggerKaroubi d.toComplexDagger} (v₁ : X ⟶ Y) (v₂ : Y ⟶ Z) :
    v₁ ≫ Palette.ract κ Y ≫ v₂ = (v₁ ≫ v₂) ≫ Palette.ract κ Z := by
  rw [← Category.assoc, Palette.ract_natural, Category.assoc, ← Palette.ract_natural]

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- The two actions of closed scalars agree on a retract when they agree on the object. -/
theorem lact_ract_retract {A Bo : DaggerKaroubi d.toComplexDagger} (i : A ⟶ Bo) (o : Bo ⟶ A) (hio : i ≫ o = 𝟙 A)
    (κ κ' : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger))
    (h : Palette.lact κ Bo = Palette.ract κ' Bo) : Palette.lact κ A = Palette.ract κ' A := by
  calc Palette.lact κ A = (i ≫ o) ≫ Palette.lact κ A := by rw [hio, Category.id_comp]
    _ = i ≫ Palette.lact κ Bo ≫ o := (lact_sandwich κ i o).symm
    _ = (i ≫ o) ≫ Palette.ract κ' A := by rw [h, ract_sandwich]
    _ = Palette.ract κ' A := by rw [hio, Category.id_comp]

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **Closed scalars acting from the right before a family of maps tensored with an identity act at the end**, when
they act on the tensored object from the left as other scalars from the right. -/
theorem ract_comb_tensor {T' : Type} [Fintype T'] {X Y Z : DaggerKaroubi d.toComplexDagger} (W : X ≅ Y ⊗ Z)
    (κ κ'' : T' → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger)))
    (hκ : ∀ w, Palette.lact (κ w) Z = Palette.ract (κ'' w) Z) (U : T' → (Y ⟶ Y)) :
    W.hom ≫ ((∑ w, Palette.ract (κ w) Y ≫ U w) ⊗ₘ 𝟙 Z) ≫ W.inv =
      ∑ w, (W.hom ≫ (U w ⊗ₘ 𝟙 Z) ≫ W.inv) ≫ Palette.ract (κ'' w) X := by
  rw [sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : (Palette.ract (κ w) Y ≫ U w) ⊗ₘ 𝟙 Z = Palette.ract (κ'' w) (Y ⊗ Z) ≫ (U w ⊗ₘ 𝟙 Z) := by
    have e1 : (Palette.ract (κ w) Y ≫ U w) ⊗ₘ 𝟙 Z = (Palette.ract (κ w) Y ⊗ₘ 𝟙 Z) ≫ (U w ⊗ₘ 𝟙 Z) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [e1, tensorHom_id, Palette.ract_whiskerRight_lact, hκ, Palette.whiskerLeft_ract]
  rw [e, Category.assoc, ract_sandwich]

include horth hDM hc hx in
/-- **The right units of the neutral image on an odd strand are the units with the closed-scalar coefficients of the
neutral image acting from the right.** -/
theorem cutUnitXR_lineAlpha_expand (r : Fin Lf.period) (dd o o' : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o') (i : Blk) (p q : Fin B) :
    cutLetterUnitR pd Rd (fun i p q => Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) (some cX) i p q =
      ∑ w : Blk × Fin B × Fin B, Palette.ract (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd r dd o) (i, p, q) w) _ ≫
        cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cX) w.1 w.2.1 w.2.2 := by
  subst hX
  change cutIncl pd Rd (.odd o') ≫ splitActX _ _ Rd o' (Palette.lineAlpha Rd r dd o (coordPt u (cc (i, p, q)))) ≫
    cutOut pd Rd (.odd o') = _
  rw [Palette.lineAlpha_expand horth hDM hc hx, Palette.splitActX_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Palette.splitActX_scalar, ← Category.assoc, ← Category.assoc, Palette.ract_natural, Category.assoc,
    Category.assoc]
  rfl

omit [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)] in
/-- **A closed scalar on the left of a line at the cut acts as its transport on the right.** -/
theorem cut_lineThetaR (ℓ : LineLetter Lf.period) (cL : CompiledLetter Lf.period) (hL : cL = .line ℓ.1 ℓ.2)
    (κ : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger)) :
    Palette.lact κ ((cutReadingB pd Rd).w (.letter (some cL))) =
      Palette.ract (Palette.lineThetaR Rd ℓ.1 ℓ.2 κ) ((cutReadingB pd Rd).w (.letter (some cL))) := by
  subst hL
  exact lact_ract_retract (cutIncl pd Rd _) (cutOut pd Rd _)
    (Rd.rangeIncl_out (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) _) κ _
    (Palette.lineThetaR_spec Rd ℓ.1 ℓ.2 κ)

/-- **The right units of the neutral image on the odd letter before a line, read on the fibres at `(a, c)`, are the
units conjugated by the line implementer at the transport to `c`.** -/
theorem fibre_lineAlpha_unitsXR_fst (ℓ : LineLetter Lf.period) (o o' : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o') (cL : CompiledLetter Lf.period) (hL : cL = .line ℓ.1 ℓ.2) {X : Word (PLetter Lf.period)}
    (W : (cutReadingB pd Rd).w X ≅ (cutReadingB pd Rd).w (.letter (some cX)) ⊗
      (cutReadingB pd Rd).w (.letter (some cL))) (i : Blk) (p q : Fin B) (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (cutLetterUnitR pd Rd
        (fun i p q => Palette.lineAlpha Rd ℓ.1 ℓ.2 o (coordPt u (cc (i, p, q)))) (some cX) i p q ⊗ₘ 𝟙 _) ≫ W.inv) a c =
      (cutReadingB pd Rd).fibreMor Pl (W.hom ≫ (implConj (Palette.lineImpl horth hMD hDM hf hc hx
        (Palette.evRLine Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 c)
        (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 c) hB ℓ.1 ℓ.2 o)
          (cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q))) (some cX)) i p q ⊗ₘ 𝟙 _) ≫
        W.inv) a c := by
  rw [implConj_tensor, implConj_iso, fibreMor_implConj]
  refine Eq.trans ?_ (Palette.lineImpl_spec horth hMD hDM hf hc hx _ (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 c)
    (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 c) hB ℓ.1 ℓ.2 o _ i p q)
  rw [cutUnitXR_lineAlpha_expand horth hDM hc hx ℓ.1 ℓ.2 o o' cX hX,
    ract_comb_tensor W _ (fun w => Palette.lineThetaR Rd ℓ.1 ℓ.2
      (Palette.autCoeff Rd u cc D (Palette.lineAlpha Rd ℓ.1 ℓ.2 o) (i, p, q) w))
      (fun w => cut_lineThetaR ℓ cL hL _), GeneratedReading.fibreMor_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Palette.fibreMor_comp_ract]
  rfl

variable (pd Rd) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The left unit law of the even weight at the cut** (Lemma 17.8): the left half of the field
`hmEvenField`, the output units conjugated by the line implementer at the left label. -/
theorem cutUnits_evenFieldL {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF (Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a)
        (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r false false)
        (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))) (cutSigOut T R (.evenField r)) 0 i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
          (cutSigIn T R (.evenField r)) 1 i p q a c := by
  obtain ⟨s, hk', hs⟩ := cutReadingB_G_evenField pd Rd T R r h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_evenField T R r)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r false))) _ (cutL_eq (.line r false))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (Palette.evenFieldRead Rd r hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hIn := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitL pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_evenField T R r) (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun _ _ => rfl) a c
  set I := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a)
    (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r false false with hI
  have hH : ∀ a' b', unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q a' b' =
      (cutReadingB pd Rd).fibreMor Pl (implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter .even))) i p q) a' b' := fun a' b' =>
    (fibreMor_implConj Pl (cutReadingB pd Rd) I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter .even))) i p q a' b').symm
  have hOut := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) x) i p q a b)
    _ _ (lineSigOut_evenField T R r) _ hH a c
  have kL := cut_evenFieldL_at (pd := pd) (Rd := Rd) (fun i p q => coordPt u (cc (i, p, q))) r hk' false _
    (cutL_eq (.line r false)) _ (cutL_eq .even) i p q
  have hrep := fibre_lineAlpha_units horth hMD hDM hf hc hx hB Pl r false false _ (cutL_eq .even)
    (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)) i p q a c
  have hrep' : (cutReadingB pd Rd).fibreMor Pl
      ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).hom ≫
        implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
          ((someL (physLetterT T R)) ((physRoles T R).letter .even))) i p q ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).inv) a c =
      (cutReadingB pd Rd).fibreMor Pl
      ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).hom ≫
        cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd r false false (coordPt u (cc (i, p, q))))
          ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).inv) a c :=
    hrep.symm
  change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 1 a c
  rw [hOut, hF, hIn, hrep']
  exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kL) a c

/-- **The right unit law of the even weight at the cut** (Lemma 17.8: `T(z e) = T(z) e`): the right half of the field
`hmEvenField`, with the trivial implementer. -/
theorem cutUnits_evenFieldR (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.evenField r)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF (UnitImpl.refl Blk B) (cutUnitR pd Rd Pl f))
        (cutSigOut T R (.evenField r)) 0 i p q a c * cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitR pd Rd Pl f) (cutSigIn T R (.evenField r)) 1 i p q a c := by
  rw [unitConjF_refl]
  obtain ⟨s, hk', hs⟩ := cutReadingB_G_evenField pd Rd T R r h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.evenField r) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_evenField T R r)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r false))) _ (cutL_eq (.line r false))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even) (Palette.evenFieldRead Rd r hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_evenField T R r)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hIn := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_evenField T R r) (cutLetterUnitR pd Rd f
      ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun _ _ => rfl) a c
  have hOut := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b)
    _ _ (lineSigOut_evenField T R r) (cutLetterUnitR pd Rd f
      ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun _ _ => rfl) a c
  have kR := cut_evenFieldR_at (pd := pd) (Rd := Rd) f r hk' _ (cutL_eq (.line r false)) _ (cutL_eq .even) i p q
  change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 1 a c
  rw [hOut, hF, hIn]
  exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kR) a c

/-- **The left unit law of the odd weight at the cut** (Lemma 17.8): the left half of the field
`hmOddField`, the output units conjugated by the line implementer at the left label. -/
theorem cutUnits_oddFieldL {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF (Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a)
        (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r (!o) false)
        (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))) (cutSigOut T R (.oddField r o)) 0 i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
          (cutSigIn T R (.oddField r o)) 1 i p q a c := by
  obtain ⟨s, hk', hs⟩ := cutReadingB_G_oddField pd Rd T R r o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddField T R r o)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hIn := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitL pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_oddField T R r o) (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun _ _ => rfl) a c
  set I := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a)
    (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB r (!o) false with hI
  have hH : ∀ a' b', unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q a' b' =
      (cutReadingB pd Rd).fibreMor Pl (implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q) a' b' := fun a' b' =>
    (fibreMor_implConj Pl (cutReadingB pd Rd) I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q a' b').symm
  have hOut := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) x) i p q a b)
    _ _ (lineSigOut_oddField T R r o) _ hH a c
  have kL := cut_oddFieldL_at (pd := pd) (Rd := Rd) (fun i p q => coordPt u (cc (i, p, q))) r o hk' false _
    (cutL_eq (.line r (!o))) _ (cutL_eq .even) _ (cutL_eq (.odd o)) i p q
  have hrep := fibre_lineAlpha_unitsX horth hMD hDM hf hc hx hB Pl r (!o) false o _ (cutL_eq (.odd o))
    (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)) i p q a c
  have hrep' : (cutReadingB pd Rd).fibreMor Pl
      ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).hom ≫
        implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).inv) a c =
      (cutReadingB pd Rd).fibreMor Pl
      ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).hom ≫
        cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd r (!o) false (coordPt u (cc (i, p, q))))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).inv) a c :=
    hrep.symm
  change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 1 a c
  rw [hOut, hF, hIn, hrep']
  exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kL) a c

/-- **The right unit law of the odd weight at the cut** (Lemma 17.8: `T(z e) = T(z) e`): the right half of the field
`hmOddField`, with the trivial implementer. -/
theorem cutUnits_oddFieldR (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (r : Fin Lf.period) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.oddField r o)))) (i : Blk) (p q : Fin B) (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF (UnitImpl.refl Blk B) (cutUnitR pd Rd Pl f))
        (cutSigOut T R (.oddField r o)) 0 i p q a c * cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitR pd Rd Pl f) (cutSigIn T R (.oddField r o)) 1 i p q a c := by
  rw [unitConjF_refl]
  obtain ⟨s, hk', hs⟩ := cutReadingB_G_oddField pd Rd T R r o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.oddField r o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_oddField T R r o)).hom ≫
        conjAt21 pd Rd (physLetterT T R ((physRoles T R).letter (.line r (!o)))) _ (cutL_eq (.line r (!o)))
          (physLetterT T R ((physRoles T R).letter .even)) _ (cutL_eq .even)
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (Palette.oddFieldRead Rd r o hk') ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (lineSigOut_oddField T R r o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hIn := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_oddField T R r o) (cutLetterUnitR pd Rd f
      ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun _ _ => rfl) a c
  have hOut := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b)
    _ _ (lineSigOut_oddField T R r o) (cutLetterUnitR pd Rd f
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q) (fun _ _ => rfl) a c
  have kR := cut_oddFieldR_at (pd := pd) (Rd := Rd) f r o hk' _ (cutL_eq (.line r (!o))) _ (cutL_eq .even) _
    (cutL_eq (.odd o)) i p q
  change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 1 a c
  rw [hOut, hF, hIn]
  exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kR) a c

/-- **The left unit law of the line exchange at the cut** (Lemma 17.8: `D(a z) = alpha(a) D(z)`;
Lemma 17.27): the left half of the field `hmExch`,
the output units conjugated by the line implementer at the left label. -/
theorem cutUnits_exchL {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) (i : Blk) (p q : Fin B)
    (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF (Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a)
        (Palette.evL_comp _ Pl a) (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB ℓ.1 ℓ.2 false)
        (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))) (cutSigOut T R (.exch ℓ o)) 0 i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
          (cutSigIn T R (.exch ℓ o)) 1 i p q a c := by
  obtain ⟨s, hs⟩ := cutReadingB_G_exch pd Rd T R ℓ o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_exch T R ℓ o)).hom ≫
        conjAt22 pd Rd (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (Palette.exchRead Rd ℓ o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hIn := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitL pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_exch T R ℓ o) (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q) (fun _ _ => rfl) a c
  set I := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evLAdd _ Pl a) (Palette.evL_comp _ Pl a)
    (Palette.evL_id _ Pl a) (Palette.evL_adjoint _ Pl a) hB ℓ.1 ℓ.2 false with hI
  have hH : ∀ a' b', unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q a' b' =
      (cutReadingB pd Rd).fibreMor Pl (implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q) a' b' := fun a' b' =>
    (fibreMor_implConj Pl (cutReadingB pd Rd) I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q a' b').symm
  have hOut := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => unitConjF I (cutUnitL pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigOut_exch T R ℓ o) _ hH a c
  have kL := cut_exchL_at (pd := pd) (Rd := Rd) (fun i p q => coordPt u (cc (i, p, q))) ℓ o false _
    (cutL_eq (.line ℓ.1 ℓ.2)) _ (cutL_eq (.odd o)) i p q
  have hrep := fibre_lineAlpha_unitsX_fst horth hMD hDM hf hc hx hB Pl ℓ.1 ℓ.2 false o _ (cutL_eq (.odd o))
    (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)) i p q a c
  have hrep' : (cutReadingB pd Rd).fibreMor Pl
      ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).hom ≫
        (implConj I (cutLetterUnitL pd Rd (fun i p q => coordPt u (cc (i, p, q)))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q ⊗ₘ 𝟙 _) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) a c =
      (cutReadingB pd Rd).fibreMor Pl
      ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).hom ≫
        (cutLetterUnitL pd Rd (fun i p q => Palette.lineAlpha Rd ℓ.1 ℓ.2 false (coordPt u (cc (i, p, q))))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q ⊗ₘ 𝟙 _) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) a c :=
    hrep.symm
  change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 1 a c
  rw [hOut, hF, hIn, hrep']
  exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kL) a c

/-- **The right unit law of the line exchange at the cut** (Lemma 17.8: `D(z e) = D(z) alpha(e)`;
Lemma 17.27): the right half of the field
`hmExch`, the output units conjugated by the line implementer at the transport of the right label across the line. -/
theorem cutUnits_exchR {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (ℓ : LineLetter Lf.period)
    (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.exch ℓ o)))) (i : Blk) (p q : Fin B)
    (a c : Lab) :
    cutShape T R (cutPlain pd Rd Pl) (unitConjF (Palette.lineImpl horth hMD hDM hf hc hx
        (Palette.evRLine Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 c)
        (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 c)
        hB ℓ.1 ℓ.2 false)
        (cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))) (cutSigOut T R (.exch ℓ o)) 0 i p q a c *
        cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c =
      cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c *
        cutShape T R (cutPlain pd Rd Pl) (cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
          (cutSigIn T R (.exch ℓ o)) 1 i p q a c := by
  obtain ⟨s, hs⟩ := cutReadingB_G_exch pd Rd T R ℓ o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.exch ℓ o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigIn_exch T R ℓ o)).hom ≫
        conjAt22 pd Rd (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))
          (physLetterT T R ((physRoles T R).letter (.line ℓ.1 ℓ.2))) _ (cutL_eq (.line ℓ.1 ℓ.2))
          (Palette.exchRead Rd ℓ o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hIn := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => cutUnitR pd Rd Pl (fun i p q => coordPt u (cc (i, p, q))) ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigIn_exch T R ℓ o) (cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q) (fun _ _ => rfl) a c
  set I := Palette.lineImpl horth hMD hDM hf hc hx (Palette.evRLine Rd Pl ℓ.1 ℓ.2 c)
    (Palette.evRLine_comp Rd Pl ℓ.1 ℓ.2 c) (Palette.evRLine_id Rd Pl ℓ.1 ℓ.2 c)
    (Palette.evRLine_adjoint Rd Pl ℓ.1 ℓ.2 c) hB ℓ.1 ℓ.2 false with hI
  have hH : ∀ a' b', unitConjF I (cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q a' b' =
      (cutReadingB pd Rd).fibreMor Pl (implConj I (cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q) a' b' := fun a' b' =>
    (fibreMor_implConj Pl (cutReadingB pd Rd) I (cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q)))
        ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q a' b').symm
  have hOut := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R))
    (fun x a b => unitConjF I (cutUnitR pd Rd Pl fun i p q => coordPt u (cc (i, p, q)))
      ((someL (physLetterT T R)) x) i p q a b)
    _ _ _ (lineSigOut_exch T R ℓ o) _ hH a c
  have kL := cut_exchR_at (pd := pd) (Rd := Rd) (fun i p q => coordPt u (cc (i, p, q))) ℓ o false _
    (cutL_eq (.line ℓ.1 ℓ.2)) _ (cutL_eq (.odd o)) i p q
  have hrep := fibre_lineAlpha_unitsXR_fst horth hMD hDM hf hc hx hB Pl ℓ false o _ (cutL_eq (.odd o)) _
    (cutL_eq (.line ℓ.1 ℓ.2))
    (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)) i p q a c
  have hrep' : (cutReadingB pd Rd).fibreMor Pl
      ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).hom ≫
        (implConj I (cutLetterUnitR pd Rd (fun i p q => coordPt u (cc (i, p, q)))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o)))) i p q ⊗ₘ 𝟙 _) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) a c =
      (cutReadingB pd Rd).fibreMor Pl
      ((wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).hom ≫
        (cutLetterUnitR pd Rd (fun i p q => Palette.lineAlpha Rd ℓ.1 ℓ.2 false (coordPt u (cc (i, p, q))))
          ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p q ⊗ₘ 𝟙 _) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (lineSigOut_exch T R ℓ o)).inv) a c :=
    hrep.symm
  change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 1 a c
  rw [hOut, hF, hIn, hrep']
  exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kL) a c

end Transfer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
