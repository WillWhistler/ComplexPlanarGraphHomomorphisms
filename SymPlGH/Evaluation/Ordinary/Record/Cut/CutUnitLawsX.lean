module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRoleForms

/-!
# The unit laws of the split at the cut

See Section 17.

The adjoint split is a right action of the strand commuting with the left action (`splitAdj_leftActX`), associative
(`splitAdj_middle`, `splitAdj_rmulA`), so by the Frobenius law of the split (`splitReadX_frob`) the split carries the
left action of its odd input to its odd output (`split_leftActX`), the right action through the split of its input by
a matrix unit to the right multiplication of its output `A` (`split_splitActX_units`) and balances the right action of
its odd output with the left multiplication of its output `A` (`split_middle_units`), the multiplications by matrix
units moving through the cup of the strand (`cupA_lmulA_rmulA_units`, `cupA_rmulA_lmulA_units`). Conjugated in the
ranges of the letters (`conj12_L`, `conj12_R`, `conj12_M`) and read through the reading of the split at the cut
(`cutReadingB_G_split`), these give the field `hmSplit` (`cutUnits_split`).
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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The adjoint split commutes with the left action.** -/
theorem splitAdj_leftActX (o : Bool) (z : 𝟙_ Q ⟶ R.w αA) :
    (leftActX P words R o z ▷ R.w αA) ≫ d.adjoint (splitReadX P words R o) =
      d.adjoint (splitReadX P words R o) ≫ leftActX P words R o z := by
  rw [leftActX_eq]
  simp only [comp_whiskerRight, Category.assoc]
  rw [leftReadX_split, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]
  monoidal

/-- **The adjoint split is associative**: a right action on the odd strand before it is a left multiplication of
the strand after it. -/
theorem splitAdj_middle (o : Bool) (z : 𝟙_ Q ⟶ R.w αA) :
    (splitActX P words R o z ▷ R.w αA) ≫ d.adjoint (splitReadX P words R o) =
      (R.w (.letter (some (CompiledLetter.odd o))) ◁ lmulA P words R z) ≫ d.adjoint (splitReadX P words R o) := by
  rw [splitActX_eq]
  simp only [comp_whiskerRight, Category.assoc]
  rw [splitReadX_assoc, associator_naturality_middle_assoc]
  unfold lmulA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- **The split carries the left action of its input to its odd output.** -/
theorem split_leftActX (o : Bool) (z : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R o z ≫ splitReadX P words R o =
      splitReadX P words R o ≫ (leftActX P words R o z ▷ R.w αA) := by
  rw [splitReadX_frob]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← splitAdj_leftActX, comp_whiskerRight, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- **The adjoint split is a right action**: a right multiplication of the strand before it is a right action
through the split after it. -/
theorem splitAdj_rmulA (o : Bool) (z : 𝟙_ Q ⟶ R.w αA) :
    (R.w (.letter (some (CompiledLetter.odd o))) ◁ rmulA P words R z) ≫ d.adjoint (splitReadX P words R o) =
      d.adjoint (splitReadX P words R o) ≫ splitActX P words R o z := by
  have h := splitReadX_assoc P words R o
  have h' : (R.w (.letter (some (CompiledLetter.odd o))) ◁ mulReadA P words R) ≫ d.adjoint (splitReadX P words R o) =
      (α_ _ _ _).inv ≫ (d.adjoint (splitReadX P words R o) ▷ R.w αA) ≫ d.adjoint (splitReadX P words R o) := by
    rw [h, Iso.inv_hom_id_assoc]
  rw [splitActX_eq]
  unfold rmulA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h', rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  monoidal

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter
    (some CompiledLetter.even : PLetter L.period)))}

/-- **The cup of the strand carries a left multiplication by a matrix unit on its first leg to a right
multiplication on its second.** -/
theorem cupA_lmulA_rmulA_units (hf : StateMatrixUnits P words R f) (i : Blk) (p q : Fin B) :
    (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (lmulA P words R (f i p q) ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (R.w αA ◁ rmulA P words R (f i p q)) := by
  simp only [Category.assoc]
  rw [copy_lmulA_units hf, copy_rmulA_units hf, reassoc_of% (unitReadA_lmulA P words R (f i p q)),
    reassoc_of% (unitReadA_rmulA P words R (f i p q))]

/-- **The cup of the strand carries a right multiplication by a matrix unit on its first leg to a left
multiplication on its second.** -/
theorem cupA_rmulA_lmulA_units (hf : StateMatrixUnits P words R f) (i : Blk) (p q : Fin B) :
    (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (rmulA P words R (f i p q) ▷ R.w αA) =
      (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ (R.w αA ◁ lmulA P words R (f i p q)) := by
  simp only [Category.assoc]
  rw [copy_middle_units hf]

/-- **The split carries the right action through the split of its input by a matrix unit to the right
multiplication of its output `A`.** -/
theorem split_splitActX_units (hf : StateMatrixUnits P words R f) (o : Bool) (i : Blk) (p q : Fin B) :
    splitActX P words R o (f i p q) ≫ splitReadX P words R o =
      splitReadX P words R o ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ rmulA P words R (f i p q)) := by
  rw [splitReadX_frob]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, splitAdj_middle, comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, cupA_lmulA_rmulA_units hf, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

/-- **The split balances the right action through the split of its odd output by a matrix unit with the left
multiplication of its output `A`.** -/
theorem split_middle_units (hf : StateMatrixUnits P words R f) (o : Bool) (i : Blk) (p q : Fin B) :
    splitReadX P words R o ≫ (splitActX P words R o (f i p q) ▷ R.w αA) =
      splitReadX P words R o ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ lmulA P words R (f i p q)) := by
  rw [splitReadX_frob]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← splitAdj_rmulA, comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, cupA_rmulA_lmulA_units hf, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits stateGenH
  statePaletteGen PalGen leftActX splitActX lmulA rmulA splitReadX)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Conj12

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a a₁ a₂ A A₁ A₂ : C} (i : a ⟶ A) (o : A ⟶ a)
  (i₁ : a₁ ⟶ A₁) (o₁ : A₁ ⟶ a₁) (i₂ : a₂ ⟶ A₂) (o₂ : A₂ ⟶ a₂) (g : A ⟶ A₁ ⊗ A₂)

/-- A map from one letter to two conjugated by split inclusions carries a conjugated action on its first output. -/
theorem conj12_L (hoi : o ≫ i = 𝟙 A) (hoi₁ : o₁ ≫ i₁ = 𝟙 A₁) (u : A₁ ⟶ A₁) (u' : A ⟶ A)
    (h : g ≫ (u ▷ A₂) = u' ≫ g) :
    (i ≫ g ≫ (o₁ ⊗ₘ o₂)) ≫ ((i₁ ≫ u ≫ o₁) ⊗ₘ 𝟙 a₂) = (i ≫ u' ≫ o) ≫ (i ≫ g ≫ (o₁ ⊗ₘ o₂)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hoi, reassoc_of% hoi₁, Category.comp_id]
  rw [← reassoc_of% h, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- A map from one letter to two conjugated by split inclusions carries a conjugated action on its second output. -/
theorem conj12_R (hoi : o ≫ i = 𝟙 A) (hoi₂ : o₂ ≫ i₂ = 𝟙 A₂) (u : A₂ ⟶ A₂) (u' : A ⟶ A)
    (h : g ≫ (A₁ ◁ u) = u' ≫ g) :
    (i ≫ g ≫ (o₁ ⊗ₘ o₂)) ≫ (𝟙 a₁ ⊗ₘ (i₂ ≫ u ≫ o₂)) = (i ≫ u' ≫ o) ≫ (i ≫ g ≫ (o₁ ⊗ₘ o₂)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hoi, reassoc_of% hoi₂, Category.comp_id]
  rw [← reassoc_of% h, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- A map from one letter to two conjugated by split inclusions keeps a balance of actions on its two outputs. -/
theorem conj12_M (hoi₁ : o₁ ≫ i₁ = 𝟙 A₁) (hoi₂ : o₂ ≫ i₂ = 𝟙 A₂) (u₁ : A₁ ⟶ A₁) (u₂ : A₂ ⟶ A₂)
    (h : g ≫ (u₁ ▷ A₂) = g ≫ (A₁ ◁ u₂)) :
    (i ≫ g ≫ (o₁ ⊗ₘ o₂)) ≫ ((i₁ ≫ u₁ ≫ o₁) ⊗ₘ 𝟙 a₂) = (i ≫ g ≫ (o₁ ⊗ₘ o₂)) ≫ (𝟙 a₁ ⊗ₘ (i₂ ≫ u₂ ≫ o₂)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hoi₁, reassoc_of% hoi₂, Category.comp_id]
  have hl : (u₁ ≫ o₁) ⊗ₘ o₂ = (u₁ ▷ A₂) ≫ (o₁ ⊗ₘ o₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hr : o₁ ⊗ₘ (u₂ ≫ o₂) = (A₁ ◁ u₂) ≫ (o₁ ⊗ₘ o₂) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hl, hr, reassoc_of% h]

end Conj12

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
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

/-- A compiled letter read back through the numbering of the letters is itself. -/
theorem cutL_eq (c : CompiledLetter Lf.period) : (compiledLetterIdx Lf.period).symm (compiledLetterIdx Lf.period c) =
    c :=
  Equiv.symm_apply_apply _ _

section Words

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- The input word of the split is the odd letter. -/
theorem cutSigIn_split (o : Bool) : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)] := by
  rw [cutSigIn, (physRoles T R).input_eq]
  rfl

/-- The output word of the split is the odd letter and `A`. -/
theorem cutSigOut_split (o : Bool) :
    cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even] := by
  rw [cutSigOut, (physRoles T R).output_eq]
  rfl

end Words

variable {pd Rd}

/-- The projection of the reading of a compiled letter onto its range followed by the inclusion is the identity. -/
theorem cutOut_incl' (c : CompiledLetter Lf.period) : cutOut pd Rd c ≫ cutIncl pd Rd c = 𝟙 _ :=
  Palette.recordZ_rangeOut_incl pd.Z Rd c

/-- **The left units move through the split at the cut onto its odd output.** -/
theorem cut_splitL_at (o : Bool) (cX : CompiledLetter Lf.period) (hX : cX = .odd o) (cA : CompiledLetter Lf.period)
    (hA : cA = .even) (i : Blk) (p q : Fin B) :
    conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) ≫ (cutLetterUnitL pd Rd f (some cX) i p q ⊗ₘ 𝟙 _) =
      cutLetterUnitL pd Rd f (some cX) i p q ≫ conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) := by
  subst hX hA
  exact conj12_L _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.split_leftActX o (f i p q)).symm

/-- **The right units move through the split at the cut onto its output `A`.** -/
theorem cut_splitR_at (hf : StateMatrixUnits _ _ Rd f) (o : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) (cA : CompiledLetter Lf.period) (hA : cA = .even) (i : Blk) (p q : Fin B) :
    conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) ≫ (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some cA) i p q) =
      cutLetterUnitR pd Rd f (some cX) i p q ≫ conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) := by
  subst hX hA
  exact conj12_R _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _
    (Palette.split_splitActX_units hf o i p q).symm

/-- **The split at the cut balances the right units of its odd output with the left units of its output `A`.** -/
theorem cut_splitM_at (hf : StateMatrixUnits _ _ Rd f) (o : Bool) (cX : CompiledLetter Lf.period)
    (hX : cX = .odd o) (cA : CompiledLetter Lf.period) (hA : cA = .even) (i : Blk) (p q : Fin B) :
    conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) ≫ (cutLetterUnitR pd Rd f (some cX) i p q ⊗ₘ 𝟙 _) =
      conjAt12 pd Rd cX _ hX cX _ hX cA _ hA (splitReadX _ _ Rd o) ≫
          (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some cA) i p q) := by
  subst hX hA
  exact conj12_M _ _ _ _ _ _ (cutOut_incl' _) (cutOut_incl' _) _ _ (Palette.split_middle_units hf o i p q)

section Split

variable (pd Rd)
variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- At the cut, the split coupon satisfies its unit law. -/
theorem cutSplit_form_list (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters)) (hw₁ : w₁ =
    [((physRoles T R).letter (.odd o))])
    (hw₂ : w₂ = [((physRoles T R).letter (.odd o)),
        ((physRoles T R).letter .even)]) (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hk : k = .split o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale
        frt hr₀ hrh₀ hW₀) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) = Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))) =
      Rd.w ((Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt
          hr₀ hrh₀ hW₀) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    Rd.rangeIncl (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
        scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) (ofList (someL (physLetterT T R)) w₁) ≫
        eqToHom e1 ≫
        Rd.G (stateGenH (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (statePaletteGen (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀
            hW₀) (PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag
              scale frt hr₀ hrh₀ hW₀) pd.Z) (Palette.stateZRealization_expands pd.Z) (ofList (someL (physLetterT T R))
              w₂) =
      (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ hw₁).hom ≫
          conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R
          ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter .even)) _
          (cutL_eq .even) (splitReadX _ _ Rd o) ≫
          (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ _ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cut_form_12 pd Rd _ _ (cutL_eq _) _ _ (cutL_eq _) _ _ (cutL_eq _) (Palette.splitGenS _ _ o) _ rfl e1 e2

/-- **The split at the cut reads as a multiple of the split of the odd strand** conjugated in the ranges of its
letters, between the readings of its words of one and two letters. -/
theorem cutReadingB_G_split (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) :
    ∃ s : ℂ, (cutReadingB pd Rd).G ⟨gRZ T R pd.Z ((physRoles T R).coupon (.split o)) h, (gRZ_rRealB pd T R _ h).mem⟩ =
      s • ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_split T R o)).hom ≫
          conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R
          ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter .even)) _
          (cutL_eq .even) (splitReadX _ _ Rd o) ≫
        (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_split T R o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  exact ⟨s, hs.trans (congrArg (s • ·) (cutSplit_form_list pd Rd T R o _ _ (cutSigIn_split T R o)
    (cutSigOut_split T R o) _ (physRoles_roleOf_coupon T R (.split o)) h _ _))⟩

end Split

section SplitField

variable (pd Rd) {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The unit law of the split at the cut** Section 17: the field `hmSplit` of the inputs of the records
assembly at the cut, for matrix units of the neutral algebra. -/
theorem cutUnits_split (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawSplit T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R o h i p q a c
  obtain ⟨s, hs⟩ := cutReadingB_G_split pd Rd T R o h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) (.split o) h a c =
      s • (cutReadingB pd Rd).fibreMor Pl ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_split
      T R o)).hom ≫
      conjAt12 pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R
          ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) (physLetterT T R ((physRoles T R).letter .even)) _
          (cutL_eq .even) (splitReadX _ _ Rd o) ≫
          (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_split T R o)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hL0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_split T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p
        q) (fun _ _ => rfl) a c
  have hR0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_split T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p
        q) (fun _ _ => rfl) a c
  have hL1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_split T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p
        q) (fun _ _ => rfl) a c
  have hR1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_split T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter (.odd o))) i p
        q) (fun _ _ => rfl) a c
  have hL2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_split T R o) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hR2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_split T R o) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have kL := cut_splitL_at (pd := pd) (Rd := Rd) (f := f) o _ (cutL_eq (.odd o)) _ (cutL_eq .even) i p q
  have kR := cut_splitR_at (pd := pd) (Rd := Rd) hf o _ (cutL_eq (.odd o)) _ (cutL_eq .even) i p q
  have kM := cut_splitM_at (pd := pd) (Rd := Rd) hf o _ (cutL_eq (.odd o)) _ (cutL_eq .even) i p q
  refine ⟨?_, ?_, ?_⟩
  · change shapeAt _ _ _ _ 0 a c * _ = _ * shapeAt _ _ _ _ 0 a c
    rw [hL1, hF, hL0]
    exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kL) a c
  · change shapeAt _ _ _ _ 1 a c * _ = _ * shapeAt _ _ _ _ 0 a c
    rw [hR2, hF, hR0]
    exact fibreMor_comm_of_mor (cutReadingB pd Rd) Pl _ s _ _ (conj_word_comm _ _ _ _ _ kR) a c
  · change shapeAt _ _ _ _ 0 a c * _ = shapeAt _ _ _ _ 1 a c * _
    rw [hR1, hF, hL2]
    exact fibreMor_eq_after (cutReadingB pd Rd) Pl _ s _ _ (conj_word_after _ _ _ _ _ kM) a c

end SplitField

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
