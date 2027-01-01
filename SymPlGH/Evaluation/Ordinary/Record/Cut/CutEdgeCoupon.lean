module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceMaps
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsX
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedProductRead
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The edge at the cut reads as a multiple of the edge of the odd strand

See Lemmas 17.27 and 17.20. A generator between right-nested words of one letter, read as a map `g` of
the letter after regrouping by the unitors (`gen11_read`), reads at the cut as `g` conjugated by the inclusion and the
projection of the range of the letter, between the readings of the words (`cut_form_11`, from the pure monoidal
identity `form11_coherence`). So the edge coupon at the cut reads as a multiple of the edge of the odd strand in the
range of its letter (`cutReadingB_G_edge`), and so does the edge as a map of its letter (`cutReadingB_G_edgeLetter`,
through `G_letterMap`).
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

/-- **A generator between right-nested words of one letter, regrouped by the unitors, determines its reading.** -/
theorem gen11_read {X : Word (PLetter L.period)} (g : (statePalette P words).Gen (.tensor X .empty) (.tensor X .empty))
    (h : R.w X ⟶ R.w X)
    (hg : R.diag (fun g => stateGenH P words g) (.comp (.adjoint (.unitR X)) (.comp (.gen g) (.unitR X))) = h) :
    R.G (stateGenH P words g) = (wordOneIso R X).hom ≫ h ≫ (wordOneIso R X).inv := by
  rw [← hg]
  simp only [GeneratedReading.diag]
  change _ = (wordOneIso R X).hom ≫ (d.adjoint (wordOneIso R X).hom ≫ R.G (stateGenH P words g) ≫
    (wordOneIso R X).hom) ≫ (wordOneIso R X).inv
  rw [adjoint_wordOneIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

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

/-- **The coherence of a map of one letter through the ranges.** -/
theorem form11_coherence {a z ta A Z TA : C} (ez : ta ≅ a ⊗ z) (eZ : TA ≅ A ⊗ Z) (e0 : z ≅ 𝟙_ C) (eO : Z ≅ 𝟙_ C)
    (i : a ⟶ A) (o : A ⟶ a) (g : A ⟶ A) :
    (ez.hom ≫ (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ eZ.inv) ≫
        (eZ.hom ≫ (A ◁ eO.hom) ≫ (ρ_ A).hom ≫ g ≫ (ρ_ A).inv ≫ (A ◁ eO.inv) ≫ eZ.inv) ≫
          eZ.hom ≫ (o ⊗ₘ (eO.hom ≫ e0.inv)) ≫ ez.inv =
      ez.hom ≫ (a ◁ e0.hom) ≫ (ρ_ a).hom ≫ i ≫ g ≫ o ≫ (ρ_ a).inv ≫ (a ◁ e0.inv) ≫ ez.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  have p1 : (i ⊗ₘ (e0.hom ≫ eO.inv)) ≫ A ◁ eO.hom ≫ (ρ_ A).hom = a ◁ e0.hom ≫ (ρ_ a).hom ≫ i := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality]
  have p2 : (ρ_ A).inv ≫ A ◁ eO.inv ≫ (o ⊗ₘ (eO.hom ≫ e0.inv)) = o ≫ (ρ_ a).inv ≫ a ◁ e0.inv := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id_assoc,
      MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% p1, reassoc_of% p2]

end Coherence

section Generic

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {n : ℕ} (σ : Fin n → L)

/-- **A map between words of one letter as a map of the letter reads between the readings of the words.** -/
theorem G_letterMap (w₁ w₂ : List (Fin n)) (x : Fin n) (h₁ : w₁ = [x]) (h₂ : w₂ = [x])
    (c : F.homSpan (ofList σ w₁) (ofList σ w₂)) :
    Rd.G (RegularFibre.letterMap σ w₁ w₂ x h₁ h₂ c) =
      (wordOne Rd σ w₁ x h₁).inv ≫ Rd.G c ≫ (wordOne Rd σ w₂ x h₂).hom := by
  subst h₁ h₂
  change Rd.G ⟨(oneRead σ x).1 * (c.1 * (RegularFibre.unitRInv (F := F) (.letter (σ x))).1),
    F.comp_mem (F.comp_mem (RegularFibre.unitRInv _).2 c.2) (oneRead σ x).2⟩ = _
  rw [Rd.G_comp ⟨c.1 * (RegularFibre.unitRInv (F := F) (.letter (σ x))).1,
      F.comp_mem (RegularFibre.unitRInv _).2 c.2⟩ (oneRead σ x),
    Rd.G_comp (RegularFibre.unitRInv (F := F) (.letter (σ x))) c, G_unitRInv, G_oneRead]
  simp only [wordOne, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc]

end Generic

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

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- **A generator of one letter reads at the cut as its map conjugated in the range of the letter**, between the
readings of the words of one letter. -/
theorem cut_form_11 (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀)
    (gen : (statePalette (PD) (PW)).Gen (.tensor (.letter (some d₀)) .empty) (.tensor (.letter (some d₀)) .empty))
    (g : Rd.w (.letter (some d₀)) ⟶ Rd.w (.letter (some d₀)))
    (hg : Rd.diag (fun g => stateGenH (PD) (PW) g) (.comp (.adjoint (.unitR _)) (.comp (.gen gen) (.unitR _))) = g)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c₀)) .empty)) =
      Rd.w (.tensor (.letter (some d₀)) .empty))
    (e2 : Rd.w (.tensor (.letter (some d₀)) .empty) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (.tensor (.letter (some c₀)) .empty))) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (.tensor (.letter (some c₀)) .empty) ≫ eqToHom e1 ≫ Rd.G (stateGenH (PD) (PW) gen) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (.tensor (.letter (some c₀)) .empty) =
      ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _).hom ≫
        (cutInclAt pd Rd c₀ d₀ h₀ ≫ g ≫ cutOutAt pd Rd c₀ d₀ h₀) ≫
        ((cutReadingB pd Rd).e _ _ ≪≫ whiskerLeftIso _ (cutReadingB pd Rd).e₀ ≪≫ ρ_ _).inv := by
  subst h₀
  have hi : Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
      (.tensor (.letter (some c₀)) .empty) ≫ eqToHom e1 =
        wordInclC pd Rd (.tensor (.letter (some c₀)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have ho : eqToHom e2 ≫ Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z)
      (Palette.stateZRealization_expands pd.Z) (.tensor (.letter (some c₀)) .empty) =
        wordOutC pd Rd (.tensor (.letter (some c₀)) .empty) ⟨Option.some_ne_none _, trivial⟩ := rfl
  have hc : cutInclAt pd Rd c₀ c₀ rfl ≫ g ≫ cutOutAt pd Rd c₀ c₀ rfl = cutIncl pd Rd c₀ ≫ g ≫ cutOut pd Rd c₀ :=
    rfl
  rw [← Category.assoc, hi, ho, Palette.gen11_read gen g hg, hc,
    wordInclC_tensor pd Rd (.letter (some c₀)) .empty (Option.some_ne_none _) trivial, wordInclC_empty,
    wordInclC_letter,
    wordOutC_tensor pd Rd (.letter (some c₀)) .empty (Option.some_ne_none _) trivial, wordOutC_empty,
    wordOutC_letter]
  simp only [Palette.wordOneIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  refine (form11_coherence ((cutReadingB pd Rd).e _ _) (Rd.e _ _) (cutReadingB pd Rd).e₀ Rd.e₀
    (cutIncl pd Rd c₀) (cutOut pd Rd c₀) g).trans ?_
  rfl

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- At the cut, the edge coupon reads as a multiple of the edge of the odd strand. -/
theorem cutEdge_form_list (o : Bool) (w₁ w₂ : List (Fin (physTables T R).letters))
    (hw₁ : w₁ = [(physRoles T R).letter (.odd o)]) (hw₂ : w₂ = [(physRoles T R).letter (.odd o)])
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (hk : k = .edge o) (hpar : RoleParity k)
    (e1 : Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₁)) =
      Rd.w (Palette.roleWord k.input))
    (e2 : Rd.w (Palette.roleWord (k.output (PW))) =
      Rd.w ((Palette.stateZRealization (PD) (PW) pd.Z).realize (ofList (someL (physLetterT T R)) w₂))) :
    Rd.rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
        (ofList (someL (physLetterT T R)) w₁) ≫ eqToHom e1 ≫
        Rd.G (stateGenH (PD) (PW) (Palette.statePaletteGen (PD) (PW) (Palette.PalGen.role k hpar))) ≫ eqToHom e2 ≫
          Rd.rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z)
            (ofList (someL (physLetterT T R)) w₂) =
      (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) w₁ _ hw₁).hom ≫
          (cutInclAt pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) ≫
            Palette.edgeReadX _ _ Rd o ≫
            cutOutAt pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))) ≫
          (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) w₂ _ hw₂).inv := by
  subst hw₁ hw₂ hk
  exact cut_form_11 pd Rd _ _ (cutL_eq _) (Palette.edgeGenS _ _ o) _ rfl e1 e2

/-- **The edge coupon at the cut reads as a multiple of the edge of the odd strand** in the range of its letter,
between the readings of its words of one letter. -/
theorem cutReadingB_G_edge (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) :
    ∃ s : ℂ, (cutReadingB pd Rd).G (cutCoupon (pd := pd) T R (.edge o) h) =
      s • ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_edge T R o)).hom ≫
          (cutInclAt pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) ≫
            Palette.edgeReadX _ _ Rd o ≫
            cutOutAt pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))) ≫
          (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigOut_edge T R o)).inv) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_gRZ pd Rd T R _ h
  exact ⟨s, hs.trans (congrArg (s • ·) (cutEdge_form_list pd Rd T R o _ _ (cutSigIn_edge T R o)
    (cutSigOut_edge T R o) _ (physRoles_roleOf_coupon T R (.edge o)) h _ _))⟩

/-- **The edge of an odd letter at the cut reads as a multiple of the edge of the odd strand** in the range of the
letter Lemma 17.20. -/
theorem cutReadingB_G_edgeLetter (o : Bool) (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.edge o)))) :
    ∃ s : ℂ, (cutReadingB pd Rd).G (edgeLetter (pd := pd) T R o h) =
      s • (cutInclAt pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o)) ≫
            Palette.edgeReadX _ _ Rd o ≫
            cutOutAt pd Rd (physLetterT T R ((physRoles T R).letter (.odd o))) _ (cutL_eq (.odd o))) := by
  obtain ⟨s, hs⟩ := cutReadingB_G_edge pd Rd T R o h
  refine ⟨s, (G_letterMap (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigIn_edge T R o)
    (cutSigOut_edge T R o) (cutCoupon (pd := pd) T R (.edge o) h)).trans ?_⟩
  rw [hs]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
