module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCouponReads
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawProps
public import SymPlGH.Evaluation.Ordinary.Palette.StateCornerLaws

/-!
# The unit laws of the copy, the counit and the root at the cut

See Lemma 17.27.

For states `f` of the strand that are matrix units of the neutral algebra (`StateMatrixUnits`) the multiplications of
the strand by them move through its copy as through a coproduct: a left multiplication of the input is a left
multiplication of the first output, a right multiplication a right multiplication of the second, and a right
multiplication of the first output equals a left multiplication of the second (`copy_lmulA_units`,
`copy_rmulA_units`, `copy_middle_units`, from the laws of the product `comulA_lmulA`, `comulA_rmulA`, `comulA_middle`
and the star laws of the units). The counit sees the left and the right multiplication by a unit alike, both being
read through the unit as the involution of the unit (`counit_units`), and the root emits the unit for both
(`root_units`). Conjugated by the inclusion and the projection of the range of the letter of `A` (pure monoidal
identities, `conj_copyL` …) these are the laws of the units at the cut, and with the readings of the copy, the counit
and the root at the cut (`cutReadingB_G_copy` …) and the operators at the positions of their words (`shapeAt_wordOne`,
`shapeAt_wordTwo_fst`, `shapeAt_wordTwo_snd`) they give the fields `hmCopy`, `hmCounit` and `hmRoot` of the inputs of
the records assembly at the cut (`cutUnits_copy`, `cutUnits_counit`, `cutUnits_root`).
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
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}

variable {P words R}

/-- **A left multiplication by a matrix unit moves through the copy onto its first output.** -/
theorem copy_lmulA_units (hf : StateMatrixUnits P words R f) (i : Blk) (p q : Fin B) :
    d.adjoint (mulReadA P words R) ≫ (lmulA P words R (f i p q) ▷ R.w (.letter (some CompiledLetter.even))) =
      lmulA P words R (f i p q) ≫ d.adjoint (mulReadA P words R) := by
  have h := comulA_lmulA P words R (f i q p)
  rw [lmulA_adjoint, hf.star] at h
  exact h.symm

/-- **A right multiplication by a matrix unit moves through the copy onto its second output.** -/
theorem copy_rmulA_units (hf : StateMatrixUnits P words R f) (i : Blk) (p q : Fin B) :
    d.adjoint (mulReadA P words R) ≫ (R.w (.letter (some CompiledLetter.even)) ◁ rmulA P words R (f i p q)) =
      rmulA P words R (f i p q) ≫ d.adjoint (mulReadA P words R) := by
  have h := comulA_rmulA P words R (f i q p)
  rw [rmulA_adjoint, hf.starR] at h
  exact h.symm

/-- **The copy balances a right multiplication of its first output with a left multiplication of its second.** -/
theorem copy_middle_units (hf : StateMatrixUnits P words R f) (i : Blk) (p q : Fin B) :
    d.adjoint (mulReadA P words R) ≫ (rmulA P words R (f i p q) ▷ R.w (.letter (some CompiledLetter.even))) =
      d.adjoint (mulReadA P words R) ≫ (R.w (.letter (some CompiledLetter.even)) ◁ lmulA P words R (f i p q)) := by
  have h := comulA_middle P words R (f i q p)
  rw [rmulA_adjoint, hf.starR, lmulA_adjoint, hf.star] at h
  exact h

/-- **The counit sees the left and the right multiplication by a matrix unit alike**: both read through the unit as
the involution of the unit. -/
theorem counit_units (hf : StateMatrixUnits P words R f) (i : Blk) (p q : Fin B) :
    lmulA P words R (f i p q) ≫ d.adjoint (unitReadA P words R) =
      rmulA P words R (f i p q) ≫ d.adjoint (unitReadA P words R) := by
  have h1 : d.adjoint (lmulA P words R (f i p q) ≫ d.adjoint (unitReadA P words R)) = f i q p := by
    rw [d.adjoint_comp, d.adjoint_adjoint, lmulA_adjoint, unitReadA_lmulA, hf.star]
  have h2 : d.adjoint (rmulA P words R (f i p q) ≫ d.adjoint (unitReadA P words R)) = f i q p := by
    rw [d.adjoint_comp, d.adjoint_adjoint, rmulA_adjoint, unitReadA_rmulA, hf.starR]
  rw [← d.adjoint_adjoint (lmulA P words R (f i p q) ≫ _), h1, ← h2, d.adjoint_adjoint]

/-- **The root emits a matrix unit alike for its left and its right multiplication.** -/
theorem root_units (i : Blk) (p q : Fin B) :
    unitReadA P words R ≫ lmulA P words R (f i p q) = unitReadA P words R ≫ rmulA P words R (f i p q) := by
  rw [unitReadA_lmulA, unitReadA_rmulA]

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity statePalette StateMatrixUnits lmulA rmulA mulReadA
  unitReadA)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

section Conj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a A : C} (i : a ⟶ A) (o : A ⟶ a)

/-- A coproduct-like map conjugated by a split inclusion carries a conjugated left action to the first output. -/
theorem conj_copyL (hoi : o ≫ i = 𝟙 A) (m : A ⟶ A ⊗ A) (L : A ⟶ A) (h : m ≫ (L ▷ A) = L ≫ m) :
    (i ≫ m ≫ (o ⊗ₘ o)) ≫ ((i ≫ L ≫ o) ⊗ₘ 𝟙 a) = (i ≫ L ≫ o) ≫ (i ≫ m ≫ (o ⊗ₘ o)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hoi, Category.comp_id]
  rw [← reassoc_of% h, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

/-- A coproduct-like map conjugated by a split inclusion carries a conjugated right action to the second output. -/
theorem conj_copyR (hoi : o ≫ i = 𝟙 A) (m : A ⟶ A ⊗ A) (Rm : A ⟶ A) (h : m ≫ (A ◁ Rm) = Rm ≫ m) :
    (i ≫ m ≫ (o ⊗ₘ o)) ≫ (𝟙 a ⊗ₘ (i ≫ Rm ≫ o)) = (i ≫ Rm ≫ o) ≫ (i ≫ m ≫ (o ⊗ₘ o)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hoi, Category.comp_id]
  rw [← reassoc_of% h, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- A coproduct-like map conjugated by a split inclusion keeps its balance of a right and a left action. -/
theorem conj_copyM (hoi : o ≫ i = 𝟙 A) (m : A ⟶ A ⊗ A) (Rm L : A ⟶ A) (h : m ≫ (Rm ▷ A) = m ≫ (A ◁ L)) :
    (i ≫ m ≫ (o ⊗ₘ o)) ≫ ((i ≫ Rm ≫ o) ⊗ₘ 𝟙 a) = (i ≫ m ≫ (o ⊗ₘ o)) ≫ (𝟙 a ⊗ₘ (i ≫ L ≫ o)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% hoi, Category.comp_id]
  have hl : (Rm ≫ o) ⊗ₘ o = (Rm ▷ A) ≫ (o ⊗ₘ o) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hr : o ⊗ₘ (L ≫ o) = (A ◁ L) ≫ (o ⊗ₘ o) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hl, hr, reassoc_of% h]

/-- A counit-like map conjugated by a split inclusion sees two conjugated actions alike. -/
theorem conj_counit (hoi : o ≫ i = 𝟙 A) (e : A ⟶ 𝟙_ C) (L Rm : A ⟶ A) (h : L ≫ e = Rm ≫ e) :
    (i ≫ L ≫ o) ≫ (i ≫ e) = (i ≫ Rm ≫ o) ≫ (i ≫ e) := by
  simp only [Category.assoc, reassoc_of% hoi, h]

/-- A unit-like map conjugated by a split inclusion is carried alike by two conjugated actions. -/
theorem conj_root (hoi : o ≫ i = 𝟙 A) (e : 𝟙_ C ⟶ A) (L Rm : A ⟶ A) (h : e ≫ L = e ≫ Rm) :
    (e ≫ o) ≫ (i ≫ L ≫ o) = (e ≫ o) ≫ (i ≫ Rm ≫ o) := by
  simp only [Category.assoc, reassoc_of% hoi, reassoc_of% h]

/-- An intertwining of a map, conjugated through isomorphisms of its source and its target. -/
theorem conj_word_comm {X Y b : C} (W1 : X ≅ a) (W2 : Y ≅ b) (m : a ⟶ b) (uIn : a ⟶ a) (uOut : b ⟶ b)
    (h : m ≫ uOut = uIn ≫ m) :
    (W1.hom ≫ m ≫ W2.inv) ≫ (W2.hom ≫ uOut ≫ W2.inv) = (W1.hom ≫ uIn ≫ W1.inv) ≫ (W1.hom ≫ m ≫ W2.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

/-- An agreement after a map, conjugated through isomorphisms of its source and its target. -/
theorem conj_word_after {X Y b : C} (W1 : X ≅ a) (W2 : Y ≅ b) (m : a ⟶ b) (u u' : b ⟶ b) (h : m ≫ u = m ≫ u') :
    (W1.hom ≫ m ≫ W2.inv) ≫ (W2.hom ≫ u ≫ W2.inv) = (W1.hom ≫ m ≫ W2.inv) ≫ (W2.hom ≫ u' ≫ W2.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

/-- An agreement before a map, conjugated through isomorphisms of its source and its target. -/
theorem conj_word_before {X Y b : C} (W1 : X ≅ a) (W2 : Y ≅ b) (m : a ⟶ b) (u u' : a ⟶ a) (h : u ≫ m = u' ≫ m) :
    (W1.hom ≫ u ≫ W1.inv) ≫ (W1.hom ≫ m ≫ W2.inv) = (W1.hom ≫ u' ≫ W1.inv) ≫ (W1.hom ≫ m ≫ W2.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

end Conj


section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {L : Type} {F : Alphabet L} (Rd : GeneratedReading d F) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **Operators intertwined by a map have intertwined fibres**, also against a multiple of the map. -/
theorem fibreMor_comm_of_mor {X Y : Word L} (g : Rd.w X ⟶ Rd.w Y) (s : ℂ) (uX : Rd.w X ⟶ Rd.w X)
    (uY : Rd.w Y ⟶ Rd.w Y) (h : g ≫ uY = uX ≫ g) (a c : Lab) :
    Rd.fibreMor Pl uY a c * (s • Rd.fibreMor Pl g a c) = (s • Rd.fibreMor Pl g a c) * Rd.fibreMor Pl uX a c := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Rd.fibreMor_comp, ← Rd.fibreMor_comp, h]

/-- **Operators agreeing after a map have fibres agreeing after it.** -/
theorem fibreMor_eq_after {X Y : Word L} (g : Rd.w X ⟶ Rd.w Y) (s : ℂ) (u u' : Rd.w Y ⟶ Rd.w Y)
    (h : g ≫ u = g ≫ u') (a c : Lab) :
    Rd.fibreMor Pl u a c * (s • Rd.fibreMor Pl g a c) = Rd.fibreMor Pl u' a c * (s • Rd.fibreMor Pl g a c) := by
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Rd.fibreMor_comp, ← Rd.fibreMor_comp, h]

/-- **Operators agreeing before a map have fibres agreeing before it.** -/
theorem fibreMor_eq_before {X Y : Word L} (g : Rd.w X ⟶ Rd.w Y) (s : ℂ) (u u' : Rd.w X ⟶ Rd.w X)
    (h : u ≫ g = u' ≫ g) (a c : Lab) :
    (s • Rd.fibreMor Pl g a c) * Rd.fibreMor Pl u a c = (s • Rd.fibreMor Pl g a c) * Rd.fibreMor Pl u' a c := by
  rw [Matrix.smul_mul, Matrix.smul_mul, ← Rd.fibreMor_comp, ← Rd.fibreMor_comp, h]

end Fibre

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
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
    Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}

section Morphisms

variable {pd Rd} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

/-- The adjoint of the inclusion of the range of a compiled letter is the projection onto it. -/
theorem adjoint_cutIncl (c : CompiledLetter Lf.period) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd Rd c) = cutOut pd Rd c :=
  GeneratedReading.adjoint_rangeIncl (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z) Rd _

/-- The adjoint of the projection onto the range of a compiled letter is the inclusion of the range. -/
theorem adjoint_cutOut (c : CompiledLetter Lf.period) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutOut pd Rd c) = cutIncl pd Rd c :=
  GeneratedReading.adjoint_rangeOut (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z) Rd _

/-- The projection of the reading of a compiled letter onto its range followed by the inclusion is the identity. -/
theorem cutOut_incl (c : CompiledLetter Lf.period) : cutOut pd Rd c ≫ cutIncl pd Rd c = 𝟙 _ :=
  Palette.recordZ_rangeOut_incl pd.Z Rd c

/-- The adjoint of the product of the strand read in the range of a letter equal to `A`. -/
theorem adjoint_mulCutAt_even :
    (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd .even rfl) =
      cutIncl pd Rd .even ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ Rd) ≫
        (cutOut pd Rd .even ⊗ₘ cutOut pd Rd .even) := by
  change (DaggerKaroubi.monoidalDagger d).adjoint
    ((cutIncl pd Rd .even ⊗ₘ cutIncl pd Rd .even) ≫ mulReadA _ _ Rd ≫ cutOut pd Rd .even) = _
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    Palette.adjoint_tensorHom_monoidal, adjoint_cutIncl, adjoint_cutOut, Category.assoc]

/-- The adjoint of the unit of the strand read in the range of a letter equal to `A`. -/
theorem adjoint_unitCutAt_even :
    (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd Rd .even rfl) =
      cutIncl pd Rd .even ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitReadA _ _ Rd) := by
  change (DaggerKaroubi.monoidalDagger d).adjoint (unitReadA _ _ Rd ≫ cutOut pd Rd .even) = _
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_cutOut]

/-- **The left units move through the copy at the cut onto its first output.** -/
theorem cut_copyL_at (c : CompiledLetter Lf.period) (hc : c = .even) (hf : StateMatrixUnits _ _ Rd f)
    (i : Blk) (p q : Fin B) :
    (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) ≫
        (cutLetterUnitL pd Rd f (some c) i p q ⊗ₘ 𝟙 _) =
      cutLetterUnitL pd Rd f (some c) i p q ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) := by
  subst hc
  rw [adjoint_mulCutAt_even]
  exact conj_copyL _ _ (cutOut_incl _) _ _ (Palette.copy_lmulA_units hf i p q)

/-- **The right units move through the copy at the cut onto its second output.** -/
theorem cut_copyR_at (c : CompiledLetter Lf.period) (hc : c = .even) (hf : StateMatrixUnits _ _ Rd f)
    (i : Blk) (p q : Fin B) :
    (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) ≫
        (𝟙 _ ⊗ₘ cutLetterUnitR pd Rd f (some c) i p q) =
      cutLetterUnitR pd Rd f (some c) i p q ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) := by
  subst hc
  rw [adjoint_mulCutAt_even]
  exact conj_copyR _ _ (cutOut_incl _) _ _ (Palette.copy_rmulA_units hf i p q)

/-- **The copy at the cut balances a right unit of its first output with a left unit of its second.** -/
theorem cut_copyM_at (c : CompiledLetter Lf.period) (hc : c = .even) (hf : StateMatrixUnits _ _ Rd f)
    (i : Blk) (p q : Fin B) :
    (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) ≫
        (cutLetterUnitR pd Rd f (some c) i p q ⊗ₘ 𝟙 _) =
      (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd Rd c hc) ≫
        (𝟙 _ ⊗ₘ cutLetterUnitL pd Rd f (some c) i p q) := by
  subst hc
  rw [adjoint_mulCutAt_even]
  exact conj_copyM _ _ (cutOut_incl _) _ _ _ (Palette.copy_middle_units hf i p q)

/-- **The counit at the cut sees the left and the right units alike.** -/
theorem cut_counit_at (c : CompiledLetter Lf.period) (hc : c = .even) (hf : StateMatrixUnits _ _ Rd f)
    (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd Rd f (some c) i p q ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd Rd c hc) =
      cutLetterUnitR pd Rd f (some c) i p q ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd Rd c hc) := by
  subst hc
  rw [adjoint_unitCutAt_even]
  exact conj_counit _ _ (cutOut_incl _) _ _ _ (Palette.counit_units hf i p q)

/-- **The root at the cut emits the left and the right units alike.** -/
theorem cut_root_at (c : CompiledLetter Lf.period) (hc : c = .even) (i : Blk) (p q : Fin B) :
    unitCutAt pd Rd c hc ≫ cutLetterUnitL pd Rd f (some c) i p q =
      unitCutAt pd Rd c hc ≫ cutLetterUnitR pd Rd f (some c) i p q := by
  subst hc
  exact conj_root _ _ (cutOut_incl _) _ _ _ (Palette.root_units i p q)

end Morphisms

section Fields

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The unit law of the copy at the cut** (Lemma 17.19): the field `hmCopy` of the inputs of the records assembly at
the cut, for matrix units of the neutral algebra. -/
theorem cutUnits_copy (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawCopy T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R h i p q a c
  obtain ⟨s, hs⟩ := cutReadingB_G_copy pd Rd T R h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) .copy h a c =
      s • (cutReadingB pd Rd).fibreMor Pl ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_copy T
      R)).hom ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (mulCut pd Rd) ≫
          (wordTwo (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ _ (cutSigOut_copy T R)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hL0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_copy T R) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun
        _ _ => rfl) a c
  have hR0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_copy T R) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q) (fun
        _ _ => rfl) a c
  have hL1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_copy T R) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hR1 := shapeAt_wordTwo_fst (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_copy T R) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hL2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_copy T R) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hR2 := shapeAt_wordTwo_snd (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _ _
    (cutSigOut_copy T R) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have kL := cut_copyL_at (pd := pd) (Rd := Rd) _ cutL_even_eq hf i p q
  have kR := cut_copyR_at (pd := pd) (Rd := Rd) _ cutL_even_eq hf i p q
  have kM := cut_copyM_at (pd := pd) (Rd := Rd) _ cutL_even_eq hf i p q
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

/-- **The unit law of the counit at the cut** (Lemma 17.19): the field `hmCounit` of the inputs of the records assembly
at the cut, for matrix units of the neutral algebra. -/
theorem cutUnits_counit (hf : StateMatrixUnits _ _ Rd f) :
    UnitLawCounit T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R h i p q a c
  obtain ⟨s, hs⟩ := cutReadingB_G_counit pd Rd T R h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) .counit h a c = s • (cutReadingB pd Rd).fibreMor Pl
      ((wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigIn_counit T R)).hom ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (unitCut pd Rd) ≫
        (wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (cutSigOut_counit T R)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hL0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_counit T R) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hR0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigIn_counit T R) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have k := cut_counit_at (pd := pd) (Rd := Rd) _ cutL_even_eq hf i p q
  change _ * shapeAt _ _ _ _ 0 a c = _ * shapeAt _ _ _ _ 0 a c
  rw [hL0, hR0, hF]
  exact fibreMor_eq_before (cutReadingB pd Rd) Pl _ s _ _ (conj_word_before _ _ _ _ _ k) a c

/-- **The unit law of the root at the cut** (Lemma 17.19): the field `hmRoot` of the inputs of the records assembly at
the cut, for matrix units of the neutral algebra. -/
theorem cutUnits_root :
    UnitLawRoot T (cutPlain pd Rd Pl) (cutUnitL pd Rd Pl f) (cutUnitR pd Rd Pl f) := by
  intro extra R h i p q a c
  obtain ⟨s, hs⟩ := cutReadingB_G_root pd Rd T R h
  have hF : cutRoleF T R (cutPlain pd Rd Pl) .root h a c = s • (cutReadingB pd Rd).fibreMor Pl
      ((wordZero (cutReadingB pd Rd) (someL (physLetterT T R)) _ (cutSigIn_root T R)).hom ≫ unitCut pd Rd ≫
        (wordOne (cutReadingB pd Rd) (someL (physLetterT T R)) _ _ (cutSigOut_root T R)).inv) a c := by
    show (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G ⟨_, _⟩) a c = _
    rw [hs, GeneratedReading.fibreMor_smul]
  have hL0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitL pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigOut_root T R) (cutLetterUnitL pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have hR0 := shapeAt_wordOne (cutReadingB pd Rd) Pl (cutPlain pd Rd Pl) (someL (physLetterT T R)) (fun x a b =>
      cutUnitR pd Rd Pl f ((someL (physLetterT T R)) x) i p q a b) _ _
    (cutSigOut_root T R) (cutLetterUnitR pd Rd f ((someL (physLetterT T R)) ((physRoles T R).letter .even)) i p q)
        (fun _ _ => rfl) a c
  have k := cut_root_at (pd := pd) (Rd := Rd) (f := f) _ cutL_even_eq i p q
  change shapeAt _ _ _ _ 0 a c * _ = shapeAt _ _ _ _ 0 a c * _
  rw [hL0, hR0, hF]
  exact fibreMor_eq_after (cutReadingB pd Rd) Pl _ s _ _ (conj_word_after _ _ _ _ _ k) a c

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
