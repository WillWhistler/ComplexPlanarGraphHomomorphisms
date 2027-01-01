module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockLink

/-!
# The block idempotents of the units on the odd letters at the cut

See Lemmas 17.16 and 17.19. On the typed `X` and its dual the left and
right units of the assembly at the cut are the actions of the vector units through the left action `actLX` and the
right action `actRX` of the strand. When the diagonal sums of the vectors are the components of global block states
`e_i`, the diagonal sums of these units are the lifted fibres of the left action and of the split action of `e_i`
on the odd strands (`cut_hlinkL_odd_of_states`, `cut_hlinkR_odd_of_states`): in the ranges of the letters, the read
actions are the conjugates of the actions of the palette (`pointLMul_actLX`, `pointRMul_actRX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter leftActX splitActX leftReadX splitReadX leftActX_eq
  splitActX_eq)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

universe u v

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
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))

/-- The inclusion of the range of a compiled letter equal to `d` into the reading of `d`. -/
def cutInclTo (c e : CompiledLetter Lf.period) (h : c = e) :
    (cutReadingB pd R).w (.letter (some c)) ⟶ R.w (.letter (some e)) := by
  subst h
  exact cutIncl pd R c

/-- The projection of the reading of `d` onto the range of a compiled letter equal to `d`. -/
def cutOutFrom (c e : CompiledLetter Lf.period) (h : c = e) :
    R.w (.letter (some e)) ⟶ (cutReadingB pd R).w (.letter (some c)) := by
  subst h
  exact cutOut pd R c

/-- The even outclusion followed by the inclusion is the identity. -/
theorem cutOutEven_inclTo (c : CompiledLetter Lf.period) (h : c = .even) :
    cutOutEven pd R c h ≫ cutInclTo pd R c _ h = 𝟙 _ := by
  subst h
  exact cutOut_incl (pd := pd) (Rd := R) .even

/-- Conjugation of a two-to-one map along equal letters is given by the cut inclusions and
    outclusions. -/
theorem conjAt21_eq (c₁ d₁ : CompiledLetter Lf.period) (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period)
    (h₂ : c₂ = d₂) (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀)
    (g : R.w (.letter (some d₁)) ⊗ R.w (.letter (some d₂)) ⟶ R.w (.letter (some d₀))) :
    conjAt21 pd R c₁ d₁ h₁ c₂ d₂ h₂ c₀ d₀ h₀ g =
      (cutInclTo pd R c₁ d₁ h₁ ⊗ₘ cutInclTo pd R c₂ d₂ h₂) ≫ g ≫ cutOutFrom pd R c₀ d₀ h₀ := by
  subst h₀ h₁ h₂
  rfl

/-- The adjoint of a conjugated one-to-two map along equal letters. -/
theorem adjoint_conjAt12_eq (c₀ d₀ : CompiledLetter Lf.period) (h₀ : c₀ = d₀) (c₁ d₁ : CompiledLetter Lf.period)
    (h₁ : c₁ = d₁) (c₂ d₂ : CompiledLetter Lf.period) (h₂ : c₂ = d₂)
    (g : R.w (.letter (some d₀)) ⟶ R.w (.letter (some d₁)) ⊗ R.w (.letter (some d₂))) :
    (DaggerKaroubi.monoidalDagger d).adjoint (conjAt12 pd R c₀ d₀ h₀ c₁ d₁ h₁ c₂ d₂ h₂ g) =
      (cutInclTo pd R c₁ d₁ h₁ ⊗ₘ cutInclTo pd R c₂ d₂ h₂) ≫ (DaggerKaroubi.monoidalDagger d).adjoint g ≫
        cutOutFrom pd R c₀ d₀ h₀ := by
  subst h₀ h₁ h₂
  exact adjoint_conj12 pd R c₀ c₁ c₂ g

/-- The left units of a letter equal to the typed `X` are the conjugated left actions of the strand. -/
theorem cutLetterUnitL_odd {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (c : CompiledLetter Lf.period) (o : Bool) (hc : c = .odd o) (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd R f (some c) i p q =
      cutInclTo pd R c _ hc ≫ leftActX _ _ R o (f i p q) ≫ cutOutFrom pd R c _ hc := by
  subst hc
  rfl

/-- The right units of a letter equal to the typed `X` are the conjugated split actions of the strand. -/
theorem cutLetterUnitR_odd {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (c : CompiledLetter Lf.period) (o : Bool) (hc : c = .odd o) (i : Blk) (p q : Fin B) :
    cutLetterUnitR pd R f (some c) i p q =
      cutInclTo pd R c _ hc ≫ splitActX _ _ R o (f i p q) ≫ cutOutFrom pd R c _ hc := by
  subst hc
  rfl

/-- **In the ranges of the letters, the left action of a state read in the range of `A` on an odd letter is the
conjugate of the left action of the strand by the state.** -/
theorem pointLMul_actLX (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (e : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA) :
    (cutReadingB pd R).pointLMul (actLX pd o) (e ≫ cutOutEven pd R _ cutL_even_eq) =
      cutInclTo pd R _ _ (cutL_eq (.odd o)) ≫ leftActX _ _ R o e ≫ cutOutFrom pd R _ _ (cutL_eq (.odd o)) := by
  have hoi := cutOutEven_inclTo pd R _ cutL_even_eq
  rw [GeneratedReading.pointLMul, G_actLX pd R T Rf o, Iso.inv_hom_id_assoc, conjAt21_eq, comp_whiskerRight,
    Category.assoc, ← Category.assoc (cutOutEven pd R _ cutL_even_eq ▷ _), whiskerRight_comp_tensorHom, hoi,
    id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, leftActX_eq]
  simp only [Category.assoc]

/-- **In the ranges of the letters, the right action of a state read in the range of `A` on an odd letter is the
conjugate of the split action of the strand by the state.** -/
theorem pointRMul_actRX (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (e : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA) :
    (cutReadingB pd R).pointRMul (actRX pd o) (e ≫ cutOutEven pd R _ cutL_even_eq) =
      cutInclTo pd R _ _ (cutL_eq (.odd o)) ≫ splitActX _ _ R o e ≫ cutOutFrom pd R _ _ (cutL_eq (.odd o)) := by
  have hoi := cutOutEven_inclTo pd R _ cutL_even_eq
  rw [GeneratedReading.pointRMul, G_actRX pd R T Rf o, Iso.inv_hom_id_assoc, adjoint_conjAt12_eq,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (_ ◁ cutOutEven pd R _ cutL_even_eq),
    whiskerLeft_comp_tensorHom, hoi, tensorHom_id, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
    splitActX_eq]
  simp only [Category.assoc]

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)

/-- **The diagonal sums of the left units on the odd letters are the lifted fibres of the left actions of the block
states** (Lemma 17.16). -/
theorem cut_hlinkL_odd_of_states (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hx : ∀ i (b : J₀), ∑ p, x i p p b = (cutReadingB pd R).evenComp Mv (eB i ≫ cutOutEven pd R _ cutL_even_eq) b)
    (o : Bool) (i : Blk) (b c : J₀) :
    ∑ p, cutUnitLF pd R Mv x (cutL (.odd o)) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL (.odd o)) i p p) b c := by
  simp only [cutUnitLF_odd, Fin.sum_univ_one]
  rw [← RegularFibre.vecL_sum, hx, GeneratedReading.pair_vecL_evenComp]
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun a c => ?_) b c
  rw [pointLMul_actLX pd R T Rf]
  change _ = (cutReadingB pd R).fibreMor Pl
    (cutLetterUnitL pd R (fun i (_ _ : Fin 1) => eB i) (cutL (.odd o)) i 0 0) a c
  rw [cutLetterUnitL_odd pd R _ _ o (cutL_eq (.odd o))]

/-- **The diagonal sums of the right units on the odd letters are the lifted fibres of the split actions of the
block states** (Lemma 17.16). -/
theorem cut_hlinkR_odd_of_states (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hx : ∀ i (b : J₀), ∑ p, x i p p b = (cutReadingB pd R).evenComp Mv (eB i ≫ cutOutEven pd R _ cutL_even_eq) b)
    (o : Bool) (i : Blk) (b c : J₀) :
    ∑ p, cutUnitRF pd R Mv x (cutL (.odd o)) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL (.odd o)) i p p) b c := by
  simp only [cutUnitRF_odd, Fin.sum_univ_one]
  rw [← RegularFibre.vecR_sum, hx, GeneratedReading.pair_vecR_evenComp]
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun a c => ?_) b c
  rw [pointRMul_actRX pd R T Rf]
  change _ = (cutReadingB pd R).fibreMor Pl
    (cutLetterUnitR pd R (fun i (_ _ : Fin 1) => eB i) (cutL (.odd o)) i 0 0) a c
  rw [cutLetterUnitR_odd pd R _ _ o (cutL_eq (.odd o))]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
