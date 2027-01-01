module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutNeutralSector
public import SymPlGH.Evaluation.Symmetric.FermionNeutralLeftMul
public import SymPlGH.Evaluation.Ordinary.RangeNeutralFrame
/-!
# The block idempotents of the units at the cut are the lifted fibres of global block states

See Lemmas 17.16 and 17.19. Let the diagonal sums `Σ_p x_ipp` of the vectors of the
units at every pair be the components of global states `e_i : 𝟙 → A` of the strand, read in the range of `A`. Then
the diagonal sums of the left and right units on `A` are the lifts to the pairs of the fibres of the left and right
multiplications by `e_i` (`cut_hlinkL_of_states`): the left multiplication by the component of a point is the lifted
fibre of the left multiplication by the point (`GeneratedReading.pair_vecL_evenComp`), and in the range of `A` that
multiplication is the conjugate of the multiplication of the strand.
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter lmulA rmulA mulReadA)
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

/-- The left units of a letter equal to `A` are the conjugated left multiplications of the strand. -/
theorem cutLetterUnitL_even {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (c : CompiledLetter Lf.period) (hc : c = .even) (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd R f (some c) i p q =
      cutInclEven pd R c hc ≫ lmulA _ _ R (f i p q) ≫ cutOutEven pd R c hc := by
  subst hc
  rfl

/-- **In the range of `A`, the left multiplication by a state read in the range is the conjugate of the left
multiplication of the strand by the state.** -/
theorem pointLMul_mulF (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (e : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA) :
    (cutReadingB pd R).pointLMul (mulF pd) (e ≫ cutOutEven pd R _ cutL_even_eq) =
      cutInclEven pd R _ cutL_even_eq ≫ lmulA _ _ R e ≫ cutOutEven pd R _ cutL_even_eq := by
  have hoi := cutOutEven_incl pd R _ cutL_even_eq
  rw [GeneratedReading.pointLMul, G_mulF pd R T Rf, Iso.inv_hom_id_assoc]
  change (λ_ _).inv ≫ ((e ≫ cutOutEven pd R _ cutL_even_eq) ▷ _) ≫ mulCutAt pd R _ cutL_even_eq = _
  rw [mulCutAt_eq, comp_whiskerRight, Category.assoc, ← Category.assoc (cutOutEven pd R _ cutL_even_eq ▷ _),
    whiskerRight_comp_tensorHom, hoi, id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    lmulA]
  simp only [Category.assoc]

/-- The right units of a letter equal to `A` are the conjugated right multiplications of the strand. -/
theorem cutLetterUnitR_even {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (c : CompiledLetter Lf.period) (hc : c = .even) (i : Blk) (p q : Fin B) :
    cutLetterUnitR pd R f (some c) i p q =
      cutInclEven pd R c hc ≫ rmulA _ _ R (f i p q) ≫ cutOutEven pd R c hc := by
  subst hc
  rfl

/-- **In the range of `A`, the right multiplication by a state read in the range is the conjugate of the right
multiplication of the strand by the state.** -/
theorem pointRMul_mulF (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (e : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA) :
    (cutReadingB pd R).pointRMul (mulF pd) (e ≫ cutOutEven pd R _ cutL_even_eq) =
      cutInclEven pd R _ cutL_even_eq ≫ rmulA _ _ R e ≫ cutOutEven pd R _ cutL_even_eq := by
  have hoi := cutOutEven_incl pd R _ cutL_even_eq
  rw [GeneratedReading.pointRMul, G_mulF pd R T Rf, Iso.inv_hom_id_assoc]
  change (ρ_ _).inv ≫ (_ ◁ (e ≫ cutOutEven pd R _ cutL_even_eq)) ≫ mulCutAt pd R _ cutL_even_eq = _
  rw [mulCutAt_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← Category.assoc (_ ◁ cutOutEven pd R _ cutL_even_eq), whiskerLeft_comp_tensorHom, hoi, tensorHom_id,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, rmulA]
  simp only [Category.assoc]

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)

/-- **The diagonal sums of the left units on `A` are the lifted fibres of the left multiplications by the block
states** (Lemma 17.16), when the diagonal sums of the vectors of the units are the components of the states. -/
theorem cut_hlinkL_of_states (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hx : ∀ i (b : J₀), ∑ p, x i p p b = (cutReadingB pd R).evenComp Mv (eB i ≫ cutOutEven pd R _ cutL_even_eq) b)
    (i : Blk) (b c : J₀) :
    ∑ p, cutUnitLF pd R Mv x (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitL pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c := by
  simp only [cutUnitLF_even, Fin.sum_univ_one]
  rw [← RegularFibre.vecL_sum, hx, GeneratedReading.pair_vecL_evenComp]
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun a c => ?_) b c
  rw [pointLMul_mulF pd R T Rf]
  change _ = (cutReadingB pd R).fibreMor Pl (cutLetterUnitL pd R (fun i (_ _ : Fin 1) => eB i) (cutL .even) i 0 0) a c
  rw [cutLetterUnitL_even pd R _ _ cutL_even_eq]

/-- **The diagonal sums of the right units on `A` are the lifted fibres of the right multiplications by the block
states** (Lemma 17.16), when the diagonal sums of the vectors of the units are the components of the states. -/
theorem cut_hlinkR_of_states (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover T extra)) (eB : Blk → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA))
    (hx : ∀ i (b : J₀), ∑ p, x i p p b = (cutReadingB pd R).evenComp Mv (eB i ≫ cutOutEven pd R _ cutL_even_eq) b)
    (i : Blk) (b c : J₀) :
    ∑ p, cutUnitRF pd R Mv x (cutL .even) i p p b c =
      ∑ p : Fin 1, (cutFermionFibre pd R Mv).liftPair
        (cutUnitR pd R Pl (fun i (_ _ : Fin 1) => eB i) (cutL .even) i p p) b c := by
  simp only [cutUnitRF_even, Fin.sum_univ_one]
  rw [← RegularFibre.vecR_sum, hx, GeneratedReading.pair_vecR_evenComp]
  refine (cutFermionFibre pd R Mv).liftPair_congr _ _ (fun a c => ?_) b c
  rw [pointRMul_mulF pd R T Rf]
  change _ = (cutReadingB pd R).fibreMor Pl (cutLetterUnitR pd R (fun i (_ _ : Fin 1) => eB i) (cutL .even) i 0 0) a c
  rw [cutLetterUnitR_even pd R _ _ cutL_even_eq]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
