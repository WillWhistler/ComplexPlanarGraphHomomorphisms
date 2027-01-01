module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLeaf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutSwapNatural
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairNat
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairProducts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionVacGrade
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The exchanges past the lines keep the vacuum range of the fibres at the cut

Lemma 17.8. The neutral isomorphism of a line commutes with a family on the fibres of the
strand when the exchange commutes with the family carried by the tensor structure on either side
(`RegularFibre.fibreLinePass_natural`). At the cut the generated exchange of the strand past a line is natural for
every map of the strand read in the range of `A` (`cutStrandSwap_natural`, from `cutSwapRead_natural`), and the fibres
of a morphism are carried by the tensor structures of the fibre over the pairs (`fibreMor_natL`, `fibreMor_natR`,
`pair_natL`, `pair_natR`); so the neutral isomorphisms and their inverses commute with the vacuum projection
(`cutLinePass_vac`, `cutLineUnpass_vac`), and keep the vacuum range of the fibres (`linePassesNeutral_vac`,
`linePassesNeutral_cutVacF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {Ll N : Word L} (τ : Lab ≃ Lab) (hL : ∀ b c, Fintype.card (R.Idx Ll b c) = if c = τ b then 1 else 0)
  (s : F.homSpan (.tensor Ll N) (.tensor N Ll))

/-- **The neutral isomorphism of a line commutes with a family on the strand** when the exchange commutes with the
family carried on the two sides by the tensor structure. -/
theorem fibreLinePass_natural (P' : R.Fam N N) {P₁ : R.Fam (.tensor Ll N) (.tensor Ll N)}
    {P₂ : R.Fam (.tensor N Ll) (.tensor N Ll)} (hR : R.NatR (X := Ll) P' P₁) (hLt : R.NatL (Y := Ll) P' P₂)
    (hs : ∀ a c, R.map s a c * P₁ a c = P₂ a c * R.map s a c) (a : Lab) (y : R.Idx N (τ a) (τ a) → ℂ) :
    R.fibreLinePass τ hL s a (P' (τ a) (τ a) *ᵥ y) = P' a a *ᵥ R.fibreLinePass τ hL s a y := by
  refine R.rel_right_inj τ hL a ?_
  rw [← R.fibreLinePass_spec₀, hR, hLt, ← R.fibreLinePass_spec₀, mulVec_mulVec, mulVec_mulVec, hs]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.wN
set_option hygiene false in
local notation "wL[" ℓ "]" => (cutReadingB pd R).w (.letter (cutL (.line ℓ.1 ℓ.2)))

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))

include T Rf in
/-- **The generated exchange of the strand past a line at the cut is natural for every map of the strand read in the
range of `A`** Lemma 17.8. -/
theorem cutStrandSwap_natural (ℓ : LineLetter Lf.period)
    (x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    (cutReadingB pd R).G (strandSwap pd ℓ) ≫
        (((cutReadingB pd R).e _ _).hom ≫ (strandConj pd R (R.G x) ⊗ₘ 𝟙 wL[ℓ]) ≫ ((cutReadingB pd R).e _ _).inv) =
      (((cutReadingB pd R).e _ _).hom ≫ (𝟙 wL[ℓ] ⊗ₘ strandConj pd R (R.G x)) ≫ ((cutReadingB pd R).e _ _).inv) ≫
        (cutReadingB pd R).G (strandSwap pd ℓ) := by
  have hn := cutSwapRead_natural pd R ℓ false _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even) (cutL_eq (.odd false))
    (cutL_eq (.odd (!false))) x
  rw [G_strandSwap pd R T Rf ℓ, ← cutSwapRead_eq pd R ℓ false _ _ _ _ (cutL_eq (.line ℓ.1 ℓ.2)) (cutL_eq .even)
    (cutL_eq (.odd false)) (cutL_eq (.odd (!false)))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom]
  rw [reassoc_of% hn]

set_option hygiene false in
local notation "Qv" => fun (b c : J₀) => (cutFermionFibre pd R Mv).liftPair
  (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (R.G x)) b c) b c

include T Rf in
/-- **The neutral isomorphism of a line commutes with the fibres of a map of the strand read in the range of `A`.** -/
theorem cutLinePass_vac (τ : LineLetter Lf.period → J₀ ≃ J₀)
    (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
      Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
    (x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (ℓ : LineLetter Lf.period) (a : J₀) (y : (cutFibreF pd R Mv).Idx (.letter qStrandL) (τ ℓ a) (τ ℓ a) → ℂ) :
    (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a ((Qv) (τ ℓ a) (τ ℓ a) *ᵥ y) =
      (Qv) a a *ᵥ (cutFibreF pd R Mv).fibreLinePass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a y := by
  refine (cutFibreF pd R Mv).fibreLinePass_natural (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) (Qv)
    ((cutFermionFibre pd R Mv).pair_natR ((cutReadingB pd R).fibreMor_natR Pl _ _)
      (fun b c => (cutReadingB pd R).fibreMor_fermionMoveMat Mv _ b c))
    ((cutFermionFibre pd R Mv).pair_natL ((cutReadingB pd R).fibreMor_natL Pl _ _)) (fun b c => ?_) a y
  rw [RegularFermionFibre.pairFibre_map_liftPair]
  refine (cutFermionFibre pd R Mv).liftPair_mul_eq_mul (fun b' c' => ?_) b c
  exact ((GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ b' c').symm.trans
    (congrArg (fun f => GeneratedReading.fibreMor Pl (cutReadingB pd R) f b' c')
      (cutStrandSwap_natural pd R T Rf ℓ x).symm)).trans
    (GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ b' c')

include T Rf in
/-- **The inverse of the neutral isomorphism of a line commutes with the fibres of a map of the strand read in the
range of `A`.** -/
theorem cutLineUnpass_vac (τ : LineLetter Lf.period → J₀ ≃ J₀)
    (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
      Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
    (x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (ℓ : LineLetter Lf.period) (a : J₀) (y : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) :
    (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a ((Qv) a a *ᵥ y) =
      (Qv) (τ ℓ a) (τ ℓ a) *ᵥ (cutFibreF pd R Mv).fibreLineUnpass (τ ℓ) (hτ ℓ) (strandSwap pd ℓ) a y := by
  have hS := strandSwap_swapLaws pd R T Rf ℓ
  conv_lhs => rw [← (cutFibreF pd R Mv).fibreLinePass_inv (τ ℓ) (hτ ℓ) hS a y]
  rw [← cutLinePass_vac pd R Mv T Rf τ hτ x ℓ a, RegularFibre.inv_fibreLinePass _ _ _ hS]

include T Rf in
/-- **The exchanges past the lines keep the vacuum range of the fibres at the cut**: the fixed vectors of the fibres of
a map of the strand read in the range of `A`. -/
theorem linePassesNeutral_vac (τ : LineLetter Lf.period → J₀ ≃ J₀)
    (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
      Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
    (x : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    LinePassesNeutral pd R Mv τ hτ (fun a => (Qv) a a) where
  pass ℓ a y hy := by
    rw [← cutLinePass_vac pd R Mv T Rf τ hτ x ℓ a, hy]
  unpass ℓ a y hy := by
    rw [← cutLineUnpass_vac pd R Mv T Rf τ hτ x ℓ a, hy]

include T Rf in
/-- **The exchanges past the lines keep the range of the vacuum of the fibres at the cut.** -/
theorem linePassesNeutral_cutVacF (τ : LineLetter Lf.period → J₀ ≃ J₀)
    (hτ : ∀ (ℓ : LineLetter Lf.period) (b c : J₀),
      Fintype.card ((cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) b c) = if c = τ ℓ b then 1 else 0)
    (Q₀ : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) :
    LinePassesNeutral pd R Mv τ hτ (cutVacF pd R Mv Q₀) := by
  have h : cutVacF pd R Mv Q₀ = fun a => (cutFermionFibre pd R Mv).liftPair
      (fun b c => (cutReadingB pd R).fibreMor Pl (strandConj pd R (R.G Q₀)) b c) a a :=
    funext (cutVacF_eq_liftPair (pd := pd) (R := R) (Mv := Mv) Q₀)
  rw [h]
  exact linePassesNeutral_vac pd R Mv T Rf τ hτ Q₀

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
