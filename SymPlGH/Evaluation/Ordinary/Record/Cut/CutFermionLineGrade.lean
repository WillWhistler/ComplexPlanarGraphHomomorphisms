module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionGradeMul
public import SymPlGH.Evaluation.Ordinary.FibreLineAlpha
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The transport along a line keeps the unit grade at the fermionic cut

`α_b` is a unitary of the neutral fibre at `b` onto that at `τ(b)` (Lemma 17.19); the grade readers
(Lemma 17.27).

When the exchange of the strand past a line commutes with the reader of the unit grade on the strand
(`(G 1 ⊗ 1) σ = σ (1 ⊗ G 1)` read in the range of `A`), the transport `α` of the fibre of the strand along the line
carries the reader of the unit grade at `m` to the reader at `a`: `α (P₁(m) z) = P₁(a) (α z)`
(`CutFieldsFP.lineAlphaF_gradeOne`). This is the line exchange of Lemma 17.19 read on the unit grade: the
transport preserves the neutral fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  {Mv : FermionMove Pl fo ε}
  {Dp : ℕ} {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp}

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

open scoped Notation.αc_G1

/-- **The transport along a line keeps the unit grade** (Lemma 17.19): when the exchange `σ` of the strand past a line
commutes with the reader of the unit grade read in the range of `A`, `α (P₁(m) z) = P₁(a) (α z)`. -/
theorem CutFieldsFP.lineAlphaF_gradeOne (F : CutFieldsFP pd R Mv O) {ℓ : Word (PLetter Lf.period)}
    (σ : (cutPalB pd).homSpan (.tensor ℓ αc) (.tensor αc ℓ)) {a m : J₀} (j : (cutFibreF pd R Mv).Idx ℓ a m)
    (hj : ∀ j' : (cutFibreF pd R Mv).Idx ℓ a m, j' = j) (hR : ∀ c, c ≠ a → IsEmpty ((cutFibreF pd R Mv).Idx ℓ c m))
    (hσG : (cutReadingB pd R).G σ ≫ (((cutReadingB pd R).e αc ℓ).hom ≫ (G1 ⊗ₘ 𝟙 _) ≫
        ((cutReadingB pd R).e αc ℓ).inv) =
      (((cutReadingB pd R).e ℓ αc).hom ≫ (𝟙 _ ⊗ₘ G1) ≫ ((cutReadingB pd R).e ℓ αc).inv) ≫ (cutReadingB pd R).G σ)
    (x : (cutFibreF pd R Mv).Idx αc m m → ℂ) :
    (cutFibreF pd R Mv).lineAlphaF σ j (cutStrandF pd R Pl Mv G1 m *ᵥ x) =
      cutStrandF pd R Pl Mv G1 a *ᵥ (cutFibreF pd R Mv).lineAlphaF σ j x := by
  have hone : ∀ (b c : J₀) (y : (cutFibreF pd R Mv).Idx ℓ b c → ℂ),
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl (𝟙 _) b c) b c *ᵥ y = y :=
    fun b c y => by
      funext ⟨s, i⟩
      refine ((cutFermionFibre pd R Mv).liftPair_apply_mulVec _ b c y s i).trans ?_
      simp only [GeneratedReading.fibreMor_id]
      exact congrFun (Matrix.one_mulVec (fun i => y ⟨s, i⟩)) i
  have hR' := (cutFibreF pd R Mv).map_swap_eq σ j hj hR
  apply (cutFibreF pd R Mv).J_line_injective j hj hR
  rw [← hR']
  have n1 := cutFermionJ_natural_mor pd R Mv (Pl := Pl) (𝟙 _) G1 a m m (Pi.single j 1) x
  rw [hone] at n1
  have n2 := cutFermionJ_natural_mor pd R Mv (Pl := Pl) G1 (𝟙 _) a m a
    ((cutFibreF pd R Mv).lineAlphaF σ j x) (Pi.single j 1)
  rw [hone] at n2
  erw [← n1, ← n2, ← hR' x]
  have hm : (cutFermionFibre pd R Mv).liftPair
        (fun b c => (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G σ) b c) a m *
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl
        (((cutReadingB pd R).e ℓ αc).hom ≫ (𝟙 _ ⊗ₘ G1) ≫ ((cutReadingB pd R).e ℓ αc).inv) b c) a m =
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl
        (((cutReadingB pd R).e αc ℓ).hom ≫ (G1 ⊗ₘ 𝟙 _) ≫ ((cutReadingB pd R).e αc ℓ).inv) b c) a m *
      (cutFermionFibre pd R Mv).liftPair
        (fun b c => (cutReadingB pd R).fibreMor Pl ((cutReadingB pd R).G σ) b c) a m := by
    refine ((cutFermionFibre pd R Mv).liftPair_mul _ _ a m).symm.trans (Eq.trans ?_
      ((cutFermionFibre pd R Mv).liftPair_mul _ _ a m))
    refine congrArg (fun H => (cutFermionFibre pd R Mv).liftPair H a m) (funext fun b => funext fun c => ?_)
    exact ((GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ b c).symm.trans
      (congrArg (fun f => GeneratedReading.fibreMor Pl (cutReadingB pd R) f b c) hσG.symm)).trans
      (GeneratedReading.fibreMor_comp Pl (cutReadingB pd R) _ _ b c)
  have hv : ∀ v, (cutFibreF pd R Mv).map σ a m *ᵥ ((cutFermionFibre pd R Mv).liftPair (fun b c =>
      (cutReadingB pd R).fibreMor Pl (((cutReadingB pd R).e ℓ αc).hom ≫ (𝟙 _ ⊗ₘ G1) ≫
        ((cutReadingB pd R).e ℓ αc).inv) b c) a m *ᵥ v) =
      (cutFermionFibre pd R Mv).liftPair (fun b c => (cutReadingB pd R).fibreMor Pl
        (((cutReadingB pd R).e αc ℓ).hom ≫ (G1 ⊗ₘ 𝟙 _) ≫ ((cutReadingB pd R).e αc ℓ).inv) b c) a m *ᵥ
        ((cutFibreF pd R Mv).map σ a m *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ v) hm
  exact hv _

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
