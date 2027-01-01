module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerFamily

/-!
# Homogeneous spanning families of the strand from block ontoness of `Ψ` and `Φ`

See Section 17.

Let block units with multiplications `zm l` resolve the range of the vacuum (`Σ_l zm_l w = w`), and let every `zm_l w`
be `zm_l (Ψ n)` for some `n` in the range of the vacuum. A family spanning the range of the vacuum then has images
under `Ψ`, multiplied by the block units, spanning it again (`mem_span_blocks`). A family of homogeneous vectors in the
range of the vacuum passing the crossings with their parities and spanning that range is then a homogeneous spanning
family of the strand (`StrandSpanFamily.ofBlocks`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- **Block ontoness carries a spanning family to a spanning family of the products with the block units.** -/
theorem mem_span_blocks {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] (Pv T : Matrix n n ℂ)
    (zm : κ → Matrix n n ℂ) (y : ι → n → ℂ)
    (hspan : ∀ w, Pv *ᵥ w = w → w ∈ Submodule.span ℂ (Set.range y))
    (hsum : ∀ w, Pv *ᵥ w = w → ∑ l, zm l *ᵥ w = w)
    (hb : ∀ l w, Pv *ᵥ w = w → ∃ v, Pv *ᵥ v = v ∧ zm l *ᵥ (T *ᵥ v) = zm l *ᵥ w)
    (w : n → ℂ) (hw : Pv *ᵥ w = w) :
    w ∈ Submodule.span ℂ (Set.range fun p : ι × κ => zm p.2 *ᵥ (T *ᵥ y p.1)) := by
  rw [← hsum w hw]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨v, hv, hvw⟩ := hb l w hw
  rw [← hvw]
  have hm : Matrix.toLin' (zm l * T) v ∈ (Submodule.span ℂ (Set.range y)).map (Matrix.toLin' (zm l * T)) :=
    Submodule.mem_map_of_mem (hspan v hv)
  rw [Submodule.map_span, ← Set.range_comp] at hm
  rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨k, rfl⟩
  exact ⟨(k, l), by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩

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

/-- **A homogeneous spanning family of the strand from block ontoness** (Lemmas 17.19 and 17.20):
homogeneous vectors in the range of the vacuum passing the crossings with their parities and spanning the range of the
vacuum at every label give a homogeneous spanning family, with block units resolving the range of the vacuum, central
for the actions on the odd letters, on each of which `Ψ` and `Φ` are onto. -/
def StrandSpanFamily.ofBlocks
    (Q₀ : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
        (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (K : Type) [Fintype K] (y : K → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) (b : K → Bool)
    (hvac : ∀ k a, cutVacF pd R Mv Q₀ a *ᵥ y k a = y k a)
    (hpass : ∀ k o, CutPassesX pd R Mv o (if b k then 1 else 0) (y k))
    (hpar : ∀ k a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ y k a =
      if b k then -y k a else y k a)
    (hspan : ∀ a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ w = w →
      w ∈ Submodule.span ℂ (Set.range fun k => y k a))
    (Kz : Type) [Fintype Kz] (zb : Kz → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (zm : Kz → ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
      ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ)
    (zactL : ∀ o l a c (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zm l a *ᵥ x) c =
        (cutFibreF pd R Mv).leftMulMat (actLX pd o) x c * (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zb l a) c)
    (zcomL : ∀ o l a c (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      cutVacF pd R Mv Q₀ a *ᵥ x = x →
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zb l a) c * (cutFibreF pd R Mv).leftMulMat (actLX pd o) x c =
        (cutFibreF pd R Mv).leftMulMat (actLX pd o) x c * (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zb l a) c)
    (zactR : ∀ o l c a (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      cutVacF pd R Mv Q₀ c *ᵥ x = x →
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zm l c *ᵥ x) a =
        (cutFibreF pd R Mv).rightMulMat (actRX pd o) x a * (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zb l c) a)
    (zcomR : ∀ o l c a (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      cutVacF pd R Mv Q₀ c *ᵥ x = x →
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zb l c) a * (cutFibreF pd R Mv).rightMulMat (actRX pd o) x a =
        (cutFibreF pd R Mv).rightMulMat (actRX pd o) x a * (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zb l c) a)
    (hsum : ∀ a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ w = w →
      ∑ l, zm l a *ᵥ w = w)
    (hΨb : ∀ o a l (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ w = w →
      ∃ v, cutVacF pd R Mv Q₀ a *ᵥ v = v ∧ zm l a *ᵥ (cutPsiF pd R Mv o a *ᵥ v) = zm l a *ᵥ w)
    (hΦb : ∀ o a l (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ w = w →
      ∃ v, cutVacF pd R Mv Q₀ a *ᵥ v = v ∧ zm l a *ᵥ (cutPhiF pd R Mv o a *ᵥ v) = zm l a *ᵥ w) :
    StrandSpanFamily pd R Mv Q₀ where
  K := K
  y := y
  b := b
  vac := hvac
  pass := hpass
  par := hpar
  Kz := Kz
  zb := zb
  zm := zm
  zactL := zactL
  zcomL := zcomL
  zactR := zactR
  zcomR := zcomR
  spanΨ o a w hw := mem_span_blocks _ _ (fun l => zm l a) (fun k => y k a) (hspan a) (hsum a) (hΨb o a) w hw
  spanΦ o a w hw := mem_span_blocks _ _ (fun l => zm l a) (fun k => y k a) (hspan a) (hsum a) (hΦb o a) w hw

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
