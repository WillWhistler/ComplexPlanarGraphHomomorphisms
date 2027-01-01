module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceFields

/-!
# Homogeneous spanning families of the strand at the fermionic cut

Lemmas 17.16, 17.19, 17.20 and 17.27 (the blocks of type Q).

A **homogeneous spanning family** of the strand on the fibre over the pairs (`StrandSpanFamily`) is a family of vectors
of the strand at every label, each homogeneous of a parity `b k`, in the range of the vacuum, passing the crossing
past every odd letter with the parity of the letter to the power `b k`, together with block units of the strand at
every label, such that every vector of the range of the vacuum is a combination of the images under `Ψ` (and under
`Φ`) of the family multiplied by the block units (Section 17: `Ψ` and `Φ` act on `N`, the range of `P₀`; on each
receiving graded-simple block they come from one input block and are onto it). The block units enter only through
their multiplications: multiplying by a block unit and then acting on an odd letter is acting and then acting by the
block unit, and the action of a block unit commutes with every action (it is central).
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

/-- **A homogeneous spanning family of the strand at the fermionic cut** (Section 17): vectors of
the strand at every label, homogeneous of parity `b k`, fixed by the vacuum projection of
`Q₀`, passing the crossing past every odd letter with its parity to the power `b k`, and block units `zb` with their
multiplications `zm`, central for the actions on the odd letters on the range of the vacuum, such that the images
under `Ψ` and under `Φ` of the family multiplied by the block units span the range of the vacuum in the fibre of the
strand at every label. -/
structure StrandSpanFamily
    (Q₀ : (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).homSpan
        (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) : Type 1 where
  K : Type
  [fK : Fintype K]
  y : K → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ
  b : K → Bool
  vac : ∀ k a, cutVacF pd R Mv Q₀ a *ᵥ y k a = y k a
  pass : ∀ k o, CutPassesX pd R Mv o (if b k then 1 else 0) (y k)
  par : ∀ k a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ y k a =
    if b k then -y k a else y k a
  /-- The index type of the block units. -/
  Kz : Type
  /-- The block units at every label. -/
  zb : Kz → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ
  /-- The multiplications by the block units at every label. -/
  zm : Kz → ∀ a : J₀, Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a)
    ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ
  zactL : ∀ o l a c (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
    (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zm l a *ᵥ x) c =
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) x c * (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zb l a) c
  zcomL : ∀ o l a c (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
    cutVacF pd R Mv Q₀ a *ᵥ x = x →
    (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zb l a) c * (cutFibreF pd R Mv).leftMulMat (actLX pd o) x c =
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) x c * (cutFibreF pd R Mv).leftMulMat (actLX pd o) (zb l a) c
  zactR : ∀ o l c a (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
    cutVacF pd R Mv Q₀ c *ᵥ x = x →
    (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zm l c *ᵥ x) a =
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) x a * (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zb l c) a
  zcomR : ∀ o l c a (x : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
    cutVacF pd R Mv Q₀ c *ᵥ x = x →
    (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zb l c) a * (cutFibreF pd R Mv).rightMulMat (actRX pd o) x a =
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) x a * (cutFibreF pd R Mv).rightMulMat (actRX pd o) (zb l c) a
  spanΨ : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ w = w →
    w ∈ Submodule.span ℂ (Set.range fun p : K × Kz => zm p.2 a *ᵥ (cutPsiF pd R Mv o a *ᵥ y p.1 a))
  spanΦ : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ w = w →
    w ∈ Submodule.span ℂ (Set.range fun p : K × Kz => zm p.2 a *ᵥ (cutPhiF pd R Mv o a *ᵥ y p.1 a))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
