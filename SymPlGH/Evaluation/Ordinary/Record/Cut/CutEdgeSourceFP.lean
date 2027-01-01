module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEdge
public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre
public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre
public import SymPlGH.Evaluation.Symmetric.FermionNeutralSpanComm
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The source facts of the edge at the cut on the fibre over the pairs

Lemma 17.20; Lemma 17.16.

Take matrix-unit vectors of the strand at the cut that span the range of the vacuum in the fibre of the strand at
every label. In the range of the vacuum and passing the crossing past the odd letters with the parity to the power of
their degree, they give the source facts of the edge at the cut (`cutEdgeSourceF_of`): the edge is zero or unitary on
the range of the read projection up to a real scalar (`cutFC_source_unitary`), and it carries the right units into
the span of the left units and the left units into the span of the right units after the parity to the power of the
degree (`cutFC_source_right`, `cutFC_source_left`). The vacuum fixes the combinations of the components of points that
it fixes (`cutVacF_fix_of_span`), in particular when it is read as the range projection `ι† ι` of an isometry and the
points lie in the range of `ι† ι` (`cutVacF_fix_of_range`). The grades need not act freely on the labels, so the vacuum
need not be the identity on the whole fibre.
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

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

open scoped Notation.PD_PW

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ} {upar : Blk → Fin B → ZMod 2}

/-- **The source facts of the edge at the cut** (Section 17) from matrix-unit vectors
of the strand spanning the range of the vacuum, in that range and passing the crossing past the odd letters with the
parity to the power of their degree. -/
theorem cutEdgeSourceF_of (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (hspan : ∀ a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
      ∃ K : BlockAlg Blk B, v = ∑ i, ∑ p, ∑ q, K i p q • x i p q a)
    (hxQ : ∀ i p q a, cutVacF pd R Mv Q₀ a *ᵥ x i p q a = x i p q a)
    (hxpass : ∀ o i p q, CutPassesX pd R Mv o (upar i p + upar i q) (x i p q)) :
    CutEdgeSourceF pd R Mv x upar where
  unitary Rf o h a c := cutFC_source_unitary pd R Mv o _ Rf h hRP a c
  right Rf o h a c i p q := by
    obtain ⟨K, hK⟩ := cutFC_source_right pd R Mv o _ Rf h Q₀ hQ x upar hxQ (hxpass o) hspan
      a c i p q
    exact ⟨K, by rw [repU_apply]; exact hK⟩
  left Rf o h a c i p q := by
    obtain ⟨K, hK⟩ := cutFC_source_left pd R Mv o _ Rf h Q₀ hQ x upar hxQ (hxpass o) hspan
      a c i p q
    exact ⟨K, by rw [repU_apply]; exact hK⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
