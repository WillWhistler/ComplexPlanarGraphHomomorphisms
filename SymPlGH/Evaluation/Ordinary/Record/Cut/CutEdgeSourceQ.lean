module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceCut
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCutBridges
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The fibre identities of the edges for the odd generator on the fibre over the pairs at the cut

Lemmas 17.20 and 17.27.

On the fibre over the pairs at the cut the parity of the odd letter is the grading of the fibre, it squares to one
and commutes with the edge. So the edge identities in their Ψ-family form, `E R_{u_c} = L_{Ψ_a(u_a)} Γ E` and
`E L_{u_a} = R_{Φ_c(u_c)} Γ E`, are the pair of fibre identities `L_{Ψ_a(u_a)} E = E R_{u_c} Γ` and
`R_{Φ_c(u_c)} E = E L_{u_a} Γ` of the edges (`cutQEdgeLaws_core`), for a family `u` in the range of the vacuum
passing the crossing past every odd letter with the parity of the letter.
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
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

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

open scoped Notation.PD_PW

/-- The parity of the odd letter at the cut is the grading of the fibre over the pairs. -/
theorem cutParPowX_one (o : Bool) (a c : J₀) :
    cutParPowX pd R Mv o 1 a c = gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a c) :=
  by simp only [cutParPowX, one_ne_zero, ↓reduceIte]

/-- A matrix `G` with `G² = 1` commuting with `E`: `E X = L G E` gives `L E = E (X G)`. -/
theorem mul_eq_of_mul_grading {m : Type} [Fintype m] [DecidableEq m] {E X L G : Matrix m m ℂ}
    (hGG : G * G = 1) (hGE : E * G = G * E) (h : E * X = L * G * E) : L * E = E * (X * G) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc (L * G), hGE, ← Matrix.mul_assoc, Matrix.mul_assoc L, hGG,
    Matrix.mul_one]

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)

include R hQ in
/-- **The fibre identities of the edges on the fibre over the pairs at the cut** (Lemmas 17.20 and 17.27): a family
`u` of the strand in the range of the vacuum passing the crossing past every odd letter with the parity of the
letter has the edge laws with the twists `Ψ_a(u_a)` and `Φ_c(u_c)`. -/
theorem cutQEdgeLaws_core (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ u a = u a) (hpass : ∀ o, CutPassesX pd R Mv o 1 u) :
    CutQEdgeLaws pd T (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar u
      (fun o a => cutPsiF pd R Mv o a *ᵥ u a) (fun o c => cutPhiF pd R Mv o c *ᵥ u c) := by
  intro extra Rf o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ a c
  have eL : cutActLXG pd T Rf o hcu hca h₁ h₂ h₃ h₄ = actLX pd o :=
    (actLX_eq_gRZ pd R T Rf o hcu hca h₁ h₂ h₃ h₄).symm
  have eR : cutActRXG pd T Rf o hs hs₁ hs₂ = actRX pd o := (actRX_eq_gRZ pd R T Rf o hs hs₁ hs₂).symm
  have eE : cutEdgeG pd T Rf o he he₁ he₂ = edgeLetter (pd := pd) T Rf o he := rfl
  have hGG : cutParPowX pd R Mv o 1 a c * cutParPowX pd R Mv o 1 a c = 1 := by
    rw [cutParPowX_one]
    exact SymPlGH.Algebra.Super.gradingOp_mul_self
  have hGE : (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o he) a c * cutParPowX pd R Mv o 1 a c =
      cutParPowX pd R Mv o 1 a c * (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o he) a c := by
    rw [cutParPowX_one]
    exact (cutFermionFibre pd R Mv).pair_hparMap _ a c
  rw [eL, eR, eE, ← cutParPowX_one]
  exact ⟨mul_eq_of_mul_grading hGG hGE (cutFC_edge_right pd R Mv o T Rf he Q₀ hQ 1 u hy (hpass o) a c),
    mul_eq_of_mul_grading hGG hGE (cutFC_edge_left pd R Mv o T Rf he Q₀ hQ 1 u hy (hpass o) a c)⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
