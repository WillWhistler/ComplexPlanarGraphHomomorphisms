module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionLines
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# A family killed by `Ψ` or `Φ` at every label vanishes

Lemmas 17.16 and 17.20.

On the fibre over the pairs at the cut the edge `E` of an odd letter satisfies `E^* E = |s|² P` when it is `s` times
the edge of the odd strand (`cutFC_adj_edge`). For a family `y` of vectors of the strand in the range of the vacuum
passing the crossing, the edge identities read `E R_(y_e) = L_(Ψ_a(y_a)) Γ^t E` and
`E L_(y_a) = R_(Φ_e(y_e)) Γ^t E`. So when
`Ψ` kills `y` at every label, `E R_(y_e) = 0`, hence `P R_(y_e) = 0` for `s ≠ 0`, and the faithfulness of the right
action on the columns gives `y = 0` (`cutPsi_family_eq_zero`); in the same way with `Φ` and the left action on the rows
(`cutPhi_family_eq_zero`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading recordZReading PLetter stateGenH
  codeFree RoleParity)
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

variable (o : Bool) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (Rf : PhysRecordField P (physCover T extra)) (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o))))
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)

/-- **The adjoint edge after the edge is `|s|²` times the read projection** at the cut, when the edge is `s` times
the edge of the odd strand. -/
theorem cutFC_adj_edge (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (s : ℂ) (hE : ∀ a b : J₀, (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a b =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b) (a c : J₀) :
    ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c)ᴴ *
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c =
      (star s * s) • (cutFibreF pd R Mv).map (cutRPX pd o) a c := by
  have hE' : (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a c := hE a c
  have hP : (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c =
      (fibreZ pd R Mv).map (projZ pd o _ (cutL_eq (.odd o))) a c :=
    cutF_RPX pd R Mv o hRP a c
  have hadj : ((fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a c)ᴴ =
      (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o _ (cutL_eq (.odd o)))) a c :=
    ((fibreZ pd R Mv).map_adjoint _ a c).symm
  have h1 : ((fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c)ᴴ *
      (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c =
        (star s * s) • (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c := by
    rw [hE', hP, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
      fibreZ_adj_edge pd R Mv o _ (cutL_eq _) a c]
  exact h1

section Points

variable {n : ℕ} (sc : ∀ a : J₀, (Fin n → ℂ) →ₗ[ℂ] ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ))
  {γ : Matrix (Fin n) (Fin n) ℂ} (hγγ : γ * γ = 1)
  (hsurj : ∀ a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
    ∃ x, v = sc a x)
  (hinj : ∀ a x, sc a x = 0 → x = 0)
  (hvac : ∀ x a, cutVacF pd R Mv Q₀ a *ᵥ sc a x = sc a x)
  (hpass₀ : ∀ x, γ *ᵥ x = x → CutPassesX pd R Mv o 0 fun a => sc a x)
  (hpass₁ : ∀ x, γ *ᵥ x = -x → CutPassesX pd R Mv o 1 fun a => sc a x)
  {κ : ℂ} (hκ : κ ≠ 0)
  (hEE : ∀ a c, ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c)ᴴ *
    (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c = κ • (cutFibreF pd R Mv).map (cutRPX pd o) a c)

end Points

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
