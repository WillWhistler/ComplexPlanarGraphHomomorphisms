module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The source facts of the edge at the cut

Lemma 17.20, the relation defining `Ψ` and the edge identities; Lemma 17.16.

At the cut the edge `E` of an odd letter on its fibre over the pairs is a multiple `s U` of the edge of the odd strand
(`cutF_edge`), so `E* E = E E* = |s|² P` or `E = 0` (`cutF_source_unitary`). For a family `y` of vectors of the strand
in the range of the vacuum passing the crossing with the parity of the odd letter to the power `t`:

* `E R_{y_e} = L_{Ψ_a(y_a)} Γ^t E` (`cutF_edge_right`) and `E L_{y_a} = R_{Φ_e(y_e)} Γ^t E`
  (`cutF_edge_left`): the edge identities
  in their Ψ-family form, `Ψ_a(y_a)` and `Φ_e(y_e)` read at one label only;
* for matrix-unit vectors `x_{ipq}` of degree `π_p + π_q` with these passages, whose span contains the range of the
  vacuum at every label, the right units go into the span of the left units after `Γ^(π_p + π_q)` and the left units
  into the span of the right units (`cutF_source_right`, `cutF_source_left`).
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
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter stateGenH codeFree
  RoleParity)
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

/-- **The parity of the odd letter at the cut to a power** `t`, on the fibre of the palette of the record. -/
abbrev zParPowX (o : Bool) (t : ZMod 2) (a c : J₀) :
    Matrix ((fibreZ pd R Mv).Idx (.letter (cutL (.odd o))) a c)
      ((fibreZ pd R Mv).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  if t = 0 then 1 else gradingOp (((stateZReading pd.Z R).fermionFibre Mv).pairPar (.letter (cutL (.odd o))) a c)

/-- The parity powers of an odd letter square to the identity. -/
theorem zParPowX_sq (o : Bool) (t : ZMod 2) (a c : J₀) :
    zParPowX pd R Mv o t a c * zParPowX pd R Mv o t a c = 1 := by
  unfold zParPowX
  split_ifs
  · exact Matrix.one_mul 1
  · exact SymPlGH.Algebra.Super.gradingOp_mul_self

/-- The parity powers of an odd letter commute with the fibres of maps of that letter. -/
theorem zParPowX_comm (o : Bool)
    (f : (stateZPalette (PD) (PW) pd.Z).homSpan (.letter (cutL (.odd o))) (.letter (cutL (.odd o))))
    (t : ZMod 2) (a c : J₀) :
    zParPowX pd R Mv o t a c * (fibreZ pd R Mv).map f a c = (fibreZ pd R Mv).map f a c * zParPowX pd R Mv o t a c := by
  unfold zParPowX
  split_ifs
  · rw [Matrix.one_mul, Matrix.mul_one]
  · exact ((((stateZReading pd.Z R).fermionFibre Mv).pair_hparMap f a c)).symm

/-- **The parity of the odd letter at the cut to a power** `t`. -/
abbrev cutParPowX (o : Bool) (t : ZMod 2) (a c : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter (cutL (.odd o))) a c)
      ((cutFibreF pd R Mv).Idx (.letter (cutL (.odd o))) a c) ℂ :=
  if t = 0 then 1 else gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a c)

variable (o : Bool) (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (Rf : PhysRecordField P (physCover T extra)) (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o))))
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)

/-- The map `Ψ` of the edge, carrying the right action through the source, on the fibre of the strand at a label. -/
abbrev cutPsiF (a : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ :=
  (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) (Palette.psiH (PD) (PW) o)) a a

/-- The map `Φ` of the edge, carrying the left action through the source, on the fibre of the strand at a label. -/
abbrev cutPhiF (a : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ :=
  (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) (Palette.phiUH (PD) (PW) o)) a a

/-- The vacuum projection on the fibre of the strand at a label. -/
abbrev cutVacF (a : J₀) :
    Matrix ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ((cutFibreF pd R Mv).Idx (.letter qStrandL) a a) ℂ :=
  (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a

/-- **The passage of a family of vectors of the strand through the crossing past the odd letter** with the parity of
the odd letter to the power `t`: `c J(y_a ⊗ z) = J(Γ^t z ⊗ y_e)` Lemma 17.16. -/
def CutPassesX (t : ZMod 2) (y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) : Prop :=
  ∀ a e (z : (fibreZ pd R Mv).Idx (.letter (cutL (.odd o))) a e → ℂ),
    (fibreZ pd R Mv).map (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a e *ᵥ
        ((fibreZ pd R Mv).J (.letter qStrandL) (.letter (cutL (.odd o))) a e *ᵥ relTensorVec a (y a) z) =
      (fibreZ pd R Mv).J (.letter (cutL (.odd o))) (.letter qStrandL) a e *ᵥ
        relTensorVec e (zParPowX pd R Mv o t a e *ᵥ z) (y e)


include hQ in
/-- **The edge identity at the cut, the right action, in the Ψ-family form** (Lemma 17.20), on the fibre of the palette
of the record: for a family `y` in the range of the vacuum passing the crossing with `Γ^t`,
`E R_{y_e} = L_{Ψ_a(y_a)} Γ^t E` on `X(a, e)`. -/
theorem cutF_edge_right (t : ZMod 2) (y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ y a = y a) (hpass : CutPassesX pd R Mv o t y) (a e : J₀) :
    (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a e *
        (fibreZ pd R Mv).rightMulMat (cutToZ pd (actRX pd o)) (y e) a =
      (fibreZ pd R Mv).leftMulMat (cutToZ pd (actLX pd o)) (cutPsiF pd R Mv o a *ᵥ y a) e *
        zParPowX pd R Mv o t a e * (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a e := by
  obtain ⟨s, hs⟩ := cutF_edge pd R Mv o T Rf h
  have hR := RegularFibre.rightMulMat_congr (fibreZ pd R Mv) (cutToZ pd (actRX pd o)) _
    (cutF_actRX pd R Mv o T Rf) (y e) a
  have hL := RegularFibre.leftMulMat_congr (fibreZ pd R Mv) (cutToZ pd (actLX pd o)) _
    (cutF_actLX pd R Mv o T Rf) (cutPsiF pd R Mv o a *ᵥ y a) e
  have core := edge_right_gen pd R Mv o _ (cutL_eq .even) _ (cutL_eq (.odd o)) Q₀ hQ y (zParPowX pd R Mv o t)
    (zParPowX_sq pd R Mv o t) (fun a e => zParPowX_comm pd R Mv o _ t a e) hy hpass a e
  have hE : (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a e =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a e := hs a e
  rw [hR, hL, hE, Matrix.smul_mul, core, Matrix.mul_smul]
  rfl

include hQ in
/-- **The edge identity at the cut, the left action, in the Φ-family form** (Lemma 17.20), on the fibre of the palette
of the record: `E L_{y_a} = R_{Φ_e(y_e)} Γ^t E` on `X(a, e)`. -/
theorem cutF_edge_left (t : ZMod 2) (y : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ y a = y a) (hpass : CutPassesX pd R Mv o t y) (a e : J₀) :
    (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a e *
        (fibreZ pd R Mv).leftMulMat (cutToZ pd (actLX pd o)) (y a) e =
      (fibreZ pd R Mv).rightMulMat (cutToZ pd (actRX pd o)) (cutPhiF pd R Mv o e *ᵥ y e) a *
        zParPowX pd R Mv o t a e * (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a e := by
  obtain ⟨s, hs⟩ := cutF_edge pd R Mv o T Rf h
  have hR := RegularFibre.rightMulMat_congr (fibreZ pd R Mv) (cutToZ pd (actRX pd o)) _
    (cutF_actRX pd R Mv o T Rf) (cutPhiF pd R Mv o e *ᵥ y e) a
  have hL := RegularFibre.leftMulMat_congr (fibreZ pd R Mv) (cutToZ pd (actLX pd o)) _
    (cutF_actLX pd R Mv o T Rf) (y a) e
  have core := edge_left_gen pd R Mv o _ (cutL_eq .even) _ (cutL_eq (.odd o)) Q₀ hQ y (zParPowX pd R Mv o t)
    (zParPowX_sq pd R Mv o t) (fun a e => zParPowX_comm pd R Mv o _ t a e) hy hpass a e
  have hE : (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a e =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a e := hs a e
  rw [hR, hL, hE, Matrix.smul_mul, core, Matrix.mul_smul]
  rfl

/-- **The edge at the cut is unitary on the range of the read projection up to a real scalar, or zero**, on the fibre
of the palette of the record. -/
theorem cutF_source_unitary (hRP : ∀ x, pd.RP x = Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (a c : J₀) :
    (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c = 0 ∨ ∃ κ : ℂ,
      ((fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c)ᴴ *
          (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c =
        κ • (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c ∧
      (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c *
          ((fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c)ᴴ =
        κ • (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c ∧ κ ≠ 0 ∧ star κ = κ := by
  obtain ⟨s, hs⟩ := cutF_edge pd R Mv o T Rf h
  have hE : (fibreZ pd R Mv).map (cutToZ pd (edgeLetter (pd := pd) T Rf o h)) a c =
      s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a c := hs a c
  have hP : (fibreZ pd R Mv).map (cutToZ pd (cutRPX pd o)) a c =
      (fibreZ pd R Mv).map (projZ pd o _ (cutL_eq (.odd o))) a c :=
    cutF_RPX pd R Mv o hRP a c
  have hadj : ((fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a c)ᴴ =
      (fibreZ pd R Mv).map (RegularFibre.adjMap (edgeZ pd o _ (cutL_eq (.odd o)))) a c :=
    ((fibreZ pd R Mv).map_adjoint _ a c).symm
  by_cases hs0 : s = 0
  · left
    rw [hE, hs0, zero_smul]
  · right
    refine ⟨star s * s, ?_, ?_, mul_ne_zero (star_ne_zero.mpr hs0) hs0, by rw [star_mul', star_star, mul_comm]⟩
    · rw [hE, hP, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
        fibreZ_adj_edge pd R Mv o _ (cutL_eq _) a c]
    · rw [hE, hP, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
        fibreZ_edge_adj pd R Mv o _ (cutL_eq _) a c, mul_comm]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
