module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeSourceCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImplBlocks
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceDualVac
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The source facts of the edge at the cut on the matrix units

Lemma 17.20; Lemma 17.16.

Let `x_{ipq}` be matrix-unit vectors of the strand at the cut of the degrees `π_p + π_q`, in the range of the vacuum,
passing the crossing past the odd letter with the parity to the power of their degree, and spanning the range of the
vacuum in the fibre of the strand at every label. The maps `Ψ` and `Φ` preserve that range (`cutPsiF_range`,
`cutPhiF_range`; Lemma 17.20: `P_0 Ψ P_0 = Ψ P_0` and `P_0 Φ P_0 = Φ P_0`). Then the edge `E` carries the
right unit `(i, q, p)` into the span of the left units after the parity to the power `π_p + π_q`
(`cutFC_source_right`), and the left unit `(i, p, q)` into the span of the right units with exchanged matrix
indices (`cutFC_source_left`): the fields `right` and `left` of the source facts of the edge at the cut.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Rg : RegularFibre F Lab)
  {Blk : Type} [Fintype Blk] {B : ℕ}

/-- Left multiplication by a combination of a family of vectors indexed by blocks. -/
theorem leftMulMat_sum3 {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (K : Blk → Fin B → Fin B → ℂ)
    (u : Blk → Fin B → Fin B → Rg.Idx N a a → ℂ) (b : Lab) :
    Rg.leftMulMat μ (∑ i, ∑ p, ∑ q, K i p q • u i p q) b = ∑ i, ∑ p, ∑ q, K i p q • Rg.leftMulMat μ (u i p q) b := by
  ext r s
  simp only [leftMulMat, leftMul, RegularFermionFibre.relTensorVec_sum_left,
    RegularFermionFibre.relTensorVec_smul_left, Matrix.mulVec_sum, mulVec_smul, of_apply, Matrix.sum_apply,
    Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]

/-- Right multiplication by a combination of a family of vectors indexed by blocks. -/
theorem rightMulMat_sum3 {N A : Word L} (ν : F.homSpan (.tensor A N) A) {b : Lab} (K : Blk → Fin B → Fin B → ℂ)
    (u : Blk → Fin B → Fin B → Rg.Idx N b b → ℂ) (a : Lab) :
    Rg.rightMulMat ν (∑ i, ∑ p, ∑ q, K i p q • u i p q) a =
      ∑ i, ∑ p, ∑ q, K i p q • Rg.rightMulMat ν (u i p q) a := by
  ext r s
  simp only [rightMulMat, rightMul, RegularFermionFibre.relTensorVec_sum_right,
    RegularFermionFibre.relTensorVec_smul_right, Matrix.mulVec_sum, mulVec_smul, of_apply, Matrix.sum_apply,
    Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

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

/-- **The maps of the strand compose on the fibre at the cut.** -/
theorem cutStrandZ_mul (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (f g : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (a : J₀) :
    (fibreZ pd R Mv).map (strandZ pd ca ha g) a a * (fibreZ pd R Mv).map (strandZ pd ca ha f) a a =
      (fibreZ pd R Mv).map (strandZ pd ca ha (Palette.hcomp (PD) (PW) f g)) a a := by
  subst ha
  rw [← RegularFibre.map_comp]
  exact RegularFibre.map_congr_val _ (by simp only [strandZ, cutZMap, Palette.castMap_rfl]; rfl) _ _ a a

/-- A map of the strand preserving the range of the vacuum (`P_0 A P_0 = A P_0`) preserves it on the fibre. -/
theorem cutVacF_range_of
    (A : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hA : Palette.hcomp (PD) (PW) Q₀ (Palette.hcomp (PD) (PW) A Q₀) = Palette.hcomp (PD) (PW) Q₀ A) (a : J₀)
    (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) (hv : cutVacF pd R Mv Q₀ a *ᵥ v = v) :
    cutVacF pd R Mv Q₀ a *ᵥ ((fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *ᵥ v) =
      (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *ᵥ v := by
  have h1 : (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a *
      (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *
        (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a =
      (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *
        (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a := by
    rw [cutStrandZ_mul, cutStrandZ_mul, cutStrandZ_mul, hA]
  change (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ v = v at hv
  calc (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ
        ((fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *ᵥ v)
      = (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ
        ((fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *ᵥ
          ((fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ v)) := by rw [hv]
    _ = ((fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a *
        (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *
          (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a) *ᵥ v :=
        (congrArg (_ *ᵥ ·) (Matrix.mulVec_mulVec _ _ _)).trans ((Matrix.mulVec_mulVec _ _ _).trans
          (congrArg (· *ᵥ v) (Matrix.mul_assoc _ _ _).symm))
    _ = ((fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *
        (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) Q₀) a a) *ᵥ v := congrArg (· *ᵥ v) h1
    _ = (fibreZ pd R Mv).map (strandZ pd _ (cutL_eq .even) A) a a *ᵥ v :=
        (Matrix.mulVec_mulVec _ _ _).symm.trans (congrArg _ hv)

include hQ in
/-- **`Ψ` preserves the range of the vacuum on the fibre at the cut** (Lemma 17.20). -/
theorem cutPsiF_range (a : J₀) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hv : cutVacF pd R Mv Q₀ a *ᵥ v = v) :
    cutVacF pd R Mv Q₀ a *ᵥ (cutPsiF pd R Mv o a *ᵥ v) = cutPsiF pd R Mv o a *ᵥ v :=
  cutVacF_range_of pd R Mv Q₀ _ (Palette.psiH_vacuum (PD) o Q₀ hQ) a v hv

include hQ in
/-- **`Φ` preserves the range of the vacuum on the fibre at the cut** (Lemma 17.20). -/
theorem cutPhiF_range (a : J₀) (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ)
    (hv : cutVacF pd R Mv Q₀ a *ᵥ v = v) :
    cutVacF pd R Mv Q₀ a *ᵥ (cutPhiF pd R Mv o a *ᵥ v) = cutPhiF pd R Mv o a *ᵥ v :=
  cutVacF_range_of pd R Mv Q₀ _ (Palette.phiUH_vacuum (PD) o Q₀ hQ) a v hv

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ) (upar : Blk → Fin B → ZMod 2)
  (hxQ : ∀ i p q a, cutVacF pd R Mv Q₀ a *ᵥ x i p q a = x i p q a)
  (hxpass : ∀ i p q, CutPassesX pd R Mv o (upar i p + upar i q) (x i p q))
  (hspan : ∀ a (v : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ), cutVacF pd R Mv Q₀ a *ᵥ v = v →
    ∃ K : SymPlGH.Evaluation.Ordinary.TypedRecord.BlockAlg Blk B, v = ∑ i, ∑ p, ∑ q, K i p q • x i p q a)

include hQ hxQ hxpass hspan in
/-- **The edge carries the right units into the span of the left units** (Lemma 17.20; the field `right`). -/
theorem cutFC_source_right (a c : J₀) (i : Blk) (p q : Fin B) :
    ∃ K : SymPlGH.Evaluation.Ordinary.TypedRecord.BlockAlg Blk B,
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c *
          cutUnitRF pd R Mv x (cutL (.odd o)) i q p a c =
        (∑ i', ∑ p', ∑ q', K i' p' q' • cutUnitLF pd R Mv x (cutL (.odd o)) i' p' q' a c) *
          cutParPowX pd R Mv o (upar i p + upar i q) a c *
            (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c := by
  obtain ⟨K, hK⟩ := hspan a (cutPsiF pd R Mv o a *ᵥ x i q p a) (cutPsiF_range pd R Mv o Q₀ hQ a _ (hxQ i q p a))
  refine ⟨K, ?_⟩
  have hR : cutUnitRF pd R Mv x (cutL (.odd o)) i q p a c =
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (x i q p c) a := by
    rw [cutUnitRF_odd, RegularFibre.vecR_actFam]
  have hL : ∀ i' p' q', cutUnitLF pd R Mv x (cutL (.odd o)) i' p' q' a c =
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (x i' p' q' a) c := fun i' p' q' => by
    rw [cutUnitLF_odd, RegularFibre.vecL_actFam]
  have key := cutFC_edge_right pd R Mv o T Rf h Q₀ hQ (upar i q + upar i p) (x i q p) (fun a => hxQ i q p a)
    (hxpass i q p) a c
  have hs := RegularFibre.leftMulMat_sum3 (cutFibreF pd R Mv) (actLX pd o) (fun i p q => K i p q)
    (fun i p q => x i p q a) c
  rw [hK, add_comm (upar i q)] at key
  rw [hR, key, hs]
  simp only [hL]

include hQ hxQ hxpass hspan in
/-- **The edge carries the left units into the span of the right units** (Lemma 17.20; the field `left`). -/
theorem cutFC_source_left (a c : J₀) (i : Blk) (p q : Fin B) :
    ∃ K : SymPlGH.Evaluation.Ordinary.TypedRecord.BlockAlg Blk B,
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c *
          cutUnitLF pd R Mv x (cutL (.odd o)) i p q a c =
        (∑ i', ∑ p', ∑ q', K i' p' q' • cutUnitRF pd R Mv x (cutL (.odd o)) i' q' p' a c) *
          cutParPowX pd R Mv o (upar i p + upar i q) a c *
            (cutFibreF pd R Mv).map (edgeLetter (pd := pd) T Rf o h) a c := by
  obtain ⟨K', hK⟩ := hspan c (cutPhiF pd R Mv o c *ᵥ x i p q c) (cutPhiF_range pd R Mv o Q₀ hQ c _ (hxQ i p q c))
  refine ⟨fun i' => (K' i')ᵀ, ?_⟩
  have hL : cutUnitLF pd R Mv x (cutL (.odd o)) i p q a c =
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (x i p q a) c := by
    rw [cutUnitLF_odd, RegularFibre.vecL_actFam]
  have hR : ∀ i' p' q', cutUnitRF pd R Mv x (cutL (.odd o)) i' q' p' a c =
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (x i' q' p' c) a := fun i' p' q' => by
    rw [cutUnitRF_odd, RegularFibre.vecR_actFam]
  have key := cutFC_edge_left pd R Mv o T Rf h Q₀ hQ (upar i p + upar i q) (x i p q) (fun a => hxQ i p q a)
    (hxpass i p q) a c
  have hs := RegularFibre.rightMulMat_sum3 (cutFibreF pd R Mv) (actRX pd o) (fun i p q => K' i p q)
    (fun i p q => x i p q c) a
  rw [hK] at key
  rw [hL, key, hs]
  simp only [hR, Matrix.transpose_apply]
  have hsum : (∑ i', ∑ p', ∑ q', K' i' p' q' • (cutFibreF pd R Mv).rightMulMat (actRX pd o) (x i' p' q' c) a) =
      ∑ i', ∑ p', ∑ q', K' i' q' p' • (cutFibreF pd R Mv).rightMulMat (actRX pd o) (x i' q' p' c) a :=
    Finset.sum_congr rfl fun i' _ => Finset.sum_comm
  rw [hsum]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
