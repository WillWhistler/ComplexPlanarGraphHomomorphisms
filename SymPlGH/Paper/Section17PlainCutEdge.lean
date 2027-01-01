module

public import SymPlGH.Paper.Section17PlainCutReading
public import SymPlGH.Paper.EdgeCut
public import SymPlGH.Paper.EdgeCalculusCut
public import SymPlGH.Paper.Section17SummandIso

/-!
# Lemma 17.20 in the plain case

In the plain case of Lemma 17.16(b) the wire `𝒜₀` is read through orthonormal points `U` of the strand at the cut
resolving its vacuum `Q₀`, with the coordinate algebra `A` of the points and the trivial parity. On the regular fibre
`cutFibre` of the reading of the palette of the record at the cut over any pointed labels, the component of a
coordinate vector `x` at a label `a` is `sc a x` (`plainCompLin`).

* `edge_exists_plain`: the edge `E`, preceded by the right action of `x`, is the edge followed by the left action of
  `φ(x)`, for a linear map `φ` of `A` read from the map `Ψ` of the strand; `φ` reverses products and carries the unit
  to the unit; `edge_mirror_exists_plain`: the same with the two sides exchanged, for `φ'` read from `Φ`.
* `edge_calculus_plain`, `edge_mirror_calculus_plain`: `1 ⊗ φ` and `1 ⊗ φ'` are the maps `Ψ` and `Φ` of the calculus:
  they keep the range of the vacuum, carry the unit to the unit, and `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{𝒜₀𝒜₀}`.
* `rightAction_coords_plain`: the right action of `x` is the right multiplication by `x`.
* `edge_plain`: Lemma 17.20 in the plain case, with the clause on the summands (`summands_receive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PlainCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette stateZPalette stateZReading PLetter RoleParity stateGenH
  codeFree)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.EdgeCut
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  (hRP : ∀ x, pd.RP x = SymPlGH.Evaluation.Ordinary.Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "RZ" => stateZReading pd.Z R
set_option hygiene false in
local notation "CF" => cutFibre pd R Pl

/-! ## The fibre of the reading of the palette of the record -/

/-- **The regular fibre of the reading of the palette of the record at the chart.** -/
abbrev fibreZP : RegularFibre (stateZPalette (PD) (PW) pd.Z) Lab := (RZ).regularFibre Pl

set_option hygiene false in
local notation "FZ" => fibreZP pd R Pl

/-- The cut fibre has the maps of the fibre of the palette of the record. -/
theorem cutFibre_map_eqP {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : Lab) :
    (CF).map f a b = (FZ).map (cutToZ pd f) a b :=
  rfl

/-- The cut fibre has the tensor isometry of the fibre of the palette of the record. -/
theorem cutFibre_J_eqP (X Y : Word (PLetter Lf.period)) (a c : Lab) : (CF).J X Y a c = (FZ).J X Y a c := by
  change (cutReadingB pd R).fibreJ Pl X Y a c = (RZ).fibreJ Pl X Y a c
  unfold cutReadingB Palette.recordZReading
  exact (GeneratedReading.toSub_fibreJ Pl _ _ _ X Y a c).trans (GeneratedReading.toSub_fibreJ Pl _ _ _ X Y a c)

theorem cutFibre_rightMulMat_eqP {X N : Word (PLetter Lf.period)} (ν : (cutPalB pd).homSpan (.tensor X N) X) {b : Lab}
    (u : (CF).Idx N b b → ℂ) (a : Lab) : (CF).rightMulMat ν u a = (FZ).rightMulMat (cutToZ pd ν) u a := by
  unfold RegularFibre.rightMulMat RegularFibre.rightMul
  rw [cutFibre_J_eqP]
  rfl

theorem cutFibre_leftMulMat_eqP {N X : Word (PLetter Lf.period)} (μ : (cutPalB pd).homSpan (.tensor N X) X) {a : Lab}
    (u : (CF).Idx N a a → ℂ) (b : Lab) : (CF).leftMulMat μ u b = (FZ).leftMulMat (cutToZ pd μ) u b := by
  unfold RegularFibre.leftMulMat RegularFibre.leftMul
  rw [cutFibre_J_eqP]
  rfl

theorem cutFibre_leftMul_eqP {N : Word (PLetter Lf.period)} (μ : (cutPalB pd).homSpan (.tensor N N) N) {a : Lab}
    (x y : (CF).Idx N a a → ℂ) : (CF).leftMul μ x a y = (FZ).leftMul (cutToZ pd μ) x a y := by
  unfold RegularFibre.leftMul
  rw [cutFibre_J_eqP]
  rfl

/-- **Maps with the same reading have the same fibre.** -/
theorem fibreZP_map_congr {X Y : Word (PLetter Lf.period)} (f g : (stateZPalette (PD) (PW) pd.Z).homSpan X Y)
    (h : (RZ).G f = (RZ).G g) (a b : Lab) : (FZ).map f a b = (FZ).map g a b := by
  change (RZ).fibreMap Pl f a b = (RZ).fibreMap Pl g a b
  unfold GeneratedReading.fibreMap
  rw [h]

/-! ## The edge, the actions and the projection of an odd letter on the fibre -/

section EdgeFacts

variable (o : Bool) (cx : CompiledLetter Lf.period) (hx : cx = .odd o) (a e : Lab)

theorem fibreZP_proj_edge :
    (FZ).map (projZ pd o cx hx) a e * (FZ).map (edgeZ pd o cx hx) a e = (FZ).map (edgeZ pd o cx hx) a e := by
  subst hx
  rw [← RegularFibre.map_comp]
  congr 1
  exact Subtype.ext (SymPlGH.Evaluation.Ordinary.Palette.edgeProj_route (PD) (PW) o)

theorem fibreZP_adj_edge :
    (FZ).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e * (FZ).map (edgeZ pd o cx hx) a e =
      (FZ).map (projZ pd o cx hx) a e := by
  subst hx
  rw [← RegularFibre.map_comp]
  congr 1
  exact Subtype.ext (SymPlGH.Evaluation.Ordinary.Palette.edgeUnit_route (PD) (PW) o)

theorem fibreZP_edge_adj :
    (FZ).map (edgeZ pd o cx hx) a e * (FZ).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e =
      (FZ).map (projZ pd o cx hx) a e := by
  subst hx
  rw [← RegularFibre.map_comp]
  congr 1
  exact Subtype.ext (SymPlGH.Evaluation.Ordinary.Palette.edgeUnit'_route (PD) (PW) o)

theorem fibreZP_right_proj (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (u : (FZ).Idx (.letter (some ca)) e e → ℂ) :
    (FZ).rightMulMat (rightZ pd o ca ha cx hx) u a * (FZ).map (projZ pd o cx hx) a e =
      (FZ).rightMulMat (rightZ pd o ca ha cx hx) u a := by
  subst hx ha
  have h : (rightZ pd o _ rfl _ rfl).1 * ((projZ pd o _ rfl).1 ⊗ₖ
      (1 : Mat (stateZPalette (PD) (PW) pd.Z).dim (.letter (some CompiledLetter.even))
        (.letter (some CompiledLetter.even)))) = (rightZ pd o _ rfl _ rfl).1 :=
    SymPlGH.Evaluation.Ordinary.Palette.rightActProj_route (PD) (PW) o
  exact RegularFibre.rightMulMat_absorb (FZ) (rightZ pd o _ rfl _ rfl) (projZ pd o _ rfl) h u a

theorem fibreZP_left_proj (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (u : (FZ).Idx (.letter (some ca)) a a → ℂ) :
    (FZ).leftMulMat (leftZ pd o ca ha cx hx) u e * (FZ).map (projZ pd o cx hx) a e =
      (FZ).leftMulMat (leftZ pd o ca ha cx hx) u e := by
  subst hx ha
  have h : (leftZ pd o _ rfl _ rfl).1 * ((1 : Mat (stateZPalette (PD) (PW) pd.Z).dim
      (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))) ⊗ₖ (projZ pd o _ rfl).1) =
      (leftZ pd o _ rfl _ rfl).1 :=
    SymPlGH.Evaluation.Ordinary.Palette.leftActProj_route (PD) (PW) o
  exact RegularFibre.leftMulMat_absorb (FZ) (leftZ pd o _ rfl _ rfl) (projZ pd o _ rfl) h u e

end EdgeFacts

/-! ## The source relations and the edge identities on the fibre -/

section Source

variable (o : Bool) (ca : CompiledLetter Lf.period) (ha : ca = .even) (cx : CompiledLetter Lf.period)
  (hx : cx = .odd o)
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : SymPlGH.Evaluation.Ordinary.Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
  (y : ∀ a : Lab, (FZ).Idx (.letter (some ca)) a a → ℂ)
  (hy : ∀ a, (FZ).map (strandZ pd ca ha Q₀) a a *ᵥ y a = y a)
  (hpass : ∀ a e (z : (FZ).Idx (.letter (some cx)) a e → ℂ),
    (FZ).map (crossZ pd o ca ha cx hx) a e *ᵥ
        ((FZ).J (.letter (some ca)) (.letter (some cx)) a e *ᵥ relTensorVec a (y a) z) =
      (FZ).J (.letter (some cx)) (.letter (some ca)) a e *ᵥ relTensorVec e z (y e))

include hQ hy hpass in
/-- **The edge identity for the right action** on the fibre in the plain case: `U R_{y_e} = L_{Ψ_a(y_a)} U`. -/
theorem edge_right_genP (a e : Lab) :
    (FZ).map (edgeZ pd o cx hx) a e * (FZ).rightMulMat (rightZ pd o ca ha cx hx) (y e) a =
      (FZ).leftMulMat (leftZ pd o ca ha cx hx)
          ((FZ).map (strandZ pd ca ha (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)) a a *ᵥ y a) e *
        (FZ).map (edgeZ pd o cx hx) a e := by
  have hcore : (FZ).map (edgeZ pd o cx hx) a e * (FZ).rightMulMat (rightZ pd o ca ha cx hx) (y e) a *
      (FZ).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e * 1 * (FZ).map (projZ pd o cx hx) a e =
      (FZ).leftMulMat (leftZ pd o ca ha cx hx)
        ((FZ).map (strandZ pd ca ha (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)) a a *ᵥ y a) e := by
    subst ha hx
    refine RegularFibre.source_right_fibre _ _ _ _ _ _ _ _ y (fun _ _ => 1) ?_ hy
      (fun a e z => by rw [Matrix.one_mulVec]; exact hpass a e z) a e
    have h := congrArg Subtype.val (SymPlGH.Evaluation.Ordinary.Palette.sourceRightO_palette_vac (PD) o Q₀ hQ)
    dsimp only [SymPlGH.Evaluation.Ordinary.Palette.hcomp, SymPlGH.Evaluation.Ordinary.Palette.htens,
      SymPlGH.Evaluation.Ordinary.Palette.hid] at h
    have e1 : (SymPlGH.Evaluation.Ordinary.Palette.sourceRightOH (PD) (PW) o).1 =
        (SymPlGH.Evaluation.Ordinary.Palette.edgeXH (PD) (PW) o).1 *
        ((SymPlGH.Evaluation.Ordinary.Palette.rightActH (PD) (PW) o).1 *
          (((SymPlGH.Evaluation.Ordinary.Palette.edgeXH (PD) (PW) o).1ᴴ ⊗ₖ
            (1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
              (.letter (some CompiledLetter.even)))) *
          ((stateGenH (PD) (PW) (SymPlGH.Evaluation.Ordinary.Palette.crossGenAX (PD) (PW) o)).1 *
            ((1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
              (.letter (some CompiledLetter.even))) ⊗ₖ
                (SymPlGH.Evaluation.Ordinary.Palette.projXH (PD) (PW) o).1)))) := by
      simp only [SymPlGH.Evaluation.Ordinary.Palette.sourceRightOH,
        SymPlGH.Evaluation.Ordinary.Palette.sourceRightODiag, SymPlGH.Evaluation.Ordinary.Palette.edgeXH,
        SymPlGH.Evaluation.Ordinary.Palette.projXH, SymPlGH.Evaluation.Ordinary.Palette.rightActH, stateGenH,
        Alphabet.read', Matrix.mul_assoc]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at h
    exact h
  have e := RegularFibre.edge_of_source _ _ _ _ _ _ hcore (fibreZP_proj_edge pd R Pl o cx hx a e)
    (fibreZP_adj_edge pd R Pl o cx hx a e) (fibreZP_right_proj pd R Pl o cx hx a e ca ha (y e))
    (by rw [Matrix.one_mul, Matrix.mul_one]) (Matrix.one_mul 1)
  rw [Matrix.mul_one] at e
  exact e

include hQ hy hpass in
/-- **The edge identity for the left action** on the fibre in the plain case: `U L_{y_a} = R_{Φ_e(y_e)} U`. -/
theorem edge_left_genP (a e : Lab) :
    (FZ).map (edgeZ pd o cx hx) a e * (FZ).leftMulMat (leftZ pd o ca ha cx hx) (y a) e =
      (FZ).rightMulMat (rightZ pd o ca ha cx hx)
          ((FZ).map (strandZ pd ca ha (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)) e e *ᵥ y e) a *
        (FZ).map (edgeZ pd o cx hx) a e := by
  have hcore : (FZ).map (edgeZ pd o cx hx) a e * (FZ).leftMulMat (leftZ pd o ca ha cx hx) (y a) e *
      (FZ).map (RegularFibre.adjMap (edgeZ pd o cx hx)) a e * 1 * (FZ).map (projZ pd o cx hx) a e =
      (FZ).rightMulMat (rightZ pd o ca ha cx hx)
        ((FZ).map (strandZ pd ca ha (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)) e e *ᵥ y e) a := by
    subst ha hx
    refine RegularFibre.source_left_fibre _ _ _ _ _ _ _ y (fun _ _ => 1) _ ?_ ?_ (fun _ _ => Matrix.one_mul 1) hy
      (fun a e z => by rw [Matrix.one_mulVec]; exact hpass a e z) a e
    swap
    · exact SymPlGH.Evaluation.Ordinary.Palette.crossGenAX_isometry (PD) (PW) o
    have h := congrArg Subtype.val (SymPlGH.Evaluation.Ordinary.Palette.sourceLeftU_palette_vac (PD) o Q₀ hQ)
    dsimp only [SymPlGH.Evaluation.Ordinary.Palette.hcomp, SymPlGH.Evaluation.Ordinary.Palette.htens,
      SymPlGH.Evaluation.Ordinary.Palette.hid] at h
    have e1 : (SymPlGH.Evaluation.Ordinary.Palette.sourceLeftUH (PD) (PW) o).1 =
        (SymPlGH.Evaluation.Ordinary.Palette.edgeXH (PD) (PW) o).1 *
        ((SymPlGH.Evaluation.Ordinary.Palette.leftActH (PD) (PW) o).1 *
          (((1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
            (.letter (some CompiledLetter.even))) ⊗ₖ (SymPlGH.Evaluation.Ordinary.Palette.edgeXH (PD) (PW) o).1ᴴ) *
          ((stateGenH (PD) (PW) (SymPlGH.Evaluation.Ordinary.Palette.crossGenAX (PD) (PW) o)).1ᴴ *
            ((SymPlGH.Evaluation.Ordinary.Palette.projXH (PD) (PW) o).1 ⊗ₖ
              (1 : Mat (statePalette (PD) (PW)).dim (.letter (some CompiledLetter.even))
                (.letter (some CompiledLetter.even))))))) := by
      simp only [SymPlGH.Evaluation.Ordinary.Palette.sourceLeftUH,
        SymPlGH.Evaluation.Ordinary.Palette.sourceLeftUDiag, SymPlGH.Evaluation.Ordinary.Palette.edgeXH,
        SymPlGH.Evaluation.Ordinary.Palette.projXH, SymPlGH.Evaluation.Ordinary.Palette.leftActH, stateGenH,
        Alphabet.read', Matrix.mul_assoc]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc] at h
    exact h
  have e := RegularFibre.edge_of_source _ _ _ _ _ _ hcore (fibreZP_proj_edge pd R Pl o cx hx a e)
    (fibreZP_adj_edge pd R Pl o cx hx a e) (fibreZP_left_proj pd R Pl o cx hx a e ca ha (y a))
    (by rw [Matrix.one_mul, Matrix.mul_one]) (Matrix.one_mul 1)
  rw [Matrix.mul_one] at e
  exact e

end Source

/-! ## The record maps on the fibre -/

section Record

variable (o : Bool) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))

include Rf in
theorem cutFZ_actRX (a b : Lab) :
    (CF).map (actRX pd o) a b = (FZ).map (rightZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a b :=
  fibreZP_map_congr pd R Pl _ _ (((cutReadingB_G_eq pd R (actRX pd o)).symm.trans (G_actRX pd R Tu Rf o)).trans
    (cutG_rightAct_gen pd R o _ (cutL_eq _) _ (cutL_eq _))) a b

include Rf in
theorem cutFZ_actLX (a b : Lab) :
    (CF).map (actLX pd o) a b = (FZ).map (leftZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a b :=
  fibreZP_map_congr pd R Pl _ _ (((cutReadingB_G_eq pd R (actLX pd o)).symm.trans (G_actLX pd R Tu Rf o)).trans
    (cutG_leftAct_gen pd R o _ (cutL_eq _) _ (cutL_eq _))) a b

include hRP in
theorem cutFZ_RPX (a b : Lab) :
    (CF).map (cutRPX pd o) a b = (FZ).map (projZ pd o _ (cutL_eq (.odd o))) a b :=
  fibreZP_map_congr pd R Pl _ _ (((cutReadingB_G_eq pd R (cutRPX pd o)).symm.trans (G_cutRPX pd R hRP o)).trans
    (cutG_proj_gen pd R o _ (cutL_eq _))) a b

theorem cutFZ_edge_scale (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (a b : Lab) :
    (CF).map (edgeLetter (pd := pd) Tu Rf o h) a b =
      (PD).tri.scale • (FZ).map (edgeZ pd o _ (cutL_eq (.odd o))) a b := by
  rw [cutFibre_map_eqP, ← RegularFibre.map_smul]
  refine fibreZP_map_congr pd R Pl _ _ ?_ a b
  rw [(RZ).G_smul, ← cutG_edge_gen pd R o _ (cutL_eq _)]
  exact (cutReadingB_G_eq pd R _).symm.trans (cutReadingB_G_edgeLetter_scale pd R o Tu Rf h)

include hRP in
/-- **The edge at the cut is unitary up to `|s|²` on the range of the read projection**, and the read projection
fixes it on both sides. -/
theorem edge_unitary_plain (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ a c : Lab,
      (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c * ((CF).map (edgeLetter (pd := pd) Tu Rf o h) a c)ᴴ =
        κ • (CF).map (cutRPX pd o) a c ∧
      (CF).map (cutRPX pd o) a c * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c =
        (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c ∧
      (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c * (CF).map (cutRPX pd o) a c =
        (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
  refine ⟨star (PD).tri.scale * (PD).tri.scale, edgeScale_ne_zero, fun a c => ?_⟩
  have hE' := cutFZ_edge_scale pd R Pl o Rf h a c
  have hP := cutFZ_RPX pd hRP R Pl o a c
  have hadj : ((FZ).map (edgeZ pd o _ (cutL_eq (.odd o))) a c)ᴴ =
      (FZ).map (RegularFibre.adjMap (edgeZ pd o _ (cutL_eq (.odd o)))) a c :=
    ((FZ).map_adjoint _ a c).symm
  have h1 : (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c * ((CF).map (edgeLetter (pd := pd) Tu Rf o h) a c)ᴴ =
      (star (PD).tri.scale * (PD).tri.scale) • (CF).map (cutRPX pd o) a c := by
    rw [hE', hP]
    erw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
      fibreZP_edge_adj pd R Pl o _ (cutL_eq _) a c, mul_comm]
    rfl
  have h2 : (CF).map (cutRPX pd o) a c * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c =
      (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    rw [hE', hP]
    erw [Matrix.mul_smul, fibreZP_proj_edge pd R Pl o _ (cutL_eq _) a c]
  have h3 : ((CF).map (edgeLetter (pd := pd) Tu Rf o h) a c)ᴴ * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c =
      (star (PD).tri.scale * (PD).tri.scale) • (CF).map (cutRPX pd o) a c := by
    rw [hE', hP]
    erw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadj,
      fibreZP_adj_edge pd R Pl o _ (cutL_eq _) a c]
    rfl
  refine ⟨h1, h2, ?_⟩
  have hk : star (PD).tri.scale * (PD).tri.scale ≠ 0 := edgeScale_ne_zero
  have e : (star (PD).tri.scale * (PD).tri.scale) • ((CF).map (edgeLetter (pd := pd) Tu Rf o h) a c * (CF).map (cutRPX pd o) a c) =
      (star (PD).tri.scale * (PD).tri.scale) • (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    rw [← Matrix.mul_smul, ← h3, ← Matrix.mul_assoc, h1, Matrix.smul_mul, h2]
  exact smul_right_injective _ hk e

include hRP in
/-- **The left action of the strand on the rows of an odd letter at the cut is faithful** on the regular fibre. -/
theorem faithL_plain (a : Lab) (w : (CF).Idx (.letter qStrandL) a a → ℂ)
    (hw : ∀ c, (CF).leftMulMat (actLX pd o) w c * (CF).map (cutRPX pd o) a c = 0) : w = 0 := by
  obtain ⟨Rf⟩ := nonempty_physRecordField_cover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅
    PhysTagsC.unit_algebraic fun z hz => absurd hz (Finset.notMem_empty z)
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcapIn : cutSigIn Tu Rf (.cap (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)] := by
    rw [cutSigIn_cap, Bool.not_not]
  obtain ⟨hassoc, hηL, hηR, -⟩ := cutStrandLaws_of pd Tu Rf R hc hr (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
    (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hA := cutXActLaws_of pd R Tu Rf hRP o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca
    (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr (cutSigIn_copy Tu Rf)
    (cutSigOut_copy Tu Rf) (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hL : LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf))
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) := by
    rw [actLX_eq_gRZ pd R Tu Rf o hcu hca (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn
      (cutSigOut_cap Tu Rf (!o))]
    exact hA.1
  cases o
  · exact RegularFibre.eq_zero_of_leftMulMat_mul_eq_zero (CF) _ _ hηR (actLX pd false) hL.1
      (cutRPX pd false) hL.2.1 (cutCupX pd Tu Rf true) (cutCurryL pd Tu Rf true)
      (by simp only [cutCurryL, qcomp, Matrix.mul_assoc]; rfl) one_ne_zero
      (by rw [cutCurryL_iso pd R Tu Rf true, one_smul]) w hw
  · exact RegularFibre.eq_zero_of_leftMulMat_mul_eq_zero (CF) _ _ hηR (actLX pd true) hL.1
      (cutRPX pd true) hL.2.1 (cutCupX pd Tu Rf false) (cutCurryL pd Tu Rf false)
      (by simp only [cutCurryL, qcomp, Matrix.mul_assoc]; rfl) one_ne_zero
      (by rw [cutCurryL_iso pd R Tu Rf false, one_smul]) w hw

include hRP in
/-- **The right action of the strand on the columns of an odd letter at the cut is faithful** on the regular fibre. -/
theorem faithR_plain (c : Lab) (w : (CF).Idx (.letter qStrandL) c c → ℂ)
    (hw : ∀ a, (CF).rightMulMat (actRX pd o) w a * (CF).map (cutRPX pd o) a c = 0) : w = 0 := by
  obtain ⟨Rf⟩ := nonempty_physRecordField_cover (PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀) ∅
    PhysTagsC.unit_algebraic fun z hz => absurd hz (Finset.notMem_empty z)
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hcapIn : cutSigIn Tu Rf (.cap (!o)) =
      [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)] := by
    rw [cutSigIn_cap, Bool.not_not]
  obtain ⟨hassoc, hηL, hηR, -⟩ := cutStrandLaws_of pd Tu Rf R hc hr (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
    (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hA := cutXActLaws_of pd R Tu Rf hRP o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca
    (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr (cutSigIn_copy Tu Rf)
    (cutSigOut_copy Tu Rf) (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)
  have hRL : RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf))
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) := by
    rw [actRX_eq_gRZ pd R Tu Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o)]
    exact hA.2
  exact RegularFibre.eq_zero_of_rightMulMat_mul_eq_zero (CF) _ _ hηL (actRX pd o) hRL.1
    (cutRPX pd o) hRL.2.1 (cutCupXR pd Tu Rf o) (cutCurryR pd Tu Rf o)
    (by simp only [cutCurryR, cutCupBesideR, cutAssocR, cutActBesideR, qcomp, Matrix.mul_assoc]; rfl) one_ne_zero
    (by rw [cutCurryR_iso pd R Tu Rf o, one_smul]) w hw

end Record

/-! ## The vacuum range on the fibre -/

section Vacuum

/-- **The maps of the strand compose on the fibre of the palette of the record.** -/
theorem strandZP_mul (ca : CompiledLetter Lf.period) (ha : ca = .even)
    (f g : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (a : Lab) :
    (FZ).map (strandZ pd ca ha g) a a * (FZ).map (strandZ pd ca ha f) a a =
      (FZ).map (strandZ pd ca ha (SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) f g)) a a := by
  subst ha
  rw [← RegularFibre.map_comp]
  exact RegularFibre.map_congr_val _ (by simp only [strandZ, cutZMap, SymPlGH.Evaluation.Ordinary.Palette.castMap_rfl]; rfl)
    _ _ a a

variable (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))

/-- A map of the strand preserving the range of the vacuum (`Q₀ A Q₀ = A Q₀`) preserves it on the fibre. -/
theorem vacP_range_of
    (B : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hB : SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) Q₀ (SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) B Q₀) =
      SymPlGH.Evaluation.Ordinary.Palette.hcomp (PD) (PW) Q₀ B) (a : Lab)
    (v : (FZ).Idx (.letter qStrandL) a a → ℂ) (hv : (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ v = v) :
    (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ ((FZ).map (strandZ pd _ (cutL_eq .even) B) a a *ᵥ v) =
      (FZ).map (strandZ pd _ (cutL_eq .even) B) a a *ᵥ v := by
  have h1 : (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a * (FZ).map (strandZ pd _ (cutL_eq .even) B) a a *
        (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a =
      (FZ).map (strandZ pd _ (cutL_eq .even) B) a a * (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a := by
    rw [strandZP_mul, strandZP_mul, strandZP_mul, hB]
  calc (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ ((FZ).map (strandZ pd _ (cutL_eq .even) B) a a *ᵥ v)
      = (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ ((FZ).map (strandZ pd _ (cutL_eq .even) B) a a *ᵥ
          ((FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ v)) := by rw [hv]
    _ = ((FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a * (FZ).map (strandZ pd _ (cutL_eq .even) B) a a *
          (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a) *ᵥ v :=
        (congrArg (_ *ᵥ ·) (Matrix.mulVec_mulVec _ _ _)).trans ((Matrix.mulVec_mulVec _ _ _).trans
          (congrArg (· *ᵥ v) (Matrix.mul_assoc _ _ _).symm))
    _ = ((FZ).map (strandZ pd _ (cutL_eq .even) B) a a * (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a) *ᵥ v :=
        congrArg (· *ᵥ v) h1
    _ = (FZ).map (strandZ pd _ (cutL_eq .even) B) a a *ᵥ v :=
        (Matrix.mulVec_mulVec _ _ _).symm.trans (congrArg _ hv)

end Vacuum

/-- A vector equal to its negative is zero. -/
theorem eq_zero_of_eq_neg_vec {n : ℕ} {x : Fin n → ℂ} (h : x = -x) : x = 0 := by
  funext i
  have := congrFun h i
  simp only [Pi.neg_apply] at this
  simp only [Pi.zero_apply]
  linear_combination this / 2

/-- With the trivial parity a homogeneous element of odd degree is zero. -/
theorem odd_zero_of_trivial {A : FinSuperStarAlgebra} (hγ : A.γ = 1) {x : Fin A.N → ℂ} {b : Bool}
    (hx : A.γ *ᵥ x = (if b then -x else x)) (hb : b = true) : x = 0 := by
  subst hb
  rw [hγ, Matrix.one_mulVec] at hx
  exact eq_zero_of_eq_neg_vec (by simpa using hx)

theorem mul_zero_left' (A : FinSuperStarAlgebra) (y : Fin A.N → ℂ) : A.mul 0 y = 0 := by
  funext i
  simp [FinSuperStarAlgebra.mul, vecTensor, Matrix.mulVec, dotProduct]

theorem mul_zero_right' (A : FinSuperStarAlgebra) (x : Fin A.N → ℂ) : A.mul x 0 = 0 := by
  funext i
  simp [FinSuperStarAlgebra.mul, vecTensor, Matrix.mulVec, dotProduct]

/-- **The signed reversal of products from the unsigned one**, at the trivial parity. -/
theorem signed_anti_of_trivial {A : FinSuperStarAlgebra} (hγ : A.γ = 1) (φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ))
    (h : ∀ x y, φ (A.mul x y) = A.mul (φ y) (φ x)) :
    ∀ x y (bx by' : Bool), A.γ *ᵥ x = (if bx then -x else x) → A.γ *ᵥ y = (if by' then -y else y) →
      φ (A.mul x y) = (if bx && by' then -1 else 1 : ℂ) • A.mul (φ y) (φ x) := by
  intro x y bx by' hx hy
  cases bx <;> cases by'
  · simp [h]
  · simp [h]
  · simp [h]
  · have hx0 := odd_zero_of_trivial hγ hx rfl
    subst hx0
    simp [mul_zero_left', mul_zero_right']

/-! ## Lemma 17.20 on the coordinates of the points -/

section Points

variable (o : Bool) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
  (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : SymPlGH.Evaluation.Ordinary.Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
  {A : FinSuperStarAlgebra}
  (U : Fin A.N → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL))) (s : ℂ)
  (horth : ∀ i j, U j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = if i = j then 𝟙 _ else 0)
  (hPr : (RZ).G (strandZ pd _ (cutL_eq .even) Q₀) = pointsProj (DaggerKaroubi.monoidalDagger d) U)
  (hprod : ∀ x y, (λ_ (𝟙_ _)).inv ≫ (coordPt U (s • x) ⊗ₘ coordPt U (s • y)) ≫
    (cutReadingB pd R).pointMul (mulS pd Rf) = coordPt U (s • A.mul x y))
  (hη : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (unitS pd Rf) = coordPt U (s • A.u))
  (hs : s ≠ 0) (hγ : A.γ = 1)
  (hg : ∀ i, (RZ).PointPasses (U i) ((RZ).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))

set_option hygiene false in
local notation "sc" => plainCompLin Pl (cutReadingB pd R) U s

/-- The trivial parity of the regular fibre. -/
abbrev parZ : ∀ (W : Word (PLetter Lf.period)) (a b : Lab), (CF).Idx W a b → ZMod 2 := fun _ _ _ _ => 0

theorem gradingOp_parZ (W : Word (PLetter Lf.period)) (a b : Lab) :
    SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl W a b) = 1 :=
  SymPlGH.Algebra.SuperStar.gradingOp_zero

set_option hygiene false in
local notation "scZ" => plainCompLin Pl (RZ) U s

/-- The map `Ψ` of the edge on the fibre of the strand at a label. -/
abbrev cutPsiP (a : Lab) :
    Matrix ((CF).Idx (.letter qStrandL) a a) ((CF).Idx (.letter qStrandL) a a) ℂ :=
  (FZ).map (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.psiH (PD) (PW) o)) a a

/-- The map `Φ` of the edge on the fibre of the strand at a label. -/
abbrev cutPhiP (a : Lab) :
    Matrix ((CF).Idx (.letter qStrandL) a a) ((CF).Idx (.letter qStrandL) a a) ℂ :=
  (FZ).map (strandZ pd _ (cutL_eq .even) (SymPlGH.Evaluation.Ordinary.Palette.phiUH (PD) (PW) o)) a a

/-- The components at the cut are those of the reading of the palette of the record. -/
theorem plainComp_cut_eqP (x : Fin A.N → ℂ) (a : Lab) : sc a x = scZ a x := rfl

include horth hPr in
theorem scP_vac (x : Fin A.N → ℂ) (a : Lab) :
    (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ scZ a x = scZ a x :=
  plainComp_vac Pl (RZ) _ (point_comp_of_points (RZ) _ horth hPr) x a

include hPr hs in
theorem scP_onto (a : Lab) (v : (FZ).Idx (.letter qStrandL) a a → ℂ)
    (hv : (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ v = v) : ∃ x, v = scZ a x :=
  plainComp_onto_vacRange Pl (RZ) hs _ hPr a v hv

include hg in
theorem scP_pass (x : Fin A.N → ℂ) (a e : Lab) (z : (FZ).Idx (.letter (cutL (.odd o))) a e → ℂ) :
    (FZ).map (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a e *ᵥ
        ((FZ).J (.letter qStrandL) (.letter (cutL (.odd o))) a e *ᵥ relTensorVec a (scZ a x) z) =
      (FZ).J (.letter (cutL (.odd o))) (.letter qStrandL) a e *ᵥ relTensorVec e z (scZ e x) :=
  map_J_plainComp Pl (RZ) _ hg x a e z

include horth hPr hprod hη hs hγ hg hRP hQ in
/-- **Lemma 17.20, the first half, in the plain case**: at every row label `a` there is a linear map `φ` of the
coordinate algebra `A`, read from the map `Ψ` of the strand (the coordinates of `1 ⊗ φ`), such that the edge,
preceded by the right action of `x`, is the edge followed by the left action of `φ(x)`; `φ` preserves the trivial
parity, reverses products and carries the unit to the unit. -/
theorem edge_exists_plain (a : Lab) :
    ∃ φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (c : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c * (CF).rightMulMat (actRX pd o) (sc c x) a =
        (CF).leftMulMat (actLX pd o) (sc a (φ x)) c * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c) ∧
      (∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x) ∧ (∀ x y, φ (A.mul x y) = A.mul (φ y) (φ x)) ∧ φ A.u = A.u ∧
      (∀ x, sc a (φ x) = cutPsiP pd R Pl o a *ᵥ sc a x) := by
  obtain ⟨hL, hRl⟩ := actLaws pd hRP R Rf o
  obtain ⟨κ, hκ, hE⟩ := edge_unitary_plain pd hRP R Pl o Rf h
  have hmul : ∀ a x y, sc a (A.mul x y) = (CF).leftMul (mulS pd Rf) (sc a x) a (sc a y) := fun a x y =>
    (leftMul_plainComp Pl (cutReadingB pd R) (mulS pd Rf) hprod x y a).symm
  have hunit : ∀ a, sc a A.u = (CF).unitVec (unitS pd Rf) a := fun a =>
    plainComp_unit Pl (cutReadingB pd R) (unitS pd Rf) hη a
  have hinj : ∀ a x, sc a x = 0 → x = 0 := fun a x h0 => plainComp_injective Pl (cutReadingB pd R) horth hs a x h0
  have hΨr : ∀ x, ∃ x', cutPsiP pd R Pl o a *ᵥ sc a x = sc a x' := fun x =>
    scP_onto pd R Pl Q₀ U s hPr hs a _ (vacP_range_of pd R Pl Q₀ _
      (SymPlGH.Evaluation.Ordinary.Palette.psiH_vacuum (PD) o Q₀ hQ) a _ (scP_vac pd R Pl Q₀ U s horth hPr x a))
  set φ := RegularFibre.coordMap (CF) sc a (hinj a) (cutPsiP pd R Pl o a) hΨr
  have hsc : ∀ x, sc a (φ x) = cutPsiP pd R Pl o a *ᵥ sc a x :=
    RegularFibre.sc_coordMap (CF) sc a (hinj a) (cutPsiP pd R Pl o a) hΨr
  have hlaw : ∀ x (c : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c *
      (CF).rightMulMat (actRX pd o) (sc c x) a =
        (CF).leftMulMat (actLX pd o) (sc a (φ x)) c * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    intro x c
    have core := edge_right_genP pd R Pl o _ (cutL_eq .even) _ (cutL_eq (.odd o)) Q₀ hQ (fun a => scZ a x)
      (fun a => scP_vac pd R Pl Q₀ U s horth hPr x a) (fun a e z => scP_pass pd R Pl o U s hg x a e z) a c
    have hR := RegularFibre.rightMulMat_congr (FZ) (cutToZ pd (actRX pd o)) _ (cutFZ_actRX pd R Pl o Rf) (sc c x) a
    have hLm := RegularFibre.leftMulMat_congr (FZ) (cutToZ pd (actLX pd o)) _ (cutFZ_actLX pd R Pl o Rf)
      (sc a (φ x)) c
    rw [cutFibre_rightMulMat_eqP, cutFibre_leftMulMat_eqP, hR, hLm, cutFZ_edge_scale pd R Pl o Rf h, hsc]
    erw [Matrix.smul_mul, core]
    exact (Matrix.mul_smul _ _ _).symm
  have hparMap : ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : Lab),
      (CF).map f a b * SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl X a b) =
        SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl Y a b) * (CF).map f a b := by
    intro X Y f a b
    simp only [gradingOp_parZ, Matrix.mul_one, Matrix.one_mul]
  have hparJ : ∀ (X Y : Word (PLetter Lf.period)) (a c b : Lab) (x : (CF).Idx X a b → ℂ) (y : (CF).Idx Y b c → ℂ)
      (s t : ℂ), SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl X a b) *ᵥ x = s • x →
        SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl Y b c) *ᵥ y = t • y →
        SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl (.tensor X Y) a c) *ᵥ
            ((CF).J X Y a c *ᵥ relTensorVec b x y) = (s * t) • ((CF).J X Y a c *ᵥ relTensorVec b x y) := by
    intro X Y a c b x y s t hx hy
    simp only [gradingOp_parZ, Matrix.one_mulVec] at hx hy ⊢
    conv_lhs => rw [hx, hy]
    rw [RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  have hlaw' : ∀ x (c : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c *
      (CF).rightMulMat (actRX pd o) (sc c x) a =
        (CF).leftMulMat (actLX pd o) (sc a (φ x)) c * RegularFibre.gradPow (CF) (Y := .letter (cutL (.odd o))) (parZ pd R Pl)
          false a c * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    intro x c
    simp only [RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one]
    exact hlaw x c
  have hfaith := faithL_plain pd hRP R Pl o
  have hanti : ∀ x y, φ (A.mul x y) = A.mul (φ y) (φ x) := fun x y => by
    refine RegularFibre.sc_inj (CF) sc a (hinj a) ?_
    rw [hsc, hmul a (φ y) (φ x), hsc, hsc]
    have e := RegularFibre.edge_anti (CF) (mulS pd Rf) (cutRPX pd o) (actLX pd o) hL.1
      (actRX pd o) hRl.1 (parZ pd R Pl) hparMap hparJ
      (fun a c => (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c) (fun _ _ => κ) (fun _ _ => hκ)
      (fun a c => (hE a c).1) hfaith a (fun c => sc c x) (fun c => sc c y)
      (fun c => sc c (A.mul x y)) false false (cutPsiP pd R Pl o a *ᵥ sc a x) (cutPsiP pd R Pl o a *ᵥ sc a y)
      (cutPsiP pd R Pl o a *ᵥ sc a (A.mul x y)) (fun c => hmul c x y)
      (fun c => by rw [← hsc]; exact hlaw' x c) (fun c => by rw [← hsc]; exact hlaw' y c)
      (fun c => by rw [← hsc]; exact hlaw' _ c)
      (by simp only [gradingOp_parZ, Matrix.one_mulVec, Bool.false_eq_true,
        ↓reduceIte])
    rw [e]
    exact one_smul ℂ _
  refine ⟨φ, hlaw, fun x => by rw [hγ, Matrix.one_mulVec, Matrix.one_mulVec], hanti, ?_, hsc⟩
  refine RegularFibre.sc_inj (CF) sc a (hinj a) ?_
  rw [hsc, hunit]
  refine RegularFibre.edge_unit (CF) (unitS pd Rf) (cutRPX pd o) (actLX pd o) hL.2.1
    (actRX pd o) hRl.2.1 (fun a c => (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c)
    (fun _ _ => κ) (fun _ _ => hκ) (fun a c => (hE a c).1) (fun a c => (hE a c).2.1) (fun a c => (hE a c).2.2)
    hfaith a _ fun c => ?_
  have e := hlaw A.u c
  rw [hsc, hunit, hunit] at e
  exact e

include horth hPr hprod hη hs hγ hg hRP hQ in
/-- **Lemma 17.20, the second half, in the plain case**: at every column label `c` there is a linear map `φ'` of
the coordinate algebra `A`, read from the map `Φ` of the strand (the coordinates of `1 ⊗ φ'`), such that the edge,
preceded by the left action of `x`, is the edge followed by the right action of `φ'(x)`; `φ'` preserves the trivial
parity, reverses products and carries the unit to the unit. -/
theorem edge_mirror_exists_plain (c : Lab) :
    ∃ φ' : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (a : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c * (CF).leftMulMat (actLX pd o) (sc a x) c =
        (CF).rightMulMat (actRX pd o) (sc c (φ' x)) a * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c) ∧
      (∀ x, φ' (A.γ *ᵥ x) = A.γ *ᵥ φ' x) ∧ (∀ x y, φ' (A.mul x y) = A.mul (φ' y) (φ' x)) ∧ φ' A.u = A.u ∧
      (∀ x, sc c (φ' x) = cutPhiP pd R Pl o c *ᵥ sc c x) := by
  obtain ⟨hL, hRl⟩ := actLaws pd hRP R Rf o
  obtain ⟨κ, hκ, hE⟩ := edge_unitary_plain pd hRP R Pl o Rf h
  have hmul : ∀ a x y, sc a (A.mul x y) = (CF).leftMul (mulS pd Rf) (sc a x) a (sc a y) := fun a x y =>
    (leftMul_plainComp Pl (cutReadingB pd R) (mulS pd Rf) hprod x y a).symm
  have hunit : ∀ a, sc a A.u = (CF).unitVec (unitS pd Rf) a := fun a =>
    plainComp_unit Pl (cutReadingB pd R) (unitS pd Rf) hη a
  have hinj : ∀ a x, sc a x = 0 → x = 0 := fun a x h0 => plainComp_injective Pl (cutReadingB pd R) horth hs a x h0
  have hΦr : ∀ x, ∃ x', cutPhiP pd R Pl o c *ᵥ sc c x = sc c x' := fun x =>
    scP_onto pd R Pl Q₀ U s hPr hs c _ (vacP_range_of pd R Pl Q₀ _
      (SymPlGH.Evaluation.Ordinary.Palette.phiUH_vacuum (PD) o Q₀ hQ) c _ (scP_vac pd R Pl Q₀ U s horth hPr x c))
  set φ' := RegularFibre.coordMap (CF) sc c (hinj c) (cutPhiP pd R Pl o c) hΦr
  have hsc : ∀ x, sc c (φ' x) = cutPhiP pd R Pl o c *ᵥ sc c x :=
    RegularFibre.sc_coordMap (CF) sc c (hinj c) (cutPhiP pd R Pl o c) hΦr
  have hlaw : ∀ x (a : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c *
      (CF).leftMulMat (actLX pd o) (sc a x) c =
        (CF).rightMulMat (actRX pd o) (sc c (φ' x)) a * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    intro x a
    have core := edge_left_genP pd R Pl o _ (cutL_eq .even) _ (cutL_eq (.odd o)) Q₀ hQ (fun a => scZ a x)
      (fun a => scP_vac pd R Pl Q₀ U s horth hPr x a) (fun a e z => scP_pass pd R Pl o U s hg x a e z) a c
    have hR := RegularFibre.rightMulMat_congr (FZ) (cutToZ pd (actRX pd o)) _ (cutFZ_actRX pd R Pl o Rf)
      (sc c (φ' x)) a
    have hLm := RegularFibre.leftMulMat_congr (FZ) (cutToZ pd (actLX pd o)) _ (cutFZ_actLX pd R Pl o Rf) (sc a x) c
    rw [cutFibre_rightMulMat_eqP, cutFibre_leftMulMat_eqP, hR, hLm, cutFZ_edge_scale pd R Pl o Rf h, hsc]
    erw [Matrix.smul_mul, core]
    exact (Matrix.mul_smul _ _ _).symm
  have hparMap : ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : Lab),
      (CF).map f a b * SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl X a b) =
        SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl Y a b) * (CF).map f a b := by
    intro X Y f a b
    simp only [gradingOp_parZ, Matrix.mul_one, Matrix.one_mul]
  have hparJ : ∀ (X Y : Word (PLetter Lf.period)) (a c b : Lab) (x : (CF).Idx X a b → ℂ) (y : (CF).Idx Y b c → ℂ)
      (s t : ℂ), SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl X a b) *ᵥ x = s • x →
        SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl Y b c) *ᵥ y = t • y →
        SymPlGH.Algebra.Super.gradingOp (parZ pd R Pl (.tensor X Y) a c) *ᵥ
            ((CF).J X Y a c *ᵥ relTensorVec b x y) = (s * t) • ((CF).J X Y a c *ᵥ relTensorVec b x y) := by
    intro X Y a c b x y s t hx hy
    simp only [gradingOp_parZ, Matrix.one_mulVec] at hx hy ⊢
    conv_lhs => rw [hx, hy]
    rw [RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  have hlaw' : ∀ x (a : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c *
      (CF).leftMulMat (actLX pd o) (sc a x) c =
        (CF).rightMulMat (actRX pd o) (sc c (φ' x)) a * RegularFibre.gradPow (CF) (Y := .letter (cutL (.odd o)))
          (parZ pd R Pl) false a c * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c := by
    intro x a
    simp only [RegularFibre.gradPow, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one]
    exact hlaw x a
  have hfaith := faithR_plain pd hRP R Pl o
  have hanti : ∀ x y, φ' (A.mul x y) = A.mul (φ' y) (φ' x) := fun x y => by
    refine RegularFibre.sc_inj (CF) sc c (hinj c) ?_
    rw [hsc, hmul c (φ' y) (φ' x), hsc, hsc]
    have e := RegularFibre.edge_anti' (CF) (mulS pd Rf) (cutRPX pd o) (actLX pd o) hL.1
      (actRX pd o) hRl.1 (parZ pd R Pl) hparMap hparJ
      (fun a c => (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c) (fun _ _ => κ) (fun _ _ => hκ)
      (fun a c => (hE a c).1) hfaith c (fun a => sc a x) (fun a => sc a y)
      (fun a => sc a (A.mul x y)) false false (cutPhiP pd R Pl o c *ᵥ sc c x) (cutPhiP pd R Pl o c *ᵥ sc c y)
      (cutPhiP pd R Pl o c *ᵥ sc c (A.mul x y)) (fun a => hmul a x y)
      (fun a => by rw [← hsc]; exact hlaw' x a) (fun a => by rw [← hsc]; exact hlaw' y a)
      (fun a => by rw [← hsc]; exact hlaw' _ a)
      (by simp only [gradingOp_parZ, Matrix.one_mulVec, Bool.false_eq_true,
        ↓reduceIte])
    rw [e]
    exact one_smul ℂ _
  refine ⟨φ', hlaw, fun x => by rw [hγ, Matrix.one_mulVec, Matrix.one_mulVec], hanti, ?_, hsc⟩
  refine RegularFibre.sc_inj (CF) sc c (hinj c) ?_
  rw [hsc, hunit]
  refine RegularFibre.edge_unit' (CF) (unitS pd Rf) (cutRPX pd o) (actLX pd o) hL.2.1
    (actRX pd o) hRl.2.1 (fun a c => (CF).map (edgeLetter (pd := pd) Tu Rf o h) a c)
    (fun _ _ => κ) (fun _ _ => hκ) (fun a c => (hE a c).1) (fun a c => (hE a c).2.1) (fun a c => (hE a c).2.2)
    hfaith c _ fun a => ?_
  have e := hlaw A.u a
  rw [hsc, hunit, hunit] at e
  exact e

include hPr in
theorem vacP_off (a b : Lab) (hab : a ≠ b) : (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a b = 0 :=
  map_off_zero Pl (RZ) _ hPr hab

include horth hPr hs in
theorem vacP_range (a : Lab) (v : (FZ).Idx (.letter qStrandL) a a → ℂ) :
    ∃ x, (FZ).map (strandZ pd _ (cutL_eq .even) Q₀) a a *ᵥ v = scZ a x :=
  scP_onto pd R Pl Q₀ U s hPr hs a _ (by
    rw [Matrix.mulVec_mulVec, map_idem_of_points Pl (RZ) _ horth hPr a a])

include hγ in
/-- **The passage of the strand through itself on the components**, with the sign of the exchange of two odd
elements (trivial at the trivial parity). -/
theorem passA_plain
    (hgA : ∀ i, (RZ).PointPasses (U i) ((RZ).G (crossAZ pd _ (cutL_eq .even))))
    (a : Lab) (x y : Fin A.N → ℂ) (bx by' : Bool) (hx : A.γ *ᵥ x = (if bx then -x else x))
    (hy : A.γ *ᵥ y = (if by' then -y else y)) :
    (FZ).map (crossAZ pd _ (cutL_eq .even)) a a *ᵥ ((FZ).J (.letter qStrandL) (.letter qStrandL) a a *ᵥ
        relTensorVec a (scZ a x) (scZ a y)) =
      (if bx && by' then -1 else 1 : ℂ) • ((FZ).J (.letter qStrandL) (.letter qStrandL) a a *ᵥ
        relTensorVec a (scZ a y) (scZ a x)) := by
  by_cases hb : (bx && by') = true
  · have hx0 := odd_zero_of_trivial hγ hx ((Bool.and_eq_true _ _).mp hb).1
    subst hx0
    simp only [map_zero, RegularFermionFibre.relTensorVec_zero_left, RegularFermionFibre.relTensorVec_zero_right,
      Matrix.mulVec_zero, smul_zero]
  · rw [if_neg hb, one_smul]
    exact map_J_plainComp Pl (RZ) _ hgA x a a (scZ a y)

include Pl h horth hPr hprod hη hs hγ hg hRP hQ in
/-- **`1 ⊗ φ` in the calculus, in the plain case**: the map `Ψ` of the strand keeps the range of the vacuum, carries
the unit to the unit, and `Ψ ∇ = ∇ (Ψ ⊗ Ψ) P_{𝒜₀𝒜₀}` on `𝒜₀ ⊗ 𝒜₀`. -/
theorem edge_calculus_plain
    (hgA : ∀ i, (RZ).PointPasses (U i) ((RZ).G (crossAZ pd _ (cutL_eq .even)))) :
    EdgeCalculus pd Rf o Q₀ := by
  have hmul : ∀ a x y, sc a (A.mul x y) = (CF).leftMul (mulS pd Rf) (sc a x) a (sc a y) := fun a x y =>
    (leftMul_plainComp Pl (cutReadingB pd R) (mulS pd Rf) hprod x y a).symm
  have hunit : ∀ a, sc a A.u = (CF).unitVec (unitS pd Rf) a := fun a =>
    plainComp_unit Pl (cutReadingB pd R) (unitS pd Rf) hη a
  have coords := fun a => edge_exists_plain pd hRP R Pl o Rf h Q₀ hQ U s horth hPr hprod hη hs hγ hg a
  refine ⟨SymPlGH.Evaluation.Ordinary.Palette.psiH_vacuum (PD) o Q₀ hQ, ?_, ?_⟩
  · refine SymPlGH.Paper.EdgeCalculus.unit_of_coords (FZ) _ _ fun a => ?_
    obtain ⟨φ, -, -, -, hu, hsc⟩ := coords a
    have e := hsc A.u
    rw [hu, hunit a] at e
    exact e.symm
  · refine SymPlGH.Paper.EdgeCalculus.mul_of_coords (FZ) (cutToZ pd (mulS pd Rf)) _ _ _ scZ
      (fun a b hab => vacP_off pd R Pl Q₀ U hPr a b hab) (fun a v => vacP_range pd R Pl Q₀ U s horth hPr hs a v)
      (fun a x y bx by' hx hy => passA_plain pd R Pl U s hγ hgA a x y bx by' hx hy)
      (fun a x y bx by' hx hy => ?_)
    obtain ⟨φ, -, -, hrev, -, hsc⟩ := coords a
    have key : cutPsiP pd R Pl o a *ᵥ (CF).leftMul (mulS pd Rf) (sc a x) a (sc a y) =
        (CF).leftMul (mulS pd Rf) (cutPsiP pd R Pl o a *ᵥ sc a y) a (cutPsiP pd R Pl o a *ᵥ sc a x) := by
      rw [← hmul, ← hsc, ← hsc, ← hsc, ← hmul, hrev x y]
    have hs' := signed_anti_of_trivial hγ φ hrev
    by_cases hb : (bx && by') = true
    · have hx0 := odd_zero_of_trivial hγ hx ((Bool.and_eq_true _ _).mp hb).1
      subst hx0
      simp only [map_zero, RegularFibre.leftMul, RegularFermionFibre.relTensorVec_zero_left,
        RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero, smul_zero]
    · rw [if_neg hb, one_smul]
      have e1 := cutFibre_leftMul_eqP pd R Pl (mulS pd Rf) (sc a x) (sc a y)
      have e2 := cutFibre_leftMul_eqP pd R Pl (mulS pd Rf) (cutPsiP pd R Pl o a *ᵥ sc a y)
        (cutPsiP pd R Pl o a *ᵥ sc a x)
      rw [e1, e2] at key
      exact key

include Pl h horth hPr hprod hη hs hγ hg hRP hQ in
/-- **`1 ⊗ φ'` in the calculus, in the plain case**: the same for the map `Φ` of the strand. -/
theorem edge_mirror_calculus_plain
    (hgA : ∀ i, (RZ).PointPasses (U i) ((RZ).G (crossAZ pd _ (cutL_eq .even)))) :
    EdgeMirrorCalculus pd Rf o Q₀ := by
  have hmul : ∀ a x y, sc a (A.mul x y) = (CF).leftMul (mulS pd Rf) (sc a x) a (sc a y) := fun a x y =>
    (leftMul_plainComp Pl (cutReadingB pd R) (mulS pd Rf) hprod x y a).symm
  have hunit : ∀ a, sc a A.u = (CF).unitVec (unitS pd Rf) a := fun a =>
    plainComp_unit Pl (cutReadingB pd R) (unitS pd Rf) hη a
  have coords := fun a => edge_mirror_exists_plain pd hRP R Pl o Rf h Q₀ hQ U s horth hPr hprod hη hs hγ hg a
  refine ⟨SymPlGH.Evaluation.Ordinary.Palette.phiUH_vacuum (PD) o Q₀ hQ, ?_, ?_⟩
  · refine SymPlGH.Paper.EdgeCalculus.unit_of_coords (FZ) _ _ fun a => ?_
    obtain ⟨φ, -, -, -, hu, hsc⟩ := coords a
    have e := hsc A.u
    rw [hu, hunit a] at e
    exact e.symm
  · refine SymPlGH.Paper.EdgeCalculus.mul_of_coords (FZ) (cutToZ pd (mulS pd Rf)) _ _ _ scZ
      (fun a b hab => vacP_off pd R Pl Q₀ U hPr a b hab) (fun a v => vacP_range pd R Pl Q₀ U s horth hPr hs a v)
      (fun a x y bx by' hx hy => passA_plain pd R Pl U s hγ hgA a x y bx by' hx hy)
      (fun a x y bx by' hx hy => ?_)
    obtain ⟨φ, -, -, hrev, -, hsc⟩ := coords a
    have key : cutPhiP pd R Pl o a *ᵥ (CF).leftMul (mulS pd Rf) (sc a x) a (sc a y) =
        (CF).leftMul (mulS pd Rf) (cutPhiP pd R Pl o a *ᵥ sc a y) a (cutPhiP pd R Pl o a *ᵥ sc a x) := by
      rw [← hmul, ← hsc, ← hsc, ← hsc, ← hmul, hrev x y]
    by_cases hb : (bx && by') = true
    · have hx0 := odd_zero_of_trivial hγ hx ((Bool.and_eq_true _ _).mp hb).1
      subst hx0
      simp only [map_zero, RegularFibre.leftMul, RegularFermionFibre.relTensorVec_zero_left,
        RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero, smul_zero]
    · rw [if_neg hb, one_smul]
      have e1 := cutFibre_leftMul_eqP pd R Pl (mulS pd Rf) (sc a x) (sc a y)
      have e2 := cutFibre_leftMul_eqP pd R Pl (mulS pd Rf) (cutPhiP pd R Pl o a *ᵥ sc a y)
        (cutPhiP pd R Pl o a *ᵥ sc a x)
      rw [e1, e2] at key
      exact key

include hg in
/-- **The right action in the coordinates** (Lemma 17.20, plain case): the right action of `x` on the odd letter, the
passage of `x` from the left of the odd letter to its right followed by the action, is in the coordinates the right
multiplication by `x`. -/
theorem rightAction_coords_plain (x : Fin A.N → ℂ) (a e : Lab)
    (z : (CF).Idx (.letter (cutL (.odd o))) a e → ℂ) :
    (CF).map (actRX pd o) a e *ᵥ
        ((FZ).map (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a e *ᵥ
          ((CF).J (.letter qStrandL) (.letter (cutL (.odd o))) a e *ᵥ relTensorVec a (sc a x) z)) =
      (CF).rightMulMat (actRX pd o) (sc e x) a *ᵥ z := by
  rw [cutFibre_J_eqP]
  erw [scP_pass pd R Pl o U s hg x a e z]
  rw [RegularFibre.rightMulMat_mulVec]
  unfold RegularFibre.rightMul
  rw [cutFibre_J_eqP]
  rfl

/-- **Lemma 17.20 in the plain case at a label `y` and an odd letter `o`**: the maps `φ` and `φ'` of the coordinate
algebra `A` (the edge, preceded by the right action of `x`, is the edge followed by the left action of `φ(x)`; the edge,
preceded by the left action of `x`, is the edge followed by the right action of `φ'(x)`; both preserve the trivial
parity, reverse products and carry `1` to `1`; read in the coordinates from `Ψ` and `Φ`), with, for every summand `k`
with unit `η_k`, `x ↦ η_k φ(x)` an isomorphism from exactly one summand onto `k` reversing products and zero on the
other summands, likewise for `φ'`; `1 ⊗ φ` and `1 ⊗ φ'` in the calculus; and the right action in the coordinates. -/
abbrev EdgePlainAt (Zb : A.EvenBlocks) (y : Lab) : Prop :=
  (∃ φ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (e : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) y e * (CF).rightMulMat (actRX pd o) (sc e x) y =
        (CF).leftMulMat (actLX pd o) (sc y (φ x)) e * (CF).map (edgeLetter (pd := pd) Tu Rf o h) y e) ∧
      (∀ x, φ (A.γ *ᵥ x) = A.γ *ᵥ φ x) ∧ (∀ x x', φ (A.mul x x') = A.mul (φ x') (φ x)) ∧ φ A.u = A.u ∧
      (∀ x, sc y (φ x) = cutPsiP pd R Pl o y *ᵥ sc y x) ∧ SymPlGH.Paper.Section17.SummandsReceive Zb φ) ∧
    (∃ φ' : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ),
      (∀ x (a : Lab), (CF).map (edgeLetter (pd := pd) Tu Rf o h) a y * (CF).leftMulMat (actLX pd o) (sc a x) y =
        (CF).rightMulMat (actRX pd o) (sc y (φ' x)) a * (CF).map (edgeLetter (pd := pd) Tu Rf o h) a y) ∧
      (∀ x, φ' (A.γ *ᵥ x) = A.γ *ᵥ φ' x) ∧ (∀ x x', φ' (A.mul x x') = A.mul (φ' x') (φ' x)) ∧ φ' A.u = A.u ∧
      (∀ x, sc y (φ' x) = cutPhiP pd R Pl o y *ᵥ sc y x) ∧ SymPlGH.Paper.Section17.SummandsReceive Zb φ') ∧
    EdgeCalculus pd Rf o Q₀ ∧ EdgeMirrorCalculus pd Rf o Q₀ ∧
    (∀ x (a e : Lab) (z : (CF).Idx (.letter (cutL (.odd o))) a e → ℂ),
      (CF).map (actRX pd o) a e *ᵥ
          ((FZ).map (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o))) a e *ᵥ
            ((CF).J (.letter qStrandL) (.letter (cutL (.odd o))) a e *ᵥ relTensorVec a (sc a x) z)) =
        (CF).rightMulMat (actRX pd o) (sc e x) a *ᵥ z)

include horth hPr hprod hη hs hγ hg hRP hQ in
/-- **Lemma 17.20 in the plain case.** At the cut over any pointed labels, for orthonormal points `U` of the strand
resolving its vacuum `Q₀`, with the coordinate algebra `A` (trivial parity, special, its summands of one size `K`),
passing the crossing with the odd letter and the passage of the strand through itself literally: at every label `y`
the conclusions of `EdgePlainAt`. -/
theorem edge_plain (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Zb.k l = K)
    (hgA : ∀ i, (RZ).PointPasses (U i) ((RZ).G (crossAZ pd _ (cutL_eq .even)))) (y : Lab) :
    EdgePlainAt pd R Pl o Rf h Q₀ U s Zb y := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := edge_exists_plain pd hRP R Pl o Rf h Q₀ hQ U s horth hPr hprod hη hs hγ hg y
  obtain ⟨φ', g1, g2, g3, g4, g5⟩ := edge_mirror_exists_plain pd hRP R Pl o Rf h Q₀ hQ U s horth hPr hprod hη hs hγ
    hg y
  exact ⟨⟨φ, h1, h2, h3, h4, h5, SymPlGH.Paper.Section17.summands_receive Zb hK φ h2
      (signed_anti_of_trivial hγ φ h3) h4⟩,
    ⟨φ', g1, g2, g3, g4, g5, SymPlGH.Paper.Section17.summands_receive Zb hK φ' g2
      (signed_anti_of_trivial hγ φ' g3) g4⟩,
    edge_calculus_plain pd hRP R Pl o Rf h Q₀ hQ U s horth hPr hprod hη hs hγ hg hgA,
    edge_mirror_calculus_plain pd hRP R Pl o Rf h Q₀ hQ U s horth hPr hprod hη hs hγ hg hgA,
    fun x a e z => rightAction_coords_plain pd R Pl o U s hg x a e z⟩

end Points

end SymPlGH.Paper.PlainCut
