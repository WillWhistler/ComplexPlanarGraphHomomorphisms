module

public import SymPlGH.Paper.EdgeMirrorCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperGlue

/-!
# The edge with the two sides exchanged, in the coordinates of super points

The second half of Lemma 17.20 at the fermionic cut, with the algebra `A₀` read through super points
of the strand at the cut (`CutSuperPoints`): the coordinate superalgebra of the points, and the
component maps of its coordinate vectors (`superCompLin`). The coordinate premises of
`edge_mirror_exists` are those of the points: the component maps carry the parity, the product and
the unit, are injective, and map onto the range of the vacuum; and the components of homogeneous
coordinate vectors pass the crossing with the odd letter with their parities, when the even points
pass it literally and the odd points with the half-braiding of the fermion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EdgeMirrorCut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀

set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀

include hRP in
/-- **Lemma 17.20, second half, in the coordinates of super points of the strand at the cut.** Let
`Sp` be super points of the strand at the cut resolving the range of the vacuum `Q₀`, with the
coordinate superalgebra `A` and the component maps `sc`; let the even points pass the crossing with
the odd letter literally and the odd points with the half-braiding of the fermion. Then at every
label `c` there is a linear map `φ'` of `A` to itself such that the edge, preceded by the left action
of a homogeneous `x`, is the right action of `φ'(x)` (after the parity of the odd letter to the power
`|x|`) followed by the edge; `φ'` preserves the parities, `φ'(x y) = (-1)^(|x||y|) φ'(y) φ'(x)` for
homogeneous `x`, `y`, and `φ'(1) = 1`. -/
theorem edge_mirror_superPoints {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (o : Bool)
    (h : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : SymPlGH.Evaluation.Ordinary.Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (Sp : CutSuperPoints pd R ε Q₀) (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ i, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G
        (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ j, (SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((SymPlGH.Evaluation.Ordinary.Palette.stateZReading pd.Z R).G
        (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (c : J₀) :
    ∃ φ' : (Fin (CutSuperPoints.coordAlgebra Q₀ Sp).N → ℂ) →ₗ[ℂ] (Fin (CutSuperPoints.coordAlgebra Q₀ Sp).N → ℂ),
      (∀ x (b : Bool), (CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x = (if b then -x else x) → ∀ a : J₀,
        (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c *
            (cutFibreF pd R Mv).leftMulMat (actLX pd o)
              ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V
                (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s a x) c =
          (cutFibreF pd R Mv).rightMulMat (actRX pd o)
              ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V
                (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s c (φ' x)) a *
            (cutFibreF pd R Mv).gradPow (Y := .letter (cutL (.odd o))) (cutFermionFibre pd R Mv).pairPar b a c *
            (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o h) a c) ∧
      (∀ x, φ' ((CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x) = (CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ φ' x) ∧
      (∀ x y (bx by' : Bool), (CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ x = (if bx then -x else x) →
        (CutSuperPoints.coordAlgebra Q₀ Sp).γ *ᵥ y = (if by' then -y else y) →
        φ' ((CutSuperPoints.coordAlgebra Q₀ Sp).mul x y) =
          (if bx && by' then -1 else 1 : ℂ) • (CutSuperPoints.coordAlgebra Q₀ Sp).mul (φ' y) (φ' x)) ∧
      φ' (CutSuperPoints.coordAlgebra Q₀ Sp).u = (CutSuperPoints.coordAlgebra Q₀ Sp).u := by
  have hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]; exact trivial
  have ePM := cutPointMul_eq (pd := pd) (R := R) Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)
  have hγ := Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn
  have hη' : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G
      (cutUnitG pd Tu Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf)) = ∑ k, Sp.e (.inl k) • Sp.U k := by
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr (cutSigIn_root Tu Rf) (cutSigOut_root Tu Rf), Iso.inv_hom_id_assoc]
    exact Sp.points.unit
  refine edge_mirror_exists pd hRP R Mv Rf o h Q₀ hQ
    ((cutReadingB pd R).superCompLin Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s)
    (fun a x y => ((cutReadingB pd R).leftMul_superComp Mv (B.leftFermion Mv)
      (cutMulG pd Tu Rf hc (cutSigIn_copy Tu Rf) (cutSigOut_copy Tu Rf)) Sp.U Sp.V
      (fun i j => by rw [ePM]; exact Sp.points.ee i j) (fun i j => by rw [ePM]; exact Sp.points.eo i j)
      (fun i j => by rw [ePM]; exact Sp.points.oe i j) (fun i j => by rw [ePM]; exact Sp.points.oo i j)
      Sp.points.coeff_shape (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
      (Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn) x y a).symm)
    (fun a => (cutReadingB pd R).superComp_unit Mv (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.hs _ hη' Sp.points.unit_odd (Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn) a)
    (fun a x => (cutReadingB pd R).superComp_gradingOp Mv (B.leftFermion Mv) Sp.U Sp.V
      (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hγ x a)
    (fun a v hv => superComp_onto_vacRange (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s
      Sp.hs Q₀ Sp.points.total.symm a v hv)
    (fun a x h0 => (cutReadingB pd R).superComp_eq_zero Mv (B.leftFermion Mv) (CutSuperPoints.coordEquiv Q₀ Sp)
      Sp.s Sp.points.orthU Sp.points.orthV Sp.hs x a h0)
    (fun x a => cutSuperComp_vac (B.leftFermion Mv) Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s Q₀
      (Sp.points.U_comp_proj h₁f) (CutSuperPoints.V_comp_strand Q₀ Sp h₁f) x a)
    (fun x b hb => ?_) c
  cases b
  · exact cutPassesX_superComp_even pd R Mv o B hg hq (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hγ (by simpa using hb)
  · exact cutPassesX_superComp_odd pd R Mv o B hg hq (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s hγ (by simpa using hb)

end SymPlGH.Paper.EdgeMirrorCut
