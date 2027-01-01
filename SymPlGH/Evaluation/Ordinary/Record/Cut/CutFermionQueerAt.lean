module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerN
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerLine
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerX
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd central involution of the records at the fermionic cut

Lemma 17.27 (type Q), Lemma 17.16,
Lemmas 17.7, 17.8, 17.19 and 17.20.

Let orthonormal even and odd points of the strand resolve the unit grade, with the unit of the strand among the even
points, let their products be read by the structure constants of a coordinate superalgebra, and let `c` be an odd
central self-adjoint involution of it. Its component `u = superComp c` is the odd central involution of the records
at multiplicity two (`CutFieldsFP.hqueer_of_superComp`): at every label it is odd, central on the unit grade, squares
to the unit, is fixed by the star of the fibre, lies in the unit grade and slides along the cup of `A`
(`CutFieldsFP.superComp_queerN`); the components of the controlled projectors of `X` commute with its multiplications
on the odd letters and with the grading (`cutSuperComp_hRQu`); and the transport along a line keeps the unit grade
(`CutFieldsFP.hqueer_line`) when the vacuum map reads as the trivial grade reader
(`CutFieldsFP.read_eq_gradeOf_one_of_pin`).

The twists at the edges (Lemmas 17.20 and 17.27) are `i • u` at an odd letter whose edge vanishes and `Ψ(u)`,
`Φ(u)` otherwise. Their laws hold for every family `u` with the laws of an odd central involution in the unit grade
passing the crossings (`CutFieldsFP.hqE_of_laws`); with `u = superComp c` this gives the odd central involution in the
form of the core of the records (`CutFieldsFP.hqueerCore_of_superComp`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter gradeOf RoleParity statePinA)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (gradingOp)
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix Kronecker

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

open scoped Notation.Tu Notation.PD_PW Notation.wA Notation.RQX Notation.kX Notation.wX Notation.TfF

section Readings

/-- **The product of points by the generated product of the strand at the cut is the product of the strand** read
in the range of `A`, at every record field. -/
theorem cutPointMul_eq {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even]) :
    (cutReadingB pd R).pointMul (cutMulG pd Tu Rf hc hw₁ hw₂) = mulCut pd R := by
  show ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G _ = _
  rw [cutMulG_read (pd := pd) (R := R) Rf hc hw₁ hw₂, Iso.inv_hom_id_assoc]

/-- **The generated unit of the strand at the cut reads as the unit of the strand** read in the range of `A`, at
every record field. -/
theorem cutUnitG_read {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]) :
    (cutReadingB pd R).G (cutUnitG pd Tu Rf hr hv₀ hv₁) = (cutReadingB pd R).e₀.hom ≫ unitCut pd R :=
  G_genUnit (cutReadingB pd R) (someL (physLetterT Tu Rf)) _ _ _ hv₀ hv₁
    ⟨gRZ Tu Rf pd.Z ((physRoles Tu Rf).coupon .root) hr, (gRZ_rRealB pd Tu Rf _ hr).mem⟩ (unitCut pd R)
    (cutReadingB_G_root_one pd R Tu Rf hr)

end Readings

section EdgeLaws

/-- **The laws of an odd central involution on the unit grade** at the cut, at every record field and label: odd,
central on the unit grade and squaring to the unit (Lemma 17.27 type Q). -/
def CutQueerUnitLaws (F : CutFieldsFP pd R Mv O)
    (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
  ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]) (a : J₀),
    gradingOp ((cutFermionFibre pd R Mv).pairPar _ a a) *ᵥ u a = -u a ∧
      (∀ v, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ v = v →
        (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) a v =
          (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) v a (u a)) ∧
      (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) a (u a) =
        (cutFibreF pd R Mv).unitVec (cutUnitG pd Tu Rf hr hv₀ hv₁) a

/-- **The laws of the image of an odd central involution under the edge** (Lemma 17.20 and the end of its
proof; Lemma 17.27): for every family `u` with the laws of an odd central involution on the unit grade, in the
range of the vacuum and passing the crossings, `Ψ(u)` is odd, central on the unit grade, of square minus the unit and
of the trivial grade, when the edge is nonzero, the left action of the strand is faithful on the rows of the odd
letter, the images of a homogeneous family in the range of the vacuum span it, and the range of the vacuum is the
unit grade. -/
theorem cutPsi_edgeVecLaws_of (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ) (hu : CutQueerUnitLaws F u)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ u a = u a) (hpass : ∀ o, CutPassesX pd R Mv o 1 u)
    (SF : StrandSpanFamily pd R Mv Q₀) (hV : CutVacUnitGrade F Q₀) (o : Bool)
    (hnz : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
      (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (s : ℂ),
      (∀ a b : J₀, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a b =
        s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b) → s ≠ 0)
    (hfaith : ∀ a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
      (fun a => cutPsiF pd R Mv o a *ᵥ u a) := by
  intro extra Rf hc hr hw₁ hw₂ hv₀ hv₁ a
  have hsp := fun a => hu Rf hc hr hw₁ hw₂ hv₀ hv₁ a
  have hgr : ∀ a, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ (cutPsiF pd R Mv o a *ᵥ u a) =
      cutPsiF pd R Mv o a *ᵥ u a := fun a => by
    rw [hV a]; exact cutPsiF_range pd R Mv o Q₀ hQ a _ (hy a)
  have he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))) := by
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
  obtain ⟨s, hsE⟩ := cutF_edge pd R Mv o Tu Rf he
  have hU := fun a c => cutFC_edge_unit F.hRP o Rf he s (hnz Rf he s hsE) hsE a c
  obtain ⟨hassoc, hηL, hηR, -⟩ := F.hstrand Rf hc hr hw₁ hw₂ hv₀ hv₁
  have hA := F.hactX Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca (cutSigIn_cup Tu Rf o)
    (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr hw₁ hw₂ hv₀ hv₁
  have hL : LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) := by
    rw [actLX_eq_gRZ pd R Tu Rf o hcu hca (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn
      (cutSigOut_cap Tu Rf (!o))]
    exact hA.1
  have hRl : RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) := by
    rw [actRX_eq_gRZ pd R Tu Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o)]
    exact hA.2
  have hparMap : ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : J₀),
      (cutFibreF pd R Mv).map f a b * gradingOp ((cutFermionFibre pd R Mv).pairPar X a b) =
        gradingOp ((cutFermionFibre pd R Mv).pairPar Y a b) * (cutFibreF pd R Mv).map f a b := fun f a b => by
    rw [RegularFermionFibre.gradingOp_pairPar, RegularFermionFibre.gradingOp_pairPar]
    exact (cutFermionFibre pd R Mv).fermionMap_even f a b
  have hparJ : ∀ (X Y : Word (PLetter Lf.period)) (a c b : J₀) (x : (cutFibreF pd R Mv).Idx X a b → ℂ)
      (y : (cutFibreF pd R Mv).Idx Y b c → ℂ) (s t : ℂ),
      gradingOp ((cutFermionFibre pd R Mv).pairPar X a b) *ᵥ x = s • x →
        gradingOp ((cutFermionFibre pd R Mv).pairPar Y b c) *ᵥ y = t • y →
          gradingOp ((cutFermionFibre pd R Mv).pairPar (.tensor X Y) a c) *ᵥ
              ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) =
            (s * t) • ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) :=
    fun X Y a c b x y s t hx hy => by
      rw [RegularFermionFibre.gradingOp_pairPar] at hx hy ⊢
      exact (cutFermionFibre pd R Mv).fermionJ_even X Y a c b x y s t hx hy
  have hκ : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hnz Rf he s hsE)) (hnz Rf he s hsE)
  have hlaw : ∀ a c, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c *
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (u c) a =
        (cutFibreF pd R Mv).leftMulMat (actLX pd o) (cutPsiF pd R Mv o a *ᵥ u a) c *
          gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a c) *
            (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c := fun a c => by
    rw [← cutParPowX_one]
    exact cutFC_edge_right pd R Mv o Tu Rf he Q₀ hQ 1 u hy (hpass o) a c
  have hfam : ∀ k a c, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c *
      (cutFibreF pd R Mv).rightMulMat (actRX pd o) (SF.y k c) a =
        (cutFibreF pd R Mv).leftMulMat (actLX pd o) (cutPsiF pd R Mv o a *ᵥ SF.y k a) c *
          (if SF.b k then gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a c) else 1) *
            (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c := fun k a c => by
    have e := cutFC_edge_right pd R Mv o Tu Rf he Q₀ hQ _ (SF.y k) (SF.vac k) (SF.pass k o) a c
    cases hb : SF.b k <;> simp only [hb] at e ⊢ <;> simpa [cutParPowX] using e
  refine ⟨?_, fun x hx => ?_, ?_, hgr a⟩
  · exact RegularFibre.edgeImage_odd (R := cutFibreF pd R Mv) (Pr := cutRPX pd o) (act := actLX pd o)
      (ν := actRX pd o) (par := (cutFermionFibre pd R Mv).pairPar) (hparMap := hparMap) (hparJ := hparJ)
      (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c) (κ := fun _ _ => star s * s)
      (hκ := fun _ _ => hκ) (hEE := fun a c => (hU a c).1) (hEΓ := fun a c => (hparMap _ a c).symm) (u := u)
      (v := fun a => cutPsiF pd R Mv o a *ᵥ u a) (hu := fun a => (hsp a).1) (hlaw := hlaw) (hfaith := hfaith) a
  · exact RegularFibre.edgeImage_central (R := cutFibreF pd R Mv) (μ := cutMulG pd Tu Rf hc hw₁ hw₂)
      (Pr := cutRPX pd o) (hμ := hassoc) (act := actLX pd o) (hact := hL.1) (ν := actRX pd o) (hν := hRl.1)
      (par := (cutFermionFibre pd R Mv).pairPar) (hparMap := hparMap) (hparJ := hparJ)
      (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c) (κ := fun _ _ => star s * s)
      (hκ := fun _ _ => hκ) (hEE := fun a c => (hU a c).1) (hEΓ := fun a c => (hparMap _ a c).symm) (u := u)
      (v := fun a => cutPsiF pd R Mv o a *ᵥ u a) (hu := fun a => (hsp a).1) (hlaw := hlaw) (hfaith := hfaith)
      (Nu := fun a w => cutVacF pd R Mv Q₀ a *ᵥ w = w)
      (hcenU := fun a w hw => (hsp a).2.1 w (by rw [hV a]; exact hw)) (y := SF.y)
      (z := fun k a => cutPsiF pd R Mv o a *ᵥ SF.y k a) (b := SF.b) (hfam := hfam) (hyp := SF.par)
      (hyN := fun k c => SF.vac k c) a (fun l => SF.zm l a)
      (fun l => SF.zb l a)
      (fun l c x => SF.zactL o l a c x) (fun l c x hx => SF.zcomL o l a c x hx)
      (fun k => cutPsiF_range pd R Mv o Q₀ hQ a _ (SF.vac k a)) (cutPsiF_range pd R Mv o Q₀ hQ a _ (hy a))
      (SF.spanΨ o a) x (by rw [← hV a]; exact hx)
  · exact RegularFibre.edgeImage_sq (R := cutFibreF pd R Mv) (μ := cutMulG pd Tu Rf hc hw₁ hw₂)
      (η := cutUnitG pd Tu Rf hr hv₀ hv₁) (Pr := cutRPX pd o) (hμ := hassoc) (act := actLX pd o) (hact := hL.1)
      (hηP := hL.2.1) (ν := actRX pd o) (hν := hRl.1) (hηPν := hRl.2.1) (par := (cutFermionFibre pd R Mv).pairPar)
      (hparMap := hparMap) (hparJ := hparJ) (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c)
      (κ := fun _ _ => star s * s) (hκ := fun _ _ => hκ) (hEE := fun a c => (hU a c).1)
      (hEΓ := fun a c => (hparMap _ a c).symm) (u := u) (v := fun a => cutPsiF pd R Mv o a *ᵥ u a)
      (hu := fun a => (hsp a).1) (hlaw := hlaw) (hfaith := hfaith) (hPE := fun a c => (hU a c).2.1)
      (hEP := fun a c => (hU a c).2.2) (huu := fun a => (hsp a).2.2) a

/-- **The laws of the image of an odd central involution under the edge on the other side** (Lemma 17.20;
Lemma 17.27): `Φ(u)` is odd, central on the unit grade, of square minus the unit and of the trivial grade, when
the edge is nonzero, the right action of the strand is faithful on the columns of the odd letter, the images of the
family under `Φ` span the range of the vacuum, and this range is the unit grade. -/
theorem cutPhi_edgeVecLaws_of (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ) (hu : CutQueerUnitLaws F u)
    (hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ u a = u a) (hpass : ∀ o, CutPassesX pd R Mv o 1 u)
    (SF : StrandSpanFamily pd R Mv Q₀) (hV : CutVacUnitGrade F Q₀) (o : Bool)
    (hnz : ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
      (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))) (s : ℂ),
      (∀ a b : J₀, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a b =
        s • (fibreZ pd R Mv).map (edgeZ pd o _ (cutL_eq (.odd o))) a b) → s ≠ 0)
    (hfaith : ∀ c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
      (fun a => cutPhiF pd R Mv o a *ᵥ u a) := by
  intro extra Rf hc hr hw₁ hw₂ hv₀ hv₁ a
  have hsp := fun a => hu Rf hc hr hw₁ hw₂ hv₀ hv₁ a
  have hgr : ∀ a, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ (cutPhiF pd R Mv o a *ᵥ u a) =
      cutPhiF pd R Mv o a *ᵥ u a := fun a => by
    rw [hV a]; exact cutPhiF_range pd R Mv o Q₀ hQ a _ (hy a)
  have he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))) := by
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
  obtain ⟨s, hsE⟩ := cutF_edge pd R Mv o Tu Rf he
  have hU := fun a c => cutFC_edge_unit F.hRP o Rf he s (hnz Rf he s hsE) hsE a c
  obtain ⟨hassoc, hηL, hηR, -⟩ := F.hstrand Rf hc hr hw₁ hw₂ hv₀ hv₁
  have hA := F.hactX Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o) hcu hca (cutSigIn_cup Tu Rf o)
    (cutSigOut_cup Tu Rf o) hcapIn (cutSigOut_cap Tu Rf (!o)) hc hr hw₁ hw₂ hv₀ hv₁
  have hL : LeftActLaws pd (actLX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) := by
    rw [actLX_eq_gRZ pd R Tu Rf o hcu hca (cutSigIn_cup Tu Rf o) (cutSigOut_cup Tu Rf o) hcapIn
      (cutSigOut_cap Tu Rf (!o))]
    exact hA.1
  have hRl : RightActLaws pd (actRX pd o) (pd.RP (compiledLetterIdx Lf.period (.odd o)))
      (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) := by
    rw [actRX_eq_gRZ pd R Tu Rf o hs (cutSigIn_split Tu Rf o) (cutSigOut_split Tu Rf o)]
    exact hA.2
  have hparMap : ∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y) (a b : J₀),
      (cutFibreF pd R Mv).map f a b * gradingOp ((cutFermionFibre pd R Mv).pairPar X a b) =
        gradingOp ((cutFermionFibre pd R Mv).pairPar Y a b) * (cutFibreF pd R Mv).map f a b := fun f a b => by
    rw [RegularFermionFibre.gradingOp_pairPar, RegularFermionFibre.gradingOp_pairPar]
    exact (cutFermionFibre pd R Mv).fermionMap_even f a b
  have hparJ : ∀ (X Y : Word (PLetter Lf.period)) (a c b : J₀) (x : (cutFibreF pd R Mv).Idx X a b → ℂ)
      (y : (cutFibreF pd R Mv).Idx Y b c → ℂ) (s t : ℂ),
      gradingOp ((cutFermionFibre pd R Mv).pairPar X a b) *ᵥ x = s • x →
        gradingOp ((cutFermionFibre pd R Mv).pairPar Y b c) *ᵥ y = t • y →
          gradingOp ((cutFermionFibre pd R Mv).pairPar (.tensor X Y) a c) *ᵥ
              ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) =
            (s * t) • ((cutFibreF pd R Mv).J X Y a c *ᵥ relTensorVec b x y) :=
    fun X Y a c b x y s t hx hy => by
      rw [RegularFermionFibre.gradingOp_pairPar] at hx hy ⊢
      exact (cutFermionFibre pd R Mv).fermionJ_even X Y a c b x y s t hx hy
  have hκ : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hnz Rf he s hsE)) (hnz Rf he s hsE)
  have hlaw : ∀ a c, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c *
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (u a) c =
        (cutFibreF pd R Mv).rightMulMat (actRX pd o) (cutPhiF pd R Mv o c *ᵥ u c) a *
          gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a c) *
            (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c := fun a c => by
    rw [← cutParPowX_one]
    exact cutFC_edge_left pd R Mv o Tu Rf he Q₀ hQ 1 u hy (hpass o) a c
  have hfam : ∀ k a c, (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c *
      (cutFibreF pd R Mv).leftMulMat (actLX pd o) (SF.y k a) c =
        (cutFibreF pd R Mv).rightMulMat (actRX pd o) (cutPhiF pd R Mv o c *ᵥ SF.y k c) a *
          (if SF.b k then gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a c) else 1) *
            (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c := fun k a c => by
    have e := cutFC_edge_left pd R Mv o Tu Rf he Q₀ hQ _ (SF.y k) (SF.vac k) (SF.pass k o) a c
    cases hb : SF.b k <;> simp only [hb] at e ⊢ <;> simpa [cutParPowX] using e
  refine ⟨?_, fun x hx => ?_, ?_, hgr a⟩
  · exact RegularFibre.edgeImage'_odd (R := cutFibreF pd R Mv) (Pr := cutRPX pd o) (act := actLX pd o)
      (ν := actRX pd o) (par := (cutFermionFibre pd R Mv).pairPar) (hparMap := hparMap) (hparJ := hparJ)
      (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c) (κ := fun _ _ => star s * s)
      (hκ := fun _ _ => hκ) (hEE := fun a c => (hU a c).1) (hEΓ := fun a c => (hparMap _ a c).symm) (u := u)
      (hu := fun a => (hsp a).1) (v' := fun c => cutPhiF pd R Mv o c *ᵥ u c) (hlaw' := hlaw) (hfaith' := hfaith) a
  · exact RegularFibre.edgeImage'_central (R := cutFibreF pd R Mv) (μ := cutMulG pd Tu Rf hc hw₁ hw₂)
      (Pr := cutRPX pd o) (hμ := hassoc) (act := actLX pd o) (hact := hL.1) (ν := actRX pd o) (hν := hRl.1)
      (par := (cutFermionFibre pd R Mv).pairPar) (hparMap := hparMap) (hparJ := hparJ)
      (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c) (κ := fun _ _ => star s * s)
      (hκ := fun _ _ => hκ) (hEE := fun a c => (hU a c).1) (hEΓ := fun a c => (hparMap _ a c).symm) (u := u)
      (hu := fun a => (hsp a).1) (Nu := fun a w => cutVacF pd R Mv Q₀ a *ᵥ w = w)
      (hcenU := fun a w hw => (hsp a).2.1 w (by rw [hV a]; exact hw)) (v' := fun c => cutPhiF pd R Mv o c *ᵥ u c)
      (hlaw' := hlaw) (hfaith' := hfaith) (y := SF.y) (z := fun k c => cutPhiF pd R Mv o c *ᵥ SF.y k c)
      (b := SF.b) (hfam' := hfam) (hyp := SF.par) (hyN := fun k c => SF.vac k c) a (fun l => SF.zm l a)
      (fun l => SF.zb l a)
      (fun l a' x hx => SF.zactR o l a a' x hx) (fun l a' x hx => SF.zcomR o l a a' x hx)
      (fun k => cutPhiF_range pd R Mv o Q₀ hQ a _ (SF.vac k a)) (cutPhiF_range pd R Mv o Q₀ hQ a _ (hy a))
      (SF.spanΦ o a) x
      (by rw [← hV a]; exact hx)
  · exact RegularFibre.edgeImage'_sq (R := cutFibreF pd R Mv) (μ := cutMulG pd Tu Rf hc hw₁ hw₂)
      (η := cutUnitG pd Tu Rf hr hv₀ hv₁) (Pr := cutRPX pd o) (hμ := hassoc) (act := actLX pd o) (hact := hL.1)
      (hηP := hL.2.1) (ν := actRX pd o) (hν := hRl.1) (hηPν := hRl.2.1) (par := (cutFermionFibre pd R Mv).pairPar)
      (hparMap := hparMap) (hparJ := hparJ) (E := fun a c => (cutFibreF pd R Mv).map (edgeLetter Tu Rf o he) a c)
      (κ := fun _ _ => star s * s) (hκ := fun _ _ => hκ) (hEE := fun a c => (hU a c).1)
      (hEΓ := fun a c => (hparMap _ a c).symm) (u := u) (hu := fun a => (hsp a).1)
      (v' := fun c => cutPhiF pd R Mv o c *ᵥ u c) (hlaw' := hlaw) (hfaith' := hfaith)
      (hPE := fun a c => (hU a c).2.1) (hEP := fun a c => (hU a c).2.2) (huu := fun a => (hsp a).2.2) a

/-- **The edge laws of an odd central involution in the unit grade** (Lemmas 17.20 and 17.27): for
every family `u` with the laws of an odd central involution on the unit grade, of the trivial grade and passing the
crossings, the twists `i • u` at an odd letter whose edge vanishes and `Ψ(u)`, `Φ(u)` otherwise satisfy the edge
laws and the laws of twist vectors, when the range of the vacuum is the unit grade. -/
theorem CutFieldsFP.hqE_of_laws (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ) (hu : CutQueerUnitLaws F u)
    (hgr : ∀ a, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ u a = u a)
    (hpass : ∀ o, CutPassesX pd R Mv o 1 u) (SF : StrandSpanFamily pd R Mv Q₀) (hV : CutVacUnitGrade F Q₀)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
      CutQEdgeLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar u v v' ∧
        ∀ o, CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
            (v o) ∧
          CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
            (v' o) := by
  classical
  have hy : ∀ a, cutVacF pd R Mv Q₀ a *ᵥ u a = u a := fun a => by rw [← hV a]; exact hgr a
  refine ⟨fun o => if CutEdgeZero (pd := pd) (R := R) (Mv := Mv) o then fun a => Complex.I • u a
      else fun a => cutPsiF pd R Mv o a *ᵥ u a,
    fun o => if CutEdgeZero (pd := pd) (R := R) (Mv := Mv) o then fun a => Complex.I • u a
      else fun c => cutPhiF pd R Mv o c *ᵥ u c, ?_, fun o => ?_⟩
  · intro extra Rf o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ a c
    by_cases hz : CutEdgeZero (pd := pd) (R := R) (Mv := Mv) o
    · have e0 : (cutFermionFibre pd R Mv).fermionMap (cutEdgeG pd Tu Rf o he he₁ he₂) a c = 0 := hz Rf he a c
      simp only [hz, ↓reduceIte]
      rw [e0, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
      exact ⟨rfl, rfl⟩
    · simp only [hz, ↓reduceIte]
      exact cutQEdgeLaws_core pd R Mv Tu Q₀ hQ u hy hpass Rf o he he₁ he₂ hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ a c
  · by_cases hz : CutEdgeZero (pd := pd) (R := R) (Mv := Mv) o
    · simp only [hz, ↓reduceIte]
      have hI : CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF)
          (cutGrOfF F.gtag) (fun a => Complex.I • u a) := by
        intro extra Rf hc hr hw₁ hw₂ hv₀ hv₁ a
        obtain ⟨h1, h2, h3⟩ := hu Rf hc hr hw₁ hw₂ hv₀ hv₁ a
        refine ⟨?_, fun x hx => ?_, ?_, ?_⟩
        · rw [Matrix.mulVec_smul, h1, smul_neg]
        · rw [cutLeftMul_smul_left, cutLeftMul_smul_right, h2 x hx]
        · rw [cutLeftMul_smul_left, cutLeftMul_smul_right, h3, smul_smul, Complex.I_mul_I, neg_one_smul]
        · rw [Matrix.mulVec_smul, hgr a]
      exact ⟨hI, hI⟩
    · simp only [hz, ↓reduceIte]
      have hnz := fun {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) he s hs =>
        cutEdge_scalar_ne_zero (pd := pd) (R := R) (Mv := Mv) hz Rf he s hs
      exact ⟨cutPsi_edgeVecLaws_of F Q₀ hQ u hu hy hpass SF hV o hnz (hfaithL o),
        cutPhi_edgeVecLaws_of F Q₀ hQ u hu hy hpass SF hV o hnz (hfaithR o)⟩

end EdgeLaws

section Forms

/-- **The laws of the odd central involution at the cut at every record field** (Lemma 17.27 type Q; Lemma 17.19):
the per-field block of `CutFieldsFP.hqueer` at a family `u`. -/
def CutFieldsFP.QueerBlock (F : CutFieldsFP pd R Mv O)
    (u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ) : Prop :=
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]) (a : J₀),
      gradingOp ((cutFermionFibre pd R Mv).pairPar _ a a) *ᵥ u a = -u a ∧
      (∀ v, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ v = v →
        (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) a v =
          (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) v a (u a)) ∧
      (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) a (u a) =
          (cutFibreF pd R Mv).unitVec (cutUnitG pd Tu Rf hr hv₀ hv₁) a ∧
      (cutFibreF pd R Mv).fibreStar (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) (u a) = u a ∧
      tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ u a = u a ∧
      (∀ m, (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) a m)
          ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) a m) ℂ from
          (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) m) *
              cupKBA (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m =
        cupKBA (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m *
          (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) m a)
              ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) m a) ℂ from
            (cutFibreF pd R Mv).rightMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) (u a) m)ᵀ) ∧
      ∀ (o : Bool) (hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))))
        (hs₁ : cutSigIn Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o)])
        (hs₂ : cutSigOut Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter .even])
        (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
        (hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))))
        (h₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
        (h₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
        (h₃ : cutSigIn Tu Rf (.cap (!o)) = [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)])
        (h₄ : cutSigOut Tu Rf (.cap (!o)) = []) (b : J₀),
        ∀ v : Fin Dp,
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v *
              (cutFibreF pd R Mv).leftMulMat (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (u a) b =
            (cutFibreF pd R Mv).leftMulMat (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (u a) b *
              codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v ∧
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] b a v *
              (cutFibreF pd R Mv).rightMulMat (cutActRXG pd Tu Rf o hs hs₁ hs₂) (u a) b =
            (cutFibreF pd R Mv).rightMulMat (cutActRXG pd Tu Rf o hs hs₁ hs₂) (u a) b *
              codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] b a v ∧
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v *
              gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a b) =
            gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a b) *
              codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v

/-- **The transport along a line keeps the unit grade** (Lemma 17.19): the line conjunct of `CutFieldsFP.hqueer`. -/
def CutFieldsFP.QueerLine (F : CutFieldsFP pd R Mv O) : Prop :=
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
      (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
      (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o))))
      (hf : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ (!o)))))
      (hc₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
      (hc₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
      (he₁ : cutSigIn Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd o)])
      (he₂ : cutSigOut Tu Rf (.exch ℓ o) =
        [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
      (hf₁ : cutSigIn Tu Rf (.exch ℓ (!o)) =
        [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd (!o))])
      (hf₂ : cutSigOut Tu Rf (.exch ℓ (!o)) =
        [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
      (a : J₀) (j : (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a))
      (z : (cutFibreF pd R Mv).Idx (.letter (cutL .even))
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a) → ℂ),
      (cutFibreF pd R Mv).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j
          (tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1
            (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
            (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a) *ᵥ z) =
        tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ
          (cutFibreF pd R Mv).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j z

end Forms

section Line

/-- **The line conjunct of the odd central involution at scaled pins** Lemma 17.8: the transport along a
line carries the reader of the unit grade at the partner label to the reader at the label, when the grade factor of
the unit is a nonzero multiple of the pin of the grade reader at the read vacuum, the unit is the only index of the
trivial grade, and `Q₀` has the host matrix of the vacuum atom. -/
theorem CutFieldsFP.hqueer_line_of_pin (F : CutFieldsFP pd R Mv O)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (ℓ : LineLetter Lf.period) (o : Bool)
      (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
      (he : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ o))))
      (hf : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.exch ℓ (!o)))))
      (hc₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
      (hc₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
      (he₁ : cutSigIn Tu Rf (.exch ℓ o) = [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd o)])
      (he₂ : cutSigOut Tu Rf (.exch ℓ o) =
        [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
      (hf₁ : cutSigIn Tu Rf (.exch ℓ (!o)) =
        [(physRoles Tu Rf).letter (.line ℓ.1 ℓ.2), (physRoles Tu Rf).letter (.odd (!o))])
      (hf₂ : cutSigOut Tu Rf (.exch ℓ (!o)) =
        [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.line ℓ.1 ℓ.2)])
      (a : J₀) (j : (cutFibreF pd R Mv).Idx (.letter (cutL (.line ℓ.1 ℓ.2))) a
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a))
      (z : (cutFibreF pd R Mv).Idx (.letter (cutL .even))
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
        (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a) → ℂ),
      (cutFibreF pd R Mv).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j
          (tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1
            (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
            (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a) *ᵥ z) =
        tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ
          (cutFibreF pd R Mv).lineAlphaF (cutSwapG pd Tu Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂) j z := by
  intro extra Rf ℓ o hcu he hf hc₁ hc₂ he₁ he₂ hf₁ hf₂ a j z
  have hcard := fun b c => RegularFermionFibre.pairLine_card (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) b c
  refine F.hqueer_line Q₀ (F.read_eq_gradeOf_one_of_pin Q₀ hQ O₀ hvac hcg hgt htr) Rf ℓ o hcu he hf hc₁ hc₂ he₁
    he₂ hf₁ hf₂ j (fun j' => ?_) (fun c hc => ?_) z
  · have h1 := hcard a (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
    rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h1
    exact Fintype.card_le_one_iff.mp h1.le j' j
  · have h0 := hcard c (RegularFermionFibre.pairLinePerm (cutFermionFibre pd R Mv) (F.lineR ℓ) (F.hlinesR ℓ) a)
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc ((Equiv.injective _ h).symm))] at h0
    exact Fintype.card_eq_zero_iff.mp h0

end Line

section SuperComp

variable (Lc : LeftFermion Mv) {m m' : ℕ} {U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ wA)}
  {V : Fin m' → (fo ⟶ wA)}
  (hu : ∀ i i', U i' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ (DaggerKaroubi.monoidalDagger d).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ _).inv ≫ (U i ⊗ₘ U j) ≫ mulCut pd R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ fo).inv ≫ (U i ⊗ₘ V j) ≫ mulCut pd R = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ fo).inv ≫ (V i ⊗ₘ U j) ≫ mulCut pd R = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ mulCut pd R = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → GeneratedReading.ptPar a + GeneratedReading.ptPar b = GeneratedReading.ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar k) * x (eqv k))
  (hEL : ∀ o v i, (cutReadingB pd R).pointLMul (actLX pd o) (U i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (U i))
  (hWL : ∀ o v j, (fo ◁ kX[o, v]) ≫ (V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actLX pd o) =
    (V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v])
  (hER : ∀ o v i, (cutReadingB pd R).pointRMul (actRX pd o) (U i) ≫ kX[o, v] =
    kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (U i))
  (hWR : ∀ o v j, (kX[o, v] ▷ fo) ≫ (wX[o] ◁ V j) ≫ ((cutReadingB pd R).e _ _).inv ≫
      (cutReadingB pd R).G (actRX pd o) =
    (wX[o] ◁ V j) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v])

set_option hygiene false in
local notation "uC" => (cutReadingB pd R).superComp Mv Lc U V eqv s c

include hu hw hee heo hoe hoo hshape hmulA hγ hEL hWL hER hWR in
/-- **The laws of the component of an odd central self-adjoint involution of the coordinate superalgebra at every
record field** (Lemma 17.27 type Q; Lemmas 17.16 and 17.19): at every label it is odd, central on the unit
grade, squares to the unit, is fixed by the star, lies in the unit grade and slides along the cup of `A`; and the
components of the controlled projectors of `X` commute with its multiplications on the odd letters and with the
grading. -/
theorem CutFieldsFP.superComp_hqueerBlock (F : CutFieldsFP pd R Mv O) (hs0 : s ≠ 0)
    {e : Fin m ⊕ Fin m' → ℂ} (hη : unitCut pd R = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (gradeOf F.gt F.tagTr₀ 1))
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j)
    {c : Fin A.N → ℂ} (hcodd : A.γ *ᵥ c = -c) (hcc : A.Central c) (hc2 : A.mul c c = A.u) (hcs : A.sstar c = c) :
    ∀ {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hc : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hr : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even]) (a : J₀),
      gradingOp ((cutFermionFibre pd R Mv).pairPar _ a a) *ᵥ uC a = -uC a ∧
      (∀ v, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ v = v →
        (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (uC a) a v =
          (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) v a (uC a)) ∧
      (cutFibreF pd R Mv).leftMul (cutMulG pd Tu Rf hc hw₁ hw₂) (uC a) a (uC a) =
          (cutFibreF pd R Mv).unitVec (cutUnitG pd Tu Rf hr hv₀ hv₁) a ∧
      (cutFibreF pd R Mv).fibreStar (cutMulG pd Tu Rf hc hw₁ hw₂) (cutUnitG pd Tu Rf hr hv₀ hv₁) (uC a) = uC a ∧
      tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ uC a = uC a ∧
      (∀ m, (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) a m)
          ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) a m) ℂ from
          (cutFibreF pd R Mv).leftMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) (uC a) m) *
              cupKBA (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m =
        cupKBA (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) a m *
          (show Matrix ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) m a)
              ((cutFibreF pd R Mv).Idx (.letter (cutA Tu Rf)) m a) ℂ from
            (cutFibreF pd R Mv).rightMulMat (cutMulG pd Tu Rf hc hw₁ hw₂) (uC a) m)ᵀ) ∧
      ∀ (o : Bool) (hs : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.split o))))
        (hs₁ : cutSigIn Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o)])
        (hs₂ : cutSigOut Tu Rf (.split o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter .even])
        (hcu : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cup o))))
        (hca : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.cap (!o)))))
        (h₁ : cutSigIn Tu Rf (.cup o) = [(physRoles Tu Rf).letter .even])
        (h₂ : cutSigOut Tu Rf (.cup o) = [(physRoles Tu Rf).letter (.odd o), (physRoles Tu Rf).letter (.odd (!o))])
        (h₃ : cutSigIn Tu Rf (.cap (!o)) = [(physRoles Tu Rf).letter (.odd (!o)), (physRoles Tu Rf).letter (.odd o)])
        (h₄ : cutSigOut Tu Rf (.cap (!o)) = []) (b : J₀),
        ∀ v : Fin Dp,
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v *
              (cutFibreF pd R Mv).leftMulMat (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (uC a) b =
            (cutFibreF pd R Mv).leftMulMat (cutActLXG pd Tu Rf o hcu hca h₁ h₂ h₃ h₄) (uC a) b *
              codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v ∧
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] b a v *
              (cutFibreF pd R Mv).rightMulMat (cutActRXG pd Tu Rf o hs hs₁ hs₂) (uC a) b =
            (cutFibreF pd R Mv).rightMulMat (cutActRXG pd Tu Rf o hs hs₁ hs₂) (uC a) b *
              codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] b a v ∧
          codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v *
              gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a b) =
            gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL (.odd o))) a b) *
              codeCompOf (cutCodeFibreF pd R Mv O) RQX[o] a b v := by
  intro extra Rf hc hr hw₁ hw₂ hv₀ hv₁ a
  obtain ⟨-, hηL, hηR, hF⟩ := F.hstrand Rf hc hr hw₁ hw₂ hv₀ hv₁
  have ePM := cutPointMul_eq (pd := pd) (R := R) Rf hc hw₁ hw₂
  have hη' : (cutReadingB pd R).e₀.inv ≫ (cutReadingB pd R).G (cutUnitG pd Tu Rf hr hv₀ hv₁) =
      ∑ k, e (.inl k) • U k := by
    rw [cutUnitG_read (pd := pd) (R := R) Rf hr hv₀ hv₁, Iso.inv_hom_id_assoc]
    exact hη
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := CutFieldsFP.superComp_queerN (F := F) (Lc := Lc) (hu := hu) (hw := hw)
    (eqv := eqv) (s := s) (Rf := Rf) (hc := hc) (hw₁ := hw₁) (hw₂ := hw₂) (hee := fun i j => by rw [ePM]; exact hee i j)
    (heo := fun i j => by rw [ePM]; exact heo i j) (hoe := fun i j => by rw [ePM]; exact hoe i j)
    (hoo := fun i j => by rw [ePM]; exact hoo i j) (hshape := hshape) (hmulA := hmulA) (hγ := hγ) (hs := hs0)
    (hr := hr) (hv₀ := hv₀) (hv₁ := hv₁) (hηL := hηL) (hηR := hηR) (hF := hF) (hη := hη') (he := he)
    (hue := hue) (hsum := hsum) (hU := hU) (hV := hV) (hcodd := hcodd) (hcc := hcc) (hc2 := hc2) (hcs := hcs)
    (a := a)
  refine ⟨q1, q2, q3, q4, q5, q6, ?_⟩
  intro o hs hs₁ hs₂ hcu hca h₁ h₂ h₃ h₄ b v
  have hab := cutSuperComp_hRQu pd R Mv O Lc U V hEL hWL hER hWR eqv s Tu Rf c o hcu hca h₁ h₂ h₃ h₄ hs hs₁ hs₂ v a b
  have hba := cutSuperComp_hRQu pd R Mv O Lc U V hEL hWL hER hWR eqv s Tu Rf c o hcu hca h₁ h₂ h₃ h₄ hs hs₁ hs₂ v b a
  exact ⟨hab.1, hba.2.1, hab.2.2⟩

include hu hw hee heo hoe hoo hshape hmulA hγ hEL hWL hER hWR in
/-- **The odd central involution of the records at the fermionic cut in the form of the core** (Lemma 17.27 type Q,
; Lemmas 17.16, 17.19 and 17.20): with `u` the component of an odd central self-adjoint
involution of the coordinate superalgebra, passing the crossings, the laws of `CutFieldsFP.hqueer` hold, and the
twists at the edges satisfy the edge laws and the laws of twist vectors, when the left and right actions of the
strand are faithful and the images of a homogeneous family in the range of the vacuum span it. -/
theorem CutFieldsFP.hqueerCore_of_superComp (F : CutFieldsFP pd R Mv O) (hs0 : s ≠ 0)
    {e : Fin m ⊕ Fin m' → ℂ} (hη : unitCut pd R = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hsum : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (U i) ≫ U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (V j) ≫ V j = strandConj pd R (gradeOf F.gt F.tagTr₀ 1))
    (hU : ∀ i, U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = U i)
    (hV : ∀ j, V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = V j)
    {c : Fin A.N → ℂ} (hcodd : A.γ *ᵥ c = -c) (hcc : A.Central c) (hc2 : A.mul c c = A.u) (hcs : A.sstar c = c)
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀)
    (hpass : ∀ o, CutPassesX pd R Mv o 1 uC) (SF : StrandSpanFamily pd R Mv Q₀)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ, F.QueerBlock u ∧ F.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar u v v' ∧
          ∀ o, CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v o) ∧
            CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v' o) := by
  have hB : F.QueerBlock uC := CutFieldsFP.superComp_hqueerBlock (F := F) (Lc := Lc) (hu := hu) (hw := hw)
    (eqv := eqv) (s := s) (hee := hee) (heo := heo) (hoe := hoe) (hoo := hoo) (hshape := hshape) (hmulA := hmulA)
    (hγ := hγ) (hEL := hEL) (hWL := hWL) (hER := hER) (hWR := hWR) (hs0 := hs0) (hη := hη) (he := he)
    (hue := hue) (hsum := hsum) (hU := hU) (hV := hV) (hcodd := hcodd) (hcc := hcc) (hc2 := hc2) (hcs := hcs)
  have hL : CutQueerUnitLaws F uC := fun Rf hc hr hw₁ hw₂ hv₀ hv₁ a =>
    ⟨(hB Rf hc hr hw₁ hw₂ hv₀ hv₁ a).1, (hB Rf hc hr hw₁ hw₂ hv₀ hv₁ a).2.1, (hB Rf hc hr hw₁ hw₂ hv₀ hv₁ a).2.2.1⟩
  have hgr : ∀ a, tagGradeSum (TfF) (cutGrOfF F.gtag) (cutL .even) 1 a a *ᵥ uC a = uC a := fun a => by
    rw [F.tagGradeSum_one_eq_liftPair]
    exact (cutReadingB pd R).superComp_fix Mv Lc U V eqv s _ hU hV c a
  exact ⟨uC, hB, F.hqueer_line_of_pin Q₀ hQ O₀ hvac hcg hgt htr,
    F.hqE_of_laws Q₀ hQ uC hL hgr hpass SF (F.cutVacUnitGrade_of_pin Q₀ hQ O₀ hvac hcg hgt htr) hfaithL hfaithR⟩

end SuperComp

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
