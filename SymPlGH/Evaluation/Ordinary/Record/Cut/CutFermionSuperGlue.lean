module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerFamilySuper
public import SymPlGH.Evaluation.Symmetric.SuperPointsCoordAlgebra
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The odd central involution and the spanning family of the strand from super points at the fermionic cut

Lemmas 17.8, 17.16, 17.19 and 17.20; Lemma 17.27 (type Q).

Super points of the strand at the cut (`CutSuperPoints`) are orthonormal even and odd points of the strand resolving
the range of the vacuum and carrying its product `mulCut` and unit `unitCut` in coordinates `M`, `e` (`SuperPoints`),
whose rescaled coordinates `s M`, `s⁻¹ e` form a special dagger Frobenius matrix algebra with a unit of squared norm
the dimension. Their coordinate superalgebra (`SuperPoints.coordAlgebra`) supplies every coordinate premise of the odd
central involution `superComp c` of an odd central self-adjoint involution `c` (`CutFieldsFP.hqueerCore_of_superPoints`)
and of the homogeneous spanning family of the strand (`StrandSpanFamily.ofSuperPoints`): the structure constants and
the unit of the points, the parity of the coordinates, the resolution of the range of the vacuum, read as the trivial
grade (`CutFieldsFP.read_eq_gradeOf_one_of_pin`), and the points lying in it, the odd points because the unit has no
arrow to the fermion.
-/

@[expose] public section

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
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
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

variable (pd R ε) in
/-- **Super points of the strand at the fermionic cut** (Section 17): orthonormal even points `U` and odd
points `V` of the strand resolving the range of the vacuum, with the product and the unit of the strand in coordinates
`M`, `e`, whose rescaled coordinates `s M`, `s⁻¹ e` (`s ≠ 0`) form a special dagger Frobenius matrix algebra with a
unit of squared norm the dimension. -/
structure CutSuperPoints
    (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even))
      (.letter (some CompiledLetter.even))) where
  /-- The number of even points. -/
  m : ℕ
  /-- The number of odd points. -/
  m' : ℕ
  /-- The even points. -/
  U : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ (cutReadingB pd R).w (.letter qStrandL))
  /-- The odd points. -/
  V : Fin m' → (fo ⟶ (cutReadingB pd R).w (.letter qStrandL))
  /-- The structure constants of the points. -/
  M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ
  /-- The unit coordinates of the points. -/
  e : Fin m ⊕ Fin m' → ℂ
  points : SuperPoints (DaggerKaroubi.monoidalDagger d) ε (strandConj pd R (R.G Q₀)) U V (mulCut pd R) (unitCut pd R)
    M e
  /-- The dimension of the coordinates. -/
  n : ℕ
  /-- The numbering of the points. -/
  eqv : Fin m ⊕ Fin m' ≃ Fin n
  /-- The scale of the coordinates. -/
  s : ℂ
  hs : s ≠ 0
  laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1
  hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n

variable (F : CutFieldsFP pd R Mv O)
  (Q₀ : (statePalette (PD) (PW)).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) (Sp : CutSuperPoints pd R ε Q₀)
  (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)

/-- **The coordinate superalgebra of the super points at the cut.** -/
abbrev CutSuperPoints.coordAlgebra : FinSuperStarAlgebra :=
  Sp.points.coordAlgebra Sp.eqv Sp.s Sp.laws Sp.hn

/-- **The numbering of the super points by the coordinates of their superalgebra.** -/
abbrev CutSuperPoints.coordEquiv : Fin Sp.m ⊕ Fin Sp.m' ≃ Fin (CutSuperPoints.coordAlgebra Q₀ Sp).N :=
  Sp.points.coordEquiv Sp.eqv Sp.s Sp.laws Sp.hn

include h₁f in
/-- **The odd points lie in the range of the vacuum**: the fermion has no arrow to the unit. -/
theorem CutSuperPoints.V_comp_strand (j : Fin Sp.m') : Sp.V j ≫ strandConj pd R (R.G Q₀) = Sp.V j :=
  Sp.points.V_comp_proj (fun g => by
    rw [← (DaggerKaroubi.monoidalDagger d).adjoint_adjoint g, h₁f ((DaggerKaroubi.monoidalDagger d).adjoint g),
      map_zero]) j

include hQ h₁f in
/-- **The resolution of the range of the vacuum by the super points, in the trivial tag grade.** -/
theorem CutFieldsFP.superPoints_grade {D : ℕ}
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀) :
    (∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (Sp.U i) ≫ Sp.U i +
      ∑ j, (DaggerKaroubi.monoidalDagger d).adjoint (Sp.V j) ≫ Sp.V j = strandConj pd R (gradeOf F.gt F.tagTr₀ 1)) ∧
    (∀ i, Sp.U i ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = Sp.U i) ∧
    (∀ j, Sp.V j ≫ strandConj pd R (gradeOf F.gt F.tagTr₀ 1) = Sp.V j) := by
  rw [← F.read_eq_gradeOf_one_of_pin Q₀ hQ O₀ hvac hcg hgt htr]
  exact ⟨Sp.points.total.symm, Sp.points.U_comp_proj h₁f, CutSuperPoints.V_comp_strand Q₀ Sp h₁f⟩

set_option hygiene false in
local notation "Ac" => CutSuperPoints.coordAlgebra Q₀ Sp

set_option hygiene false in
local notation "uS" => (cutReadingB pd R).superComp Mv Lc Sp.U Sp.V (CutSuperPoints.coordEquiv Q₀ Sp) Sp.s

include hQ h₁f in
/-- **The odd central involution of the records at the fermionic cut from super points** (Lemma 17.27 type Q;
Lemmas 17.16, 17.19 and 17.20): at multiplicity two, an odd central self-adjoint involution `c` of the
coordinate superalgebra of the points, whose component passes the crossings, gives the odd central involution in the
form of the core, when the points commute with the pinned readers of the odd letters, the vacuum map reads as the
trivial grade reader at scaled pins, the actions of the strand are faithful and the images of a homogeneous family
span the range of the vacuum. -/
theorem CutFieldsFP.hqueerCore_of_superPoints (Lc : LeftFermion Mv)
    (hEL : ∀ o v i, (cutReadingB pd R).pointLMul (actLX pd o) (Sp.U i) ≫ kX[o, v] =
      kX[o, v] ≫ (cutReadingB pd R).pointLMul (actLX pd o) (Sp.U i))
    (hWL : ∀ o v j, (fo ◁ kX[o, v]) ≫ (Sp.V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫
        (cutReadingB pd R).G (actLX pd o) =
      (Sp.V j ▷ wX[o]) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actLX pd o) ≫ kX[o, v])
    (hER : ∀ o v i, (cutReadingB pd R).pointRMul (actRX pd o) (Sp.U i) ≫ kX[o, v] =
      kX[o, v] ≫ (cutReadingB pd R).pointRMul (actRX pd o) (Sp.U i))
    (hWR : ∀ o v j, (kX[o, v] ▷ fo) ≫ (wX[o] ◁ Sp.V j) ≫ ((cutReadingB pd R).e _ _).inv ≫
        (cutReadingB pd R).G (actRX pd o) =
      (wX[o] ◁ Sp.V j) ≫ ((cutReadingB pd R).e _ _).inv ≫ (cutReadingB pd R).G (actRX pd o) ≫ kX[o, v])
    (hc : F.μ = 2 → ∃ c : Fin (Ac).N → ℂ, (Ac).γ *ᵥ c = -c ∧ (Ac).Central c ∧ (Ac).mul c c = (Ac).u ∧
      (Ac).sstar c = c)
    {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {t : Fin D} (hvac : R.e₀.inv ≫ R.G (Palette.stateCodeVacuum (PD) (PW)) = O₀.pt t) {cg : ℂ} (hcg : cg ≠ 0)
    (hgt : F.gt F.t₀ = cg • statePinA (PD) (PW) R O₀ t) (htr : ∀ t', F.tagTr₀ t' = 1 → t' = F.t₀)
    (hpass : ∀ c : Fin (Ac).N → ℂ, (Ac).γ *ᵥ c = -c → ∀ o, CutPassesX pd R Mv o 1 (uS c))
    (SF : StrandSpanFamily pd R Mv Q₀)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    F.μ = 2 → ∃ u : ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ, F.QueerBlock u ∧ F.QueerLine ∧
      ∃ v v' : Bool → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a a → ℂ,
        CutQEdgeLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar u v v' ∧
          ∀ o, CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v o) ∧
            CutQEdgeVecLaws pd Tu (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar (TfF) (cutGrOfF F.gtag)
              (v' o) := by
  intro hμ
  obtain ⟨c, hcodd, hcc, hc2, hcs⟩ := hc hμ
  obtain ⟨hsum, hU, hV⟩ := F.superPoints_grade Q₀ hQ Sp h₁f O₀ hvac hcg hgt htr
  exact CutFieldsFP.hqueerCore_of_superComp (F := F) (Lc := Lc) (hu := Sp.points.orthU) (hw := Sp.points.orthV)
    (eqv := CutSuperPoints.coordEquiv Q₀ Sp) (s := Sp.s) (hee := Sp.points.ee) (heo := Sp.points.eo)
    (hoe := Sp.points.oe) (hoo := Sp.points.oo) (hshape := Sp.points.coeff_shape)
    (hmulA := Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn)
    (hγ := Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn) (hEL := hEL) (hWL := hWL) (hER := hER) (hWR := hWR)
    (hs0 := Sp.hs) (hη := Sp.points.unit) (he := Sp.points.unit_odd)
    (hue := Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn) (hsum := hsum) (hU := hU) (hV := hV)
    (hcodd := hcodd) (hcc := hcc) (hc2 := hc2) (hcs := hcs) (Q₀ := Q₀) (hQ := hQ) (O₀ := O₀) (hvac := hvac)
    (hcg := hcg) (hgt := hgt) (htr := htr) (hpass := hpass c hcodd) (SF := SF) (hfaithL := hfaithL)
    (hfaithR := hfaithR)

include F hQ h₁f in
/-- **The homogeneous spanning family of the strand from super points** (Lemmas 17.16, 17.19, 17.20 and 17.27): the
components of the coordinate basis vectors of the coordinate superalgebra of the
points, with the components of its block units, when its blocks have one dimension, the even points pass the
crossings literally and the odd points with the half-braiding of `B`, the edges are
unitary up to nonzero scalars and the actions of the strand on the odd letters are faithful. -/
def StrandSpanFamily.ofSuperPoints {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (h : ∀ o, RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (B : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (Z : (CutSuperPoints.coordAlgebra Q₀ Sp).EvenBlocks) (hk : ∀ l l', Z.k l = Z.k l')
    (hg : ∀ o i, (Palette.stateZReading pd.Z R).PointPasses (Sp.U i)
      ((Palette.stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ o j, (Palette.stateZReading pd.Z R).OddPointPasses B.toHalfBraiding (Sp.V j)
      ((Palette.stateZReading pd.Z R).G (crossZ pd o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    {κ : Bool → ℂ} (hκ : ∀ o, κ o ≠ 0)
    (hEE : ∀ o a c, ((cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c)ᴴ *
      (cutFibreF pd R Mv).map (edgeLetter (pd := pd) Tu Rf o (h o)) a c =
        κ o • (cutFibreF pd R Mv).map (cutRPX pd o) a c)
    (hfaithR : ∀ o c (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) c c → ℂ),
      (∀ a, (cutFibreF pd R Mv).rightMulMat (actRX pd o) w a * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0)
    (hfaithL : ∀ o a (w : (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ),
      (∀ c, (cutFibreF pd R Mv).leftMulMat (actLX pd o) w c * (cutFibreF pd R Mv).map (cutRPX pd o) a c = 0) →
        w = 0) :
    StrandSpanFamily pd R Mv Q₀ :=
  StrandSpanFamily.ofSuperComp (F := F) (Rf := Rf) (h := h) (Q₀ := Q₀) (hQ := hQ) (B := B) (hu := Sp.points.orthU)
    (hw := Sp.points.orthV) (eqv := CutSuperPoints.coordEquiv Q₀ Sp) (s := Sp.s) (hs0 := Sp.hs)
    (hγ := Sp.points.coordAlgebra_γ Sp.eqv Sp.s Sp.laws Sp.hn) (hsum := Sp.points.total.symm)
    (hU := Sp.points.U_comp_proj h₁f) (hV := CutSuperPoints.V_comp_strand Q₀ Sp h₁f)
    (hee := Sp.points.ee) (heo := Sp.points.eo) (hoe := Sp.points.oe) (hoo := Sp.points.oo)
    (hshape := Sp.points.coeff_shape) (hmulA := Sp.points.coordAlgebra_mul Sp.eqv Sp.s Sp.laws Sp.hn)
    (hη := Sp.points.unit) (he := Sp.points.unit_odd) (hue := Sp.points.coordAlgebra_u Sp.eqv Sp.s Sp.laws Sp.hn)
    (Z := Z) (hk := hk) (hg := hg) (hq := hq) (hκ := hκ) (hEE := hEE) (hfaithR := hfaithR) (hfaithL := hfaithL)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
