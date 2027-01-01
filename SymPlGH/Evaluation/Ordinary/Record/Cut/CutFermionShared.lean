module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionAtCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The data of the records assembly at the fermionic cut shared by the two types of graded blocks

See Lemmas 17.27, 17.19 and 17.16.
The premises of the inputs at the fermionic cut that do not depend on the type of the graded blocks, at super points of
the read strand, the grade pins of the palette and the record constants (`FermionCutShared`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart statePalette PointsOrth GradeFactorsA GradedMulR statePinA
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA Notation.Tu

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.Ec Notation.zpS Notation.cbS_cCS_etc Notation.pdS_2 Notation.RQX_2

set_option maxHeartbeats 1700000 in
/-- **The data of the records assembly at the fermionic cut shared by the two types of graded
blocks** (Lemmas 17.27, 17.19 and 17.16): at super points of the read strand whose coordinate superalgebra has blocks of
one dimension `Dk`, at the grade pins `cg • pin` and the constant `c`: the vacuum range, the passages of the points,
the standard read cup, the grade supports, the literal code maps and the loop data at every chart of the record code
letter at the centre projection, the record field with the laws of the edges, and the commutations of the pinned
readers. -/
structure FermionCutShared
    {D : ℕ}
    [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
          (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA}
    {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)}
    {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
    {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
          M eu)
    {n : ℕ}
    (eqv : Fin m ⊕ Fin m' ≃ Fin n)
    {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    {Dk : ℕ}
    (cg : ℂ)
    {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D}
    {c : ℂ}
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 where
  Q₀ : (statePalette (PD) (PW)).homSpan αA αA
  hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac
  hPr : R.G Q₀ = Pr
  hm0 : m ≠ 0
  hpu : PointsPass R Ue
  hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) Ue (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R)
  Gl : Type
  [instGl1 : CommGroup Gl]
  [instGl2 : Fintype Gl]
  [instGl3 : DecidableEq Gl]
  [instGl4 : MulAction Gl J₀]
  gtr : Fin D → Gl
  hgtr : Function.Bijective gtr
  htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t
  ht₀ : gtr t₀ = 1
  hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀
  hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA,
    a ≫ R.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK Ue
  cCounit : ℂ
  hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr
  hOps : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
          (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
          (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj),
          OpsLiteral ((Palette.recordZReading Z R).openedCodeFibre Pl
            (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
            (barePlain ((Palette.recordZReading Z R).regularFibre Pl)))
          (Palette.recordZCodeOps _ _ Z (cCS * cCS)⁻¹ cCounit)
  x₀ : J₀
  Y : Type
  yL : J₀ → Y
  qw : ℂ
  hqw : qw ≠ 0
  hdepR : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
          (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
          (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj)
          (n : ℕ) (N : Mat (cutPalB (pdS (cutScaleOf sT sF))).dim (kWord (ι := CompiledLetter Lf.period) n) .empty)
          (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) N)
          (hN : N ∈ (cutPalB (pdS (cutScaleOf sT sF))).homSpan (kWord (ι := CompiledLetter Lf.period) n) .empty)
          (w : PIdx (D * (Zb.r * Zb.r)) (kWord (ι := CompiledLetter Lf.period) n)),
          ∃ g : Y → ℂ, ∀ b : J₀ × Bool,
            rval (cutCodeFibreR (pdS (cutScaleOf sT sF)) R Pl
              (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)) b N hN w = g (yL b.1)
  hwtR : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ (sT sF : ℂ) (g : Y → ℂ), ∑ b : J₀ × Bool,
            loopWeight (cutPlainR (pdS (cutScaleOf sT sF)) R Pl).fibre (pdS (cutScaleOf sT sF)).ω
              (pdS (cutScaleOf sT sF)).ω_memB (x₀, false) b * g (yL b.1) =
          qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1))
  extra : Finset ℂ
  Rf : PhysRecordField P (physCover Tu extra)
  h : ∀ o, RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o)))
  hxp : ∀ (o : Bool) i, R.PointPasses (Ue i)
          (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o))))
  hEL : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (Ue i) =
          Palette.leftActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k
  hER : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (Ue i) =
          Palette.splitActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k
  hcent : ∀ j i, Palette.prodStates _ _ R (superBlockState Zb Ec Ue s j) (Ue i) =
          Palette.prodStates _ _ R (Ue i) (superBlockState Zb Ec Ue s j)
  hWL : ∀ o k j, (fo ◁ R.pinned O₀ (Palette.stateReadX _ _ o) k) ≫ Palette.leftActXW _ _ R o (Vo j) =
          Palette.leftActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k
  hWR : ∀ o k j, (R.pinned O₀ (Palette.stateReadX _ _ o) k ▷ fo) ≫ Palette.splitActXW _ _ R o (Vo j) =
          Palette.splitActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k
  hcentW : ∀ i j, Palette.prodWS _ _ R (Vo j) (superBlockState Zb Ec Ue s i) =
          Palette.prodSW _ _ R (superBlockState Zb Ec Ue s i) (Vo j)
  hg : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o i, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).PointPasses
          (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
          ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
            (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o))))
  hq : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o j, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).OddPointPasses Bf.toHalfBraiding
          (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
          ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
            (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o))))
  κ : Bool → ℂ
  hκ : ∀ o, κ o ≠ 0
  hEE : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o a y,
          ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map
            (edgeLetter (pd := pdS (cutScaleOf sT sF)) Tu Rf o (h o)) a y)ᴴ *
            (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map
              (edgeLetter (pd := pdS (cutScaleOf sT sF)) Tu Rf o (h o)) a y =
              κ o • (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) a y
  hfaithL : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o a (w : (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) a a → ℂ),
          (∀ y, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).leftMulMat (actLX (pdS (cutScaleOf sT sF)) o) w y *
            (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) a y = 0) → w = 0
  hfaithR : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o y (w : (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) y y → ℂ),
          (∀ a, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).rightMulMat (actRX (pdS (cutScaleOf sT sF)) o) w a *
            (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) a y = 0) → w = 0

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
