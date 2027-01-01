module

public import SymPlGH.Paper.Section17StepsUnitsQueerChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerPins

/-!
# Matrix-unit vectors of the two halves of the Clifford summands at the fermionic cut, from the shared data (type Q)

`exists_cutVecUnits_queer` with the grade pins (`exists_cutVecUnits_queer_pins`) and with the data not depending on
the type of the blocks gathered as `FermionCutShared` (`exists_cutVecUnits_queer_shared`).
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
open SymPlGH.Algebra.Super (sgn gradingOp)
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

set_option hygiene false in
local notation "PD" => physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "PW" => physWords Lf hdiag scale frt hr₀ hrh₀ hW₀
set_option hygiene false in
local notation "dK" => DaggerKaroubi.monoidalDagger d
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter Lf.period))
set_option hygiene false in
local notation "Tu" => PhysTagsC.unit Lf hdiag scale frt hr₀ hrh₀ hW₀

attribute [local instance] CutFieldsFP.gG CutFieldsFP.fG CutFieldsFP.dG CutFieldsFP.aG CutFieldsFP.nμ

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "Ec" => SuperPoints.coordEquiv hP eqv s laws hn
set_option hygiene false in
local notation "zpS" => fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb Ec l) Dk
set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdS" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹
set_option hygiene false in
local notation "RQX[" o "]" =>
  (⟨(pdS (cutScaleOf sT sF)).RQ (compiledLetterIdx Lf.period (.odd o)), (pdS (cutScaleOf sT sF)).RQ_memB _⟩ :
    (cutPalB (pdS (cutScaleOf sT sF))).homSpan _ _)

set_option hygiene false in
local notation "pdQ" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹

set_option maxHeartbeats 8000000 in
/-- **Matrix-unit vectors of the two halves of the Clifford summands at the fermionic cut, type Q, with the grade pins.** -/
theorem exists_cutVecUnits_queer_pins
    {D : ℕ}
    [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
          (R.w (Word.letter (none : PLetter Lf.period))) D)
    (Q₀ : (statePalette (PD) (PW)).homSpan αA αA)
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
    {Pr : R.w αA ⟶ R.w αA}
    (hPr : R.G Q₀ = Pr)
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
    (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (hm0 : m ≠ 0)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hε : (DaggerKaroubi.monoidalDagger d).adjoint ε.hom = ε.inv)
    (h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) ≠ 0)
    {c₀ : ℂ}
    (hvpin : R.diag (Palette.recordGenMapX (PD) (PW) 0) Palette.vacPinDiag =
          c₀ • superProj (DaggerKaroubi.monoidalDagger d) Ue Vo)
    (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips Ue Vo (Palette.strandCrossRead R))
    (hscale : Palette.pzScale (PD) * c₀ ^ 20 = s * star s)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    {B : ℕ}
    [NeZero B]
    {Dk : ℕ}
    (hk : ∀ l, Zb.k l = Dk)
    (hDk : Dk = 2 * B ^ 2)
    (hpu : PointsPass R Ue)
    (cg : ℂ)
    (hcg : cg ≠ 0)
    {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D}
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) Ue (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    {Gl : Type}
    [CommGroup Gl]
    [Fintype Gl]
    [DecidableEq Gl]
    [MulAction Gl J₀]
    (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr)
    (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t)
    (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
          (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    {c : ℂ}
    (hc : c ≠ 0)
    (pins : FermionCutPins R O₀ cg c mulIdx t₀)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter
    Lf.period)),
      a ≫ R.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK Ue)
    (cCounit : ℂ)
    (hcga : cg ∈ algNum) (hca : c ∈ algNum) (hsa : s ∈ algNum)
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
    (hOps : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
          (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
          (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj),
          OpsLiteral ((Palette.recordZReading Z R).openedCodeFibre Pl
            (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
            (barePlain ((Palette.recordZReading Z R).regularFibre Pl)))
          (Palette.recordZCodeOps _ _ Z (cCS * cCS)⁻¹ cCounit))
    (x₀ : J₀)
    (Y : Type)
    (yL : J₀ → Y)
    {qw : ℂ}
    (hqw : qw ≠ 0)
    (hdepR : ∀ (Z : ZChart (PD) (PW))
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
              (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)) b N hN w = g (yL b.1))
    (hwtR : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ (sT sF : ℂ) (g : Y → ℂ), ∑ b : J₀ × Bool,
            loopWeight (cutPlainR (pdS (cutScaleOf sT sF)) R Pl).fibre (pdS (cutScaleOf sT sF)).ω
              (pdS (cutScaleOf sT sF)).ω_memB (x₀, false) b * g (yL b.1) =
          qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1)))
    {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra))
    (h : ∀ o, RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))))
    (hxp : ∀ (o : Bool) i, R.PointPasses (Ue i)
          (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hEL : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (Ue i) =
          Palette.leftActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (Ue i) =
          Palette.splitActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i, Palette.prodStates _ _ R (superBlockState Zb Ec Ue s j) (Ue i) =
          Palette.prodStates _ _ R (Ue i) (superBlockState Zb Ec Ue s j))
    (hWL : ∀ o k j, (fo ◁ R.pinned O₀ (Palette.stateReadX _ _ o) k) ≫ Palette.leftActXW _ _ R o (Vo j) =
          Palette.leftActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hWR : ∀ o k j, (R.pinned O₀ (Palette.stateReadX _ _ o) k ▷ fo) ≫ Palette.splitActXW _ _ R o (Vo j) =
          Palette.splitActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcentW : ∀ i j, Palette.prodWS _ _ R (Vo j) (superBlockState Zb Ec Ue s i) =
          Palette.prodSW _ _ R (superBlockState Zb Ec Ue s i) (Vo j))
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o i, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).PointPasses
          (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
          ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
            (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o j, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).OddPointPasses Bf.toHalfBraiding
          (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
          ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
            (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    {κ : Bool → ℂ}
    (hκ : ∀ o, κ o ≠ 0)
    (hEE : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r u, IsAlgebraic ℚ (Z.iso r u))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o u v,
          ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map
            (edgeLetter (pd := pdS (cutScaleOf sT sF)) Tu Rf o (h o)) u v)ᴴ *
            (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map
              (edgeLetter (pd := pdS (cutScaleOf sT sF)) Tu Rf o (h o)) u v =
              κ o • (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) u v)
    (hfaithL : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r u, IsAlgebraic ℚ (Z.iso r u))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o u (w : (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) u u → ℂ),
          (∀ v, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).leftMulMat (actLX (pdS (cutScaleOf sT sF)) o) w v *
            (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) u v = 0) → w = 0)
    (hfaithR : ∀ (Z : ZChart (PD) (PW))
          (hZalg : ∀ r u, IsAlgebraic ℚ (Z.iso r u))
          (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
          ∀ sT sF : ℂ, ∀ o v (w : (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) v v → ℂ),
          (∀ u, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).rightMulMat (actRX (pdS (cutScaleOf sT sF)) o) w u *
            (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) u v = 0) → w = 0) :
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) ,
    ∃ u : Fin (Zb.r * 2) → Fin B → Fin B → Fin (hP.coordAlgebra eqv s laws hn).N → ℂ,
      StarMatrixUnits (hP.coordAlgebra eqv s laws hn) u ∧
      (∀ l (j : Fin 2) p q, (hP.coordAlgebra eqv s laws hn).γ *ᵥ u (finProdFinEquiv (l, j)) p q =
        u (finProdFinEquiv (l, j + 1)) p q) ∧
      (∀ l, ∑ p, u (finProdFinEquiv (l, 0)) p p + ∑ p, u (finProdFinEquiv (l, 1)) p p = Zb.z l) ∧
      ∃ sT sF : ℂ,
      RegularFibre.VecUnits ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdS (cutScaleOf sT sF))))
        ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdS (cutScaleOf sT sF))) (unitF (pdS (cutScaleOf sT sF))))
        ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdS (cutScaleOf sT sF))))
        (fun i p q b => (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) ∧
      (∀ l (j : Fin 2) p q b, gradingOp ((cutFermionFibre (pdS (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (finProdFinEquiv (l, j)) p q) b =
        (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (finProdFinEquiv (l, j + 1)) p q) b) ∧
      ∀ b, Function.Injective ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).unitChart
          (fun i p q b => (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) b) ∧
        ∀ v, (cutFermionFibre (pdS (cutScaleOf sT sF)) R Mv).liftPair (fun faceL faceR => (cutReadingB (pdS (cutScaleOf sT sF)) R).fibreMor Pl
            (strandConj (pdS (cutScaleOf sT sF)) R (cg • statePinA _ _ R O₀ t₀)) faceL faceR) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).unitChart
          (fun i p q b => (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) b X = v := by
  have hgr : ∀ g g', (cg • statePinA _ _ R O₀ g) ≫ (cg • statePinA _ _ R O₀ g') =
      if g = g' then cg • statePinA _ _ R O₀ g else 0 := fun g g' => by
    by_cases hgg : g = g'
    · subst hgg
      rw [ite_eq_left rfl]
      exact pins.factors.idem g
    · rw [ite_eq_right hgg]
      exact pins.factors.orth g g' hgg
  have hcon := Palette.superNorms_mem_algNum hcga hca (inv_mem hcga) hsa Dk Zb.r
  exact exists_cutVecUnits_queer R Mv (a := cg⁻¹) (gr := fun g => cg • statePinA _ _ R O₀ g) O₀ Q₀ hQ hPr hP eqv
    hs laws hn hm0 h₁f hε h1 hvpin hc₀ hX hscale Zb hk hDk hpu cg hcg pins.factors pins.graded pins.one_left
    pins.one_right hP0 pins.unit pins.comm pins.assoc pins.cancel gtr hgtr htm ht₀ hA (pins.letter .even) hc pins.add
    (inv_ne_zero hcg) (FermionCutPins.pinned O₀ hcg) pins.factors.total pins.vacuum hQ₀ hgr pins.factors.adj pins.code
    pins.letter pins.copy hvp cCounit hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2 hgrS hgrS hOps x₀ Y yL hqw hdepR hwtR Rf h
    hxp hEL hER hcent hWL hWR hcentW Bf hg hq hκ hEE hfaithL hfaithR


set_option maxHeartbeats 8000000 in
/-- **Matrix-unit vectors of the two halves of the Clifford summands at the fermionic cut, type Q, from the shared data.** -/
theorem exists_cutVecUnits_queer_shared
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
    (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hε : (DaggerKaroubi.monoidalDagger d).adjoint ε.hom = ε.inv)
    (h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) ≠ 0)
    {c₀ : ℂ}
    (hvpin : R.diag (Palette.recordGenMapX (PD) (PW) 0) Palette.vacPinDiag =
          c₀ • superProj (DaggerKaroubi.monoidalDagger d) Ue Vo)
    (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips Ue Vo (Palette.strandCrossRead R))
    (hscale : Palette.pzScale (PD) * c₀ ^ 20 = s * star s)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    {B : ℕ}
    [NeZero B]
    {Dk : ℕ}
    (hk : ∀ l, Zb.k l = Dk)
    (hDk : Dk = 2 * B ^ 2)
    (cg : ℂ)
    (hcg : cg ≠ 0)
    {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D}
    {c : ℂ}
    (hc : c ≠ 0)
    (pins : FermionCutPins R O₀ cg c mulIdx t₀)
    (hcga : cg ∈ algNum)
    (hca : c ∈ algNum)
    (hsa : s ∈ algNum)
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀)
      (c := c)) :
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) ,
    ∃ u : Fin (Zb.r * 2) → Fin B → Fin B → Fin (hP.coordAlgebra eqv s laws hn).N → ℂ,
      StarMatrixUnits (hP.coordAlgebra eqv s laws hn) u ∧
      (∀ l (j : Fin 2) p q, (hP.coordAlgebra eqv s laws hn).γ *ᵥ u (finProdFinEquiv (l, j)) p q =
        u (finProdFinEquiv (l, j + 1)) p q) ∧
      (∀ l, ∑ p, u (finProdFinEquiv (l, 0)) p p + ∑ p, u (finProdFinEquiv (l, 1)) p p = Zb.z l) ∧
      ∃ sT sF : ℂ,
      RegularFibre.VecUnits ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdQ (cutScaleOf sT sF))))
        ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdQ (cutScaleOf sT sF))) (unitF (pdQ (cutScaleOf sT sF))))
        ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdQ (cutScaleOf sT sF))))
        (fun i p q b => (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) ∧
      (∀ l (j : Fin 2) p q b, gradingOp ((cutFermionFibre (pdQ (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (finProdFinEquiv (l, j)) p q) b =
        (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (finProdFinEquiv (l, j + 1)) p q) b) ∧
      ∀ b, Function.Injective ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart
          (fun i p q b => (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) b) ∧
        ∀ v, (cutFermionFibre (pdQ (cutScaleOf sT sF)) R Mv).liftPair (fun faceL faceR => (cutReadingB (pdQ (cutScaleOf sT sF)) R).fibreMor Pl
            (strandConj (pdQ (cutScaleOf sT sF)) R (cg • statePinA _ _ R O₀ t₀)) faceL faceR) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart
          (fun i p q b => (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) b X = v := by
  letI := sh.instGl1
  letI := sh.instGl2
  letI := sh.instGl3
  letI := sh.instGl4
  exact exists_cutVecUnits_queer_pins R Mv O₀ sh.Q₀ sh.hQ sh.hPr hP eqv hs laws hn sh.hm0 h₁f hε h1 hvpin
    hc₀ hX hscale Zb hk hDk sh.hpu cg hcg sh.hP0 sh.gtr sh.hgtr sh.htm sh.ht₀ sh.hA hc pins sh.hQ₀ sh.hvp sh.cCounit
    hcga hca hsa sh.hgrS sh.hOps sh.x₀ sh.Y sh.yL sh.hqw sh.hdepR sh.hwtR sh.Rf sh.h sh.hxp sh.hEL sh.hER sh.hcent
    sh.hWL sh.hWR sh.hcentW Bf sh.hg sh.hq sh.hκ sh.hEE sh.hfaithL sh.hfaithR


/-- **The shared data of the records at the cut with matrix-unit vectors of the two halves of the Clifford summands**:
the shared data `sh`, and, when the graded blocks have dimension `2 B²`, a chart, the matrix units of the halves and
scales at which their components in the fibre over the pairs are matrix-unit vectors of the algebra of grade zero, the
parity exchanges the halves, and their chart is injective with image the range of the pin of the neutral grade. -/
def UnitsSharedQ {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo
      (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R) M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D} {c : ℂ} (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε) : Type 1 :=
  (sh : FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c)) ×
    PLift (∀ (B : ℕ) [NeZero B], Dk = 2 * B ^ 2 →
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)),
    ∃ u : Fin (Zb.r * 2) → Fin B → Fin B → Fin (hP.coordAlgebra eqv s laws hn).N → ℂ,
      StarMatrixUnits (hP.coordAlgebra eqv s laws hn) u ∧
      (∀ l (j : Fin 2) p q, (hP.coordAlgebra eqv s laws hn).γ *ᵥ u (finProdFinEquiv (l, j)) p q =
        u (finProdFinEquiv (l, j + 1)) p q) ∧
      (∀ l, ∑ p, u (finProdFinEquiv (l, 0)) p p + ∑ p, u (finProdFinEquiv (l, 1)) p p = Zb.z l) ∧
      ∃ sT sF : ℂ,
      RegularFibre.VecUnits ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdQ (cutScaleOf sT sF))))
        ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdQ (cutScaleOf sT sF))) (unitF (pdQ (cutScaleOf sT sF))))
        ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdQ (cutScaleOf sT sF))))
        (fun i p q b => (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) ∧
      (∀ l (j : Fin 2) p q b, gradingOp ((cutFermionFibre (pdQ (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (finProdFinEquiv (l, j)) p q) b =
        (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u (finProdFinEquiv (l, j + 1)) p q) b) ∧
      ∀ b, Function.Injective ((cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart
          (fun i p q b => (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) b) ∧
        ∀ v, (cutFermionFibre (pdQ (cutScaleOf sT sF)) R Mv).liftPair (fun faceL faceR => (cutReadingB (pdQ (cutScaleOf sT sF)) R).fibreMor Pl
            (strandConj (pdQ (cutScaleOf sT sF)) R (cg • statePinA _ _ R O₀ t₀)) faceL faceR) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdQ (cutScaleOf sT sF)) R Mv).unitChart
          (fun i p q b => (cutReadingB (pdQ (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdQ (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (u i p q) b) b X = v)

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
