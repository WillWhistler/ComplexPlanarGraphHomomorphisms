module

public import SymPlGH.Paper.Section17StepsUnitsQueer
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQueerAtCut

/-!
# Matrix-unit vectors of the two halves of the Clifford summands at the fermionic cut, with the chart (type Q)

`exists_cutVecUnits_superAt_two` with the chart of the centre projection, the even matrix units of the blocks as states
and the remaining data produced (`exists_cutVecUnits_queer`).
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
  (Palette.readBNorm cg cbS) (Palette.readXNorm c a cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹
set_option hygiene false in
local notation "RQX[" o "]" =>
  (⟨(pdS (cutScaleOf sT sF)).RQ (compiledLetterIdx Lf.period (.odd o)), (pdS (cutScaleOf sT sF)).RQ_memB _⟩ :
    (cutPalB (pdS (cutScaleOf sT sF))).homSpan _ _)

set_option maxHeartbeats 8000000 in
/-- **Matrix-unit vectors of the two halves of the Clifford summands at the fermionic cut, type Q, at a chart.** -/
theorem exists_cutVecUnits_queer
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
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hDk : Dk = 2 * B ^ 2)
    (hpu : PointsPass R Ue)
    (cg : ℂ)
    (hcg : cg ≠ 0)
    (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    {mulIdx : Fin D → Fin D → Fin D}
    (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    {t₀ : Fin D}
    (hl : ∀ w, mulIdx t₀ w = w)
    (hr : ∀ w, mulIdx w t₀ = w)
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) Ue (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    (hunit₀ : unitReadA _ _ R ≫ (cg • statePinA _ _ R O₀ t₀) = unitReadA _ _ R)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g)
    (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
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
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
          (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ}
    (hc : c ≠ 0)
    (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx)
    {a : ℂ}
    (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _)
    (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₀)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter
    Lf.period)),
      a ≫ R.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK Ue)
    (cCounit : ℂ)
    (hcCopy : (cCS * cCS)⁻¹ ∈ algNum)
    (hcA : Palette.readBNorm cg cbS ∈ algNum)
    (hcX : Palette.readXNorm c a cbS ∈ algNum)
    (hcV : (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
    (hgrP : Pl.PairGradeSupport gr gtr)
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
          (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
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
  have hD : Dk ≠ 0 := by
    have := NeZero.ne B
    rw [hDk]
    positivity
  have hk2 : ∀ l, Zb.k l = 2 * B ^ 2 := fun l => (hk l).trans hDk
  obtain ⟨hidem, Z, hZproj, hZalg⟩ := Palette.SuperPoints.exists_zChart_of_read R hP eqv hs laws hn h₁f hε hvpin hc₀
    hX hscale Zb hk hD
  have hPZ := Palette.SuperPoints.statePZ_eq_superCentre_of_read R hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale Zb hk
  have hgt : cg • statePinA _ _ R O₀ t₀ = Pr := hQ₀.symm.trans hPr
  have hU : ∀ i, Ue i ≫ Pr = Ue i := fun i => hP.U_comp_proj h₁f i
  have hmulA := fun x y k => hP.coordAlgebra_mul eqv s laws hn x y k
  have hγ := fun x k => hP.coordAlgebra_γ eqv s laws hn x k
  have hu := fun k => hP.coordAlgebra_u eqv s laws hn (.inl k)
  have hst := fun x a => hP.coordAlgebra_sstar eqv s laws hn x a
  obtain ⟨cc, hfu, hblk, Du, hcc⟩ := Palette.exists_queerStateUnits (htot := hP.total) (h₁f := h₁f)
    (horthU := hP.orthU) (hee := hP.ee) (hη := hP.unit) (hmulA := hmulA) (hγ := hγ) (hu := hu) (hst := hst)
    (horthG := HF.orth) (hadj := HF.adj) (htotG := HF.total) (hmul := hgm) (hl := hl) (hr := hr) (hunit := hunit₀)
    (hgt := hgt) (hU := hU) Ec s hs Zb (NeZero.pos B) hk2
  have hfixL := fun l => Palette.superBlockState_starState (htot := hP.total) (h₁f := h₁f) (horthU := hP.orthU)
    (hee := hP.ee) (hη := hP.unit) (hmulA := hmulA) (hγ := hγ) (hu := hu) (hst := hst) (horthG := HF.orth)
    (hadj := HF.adj) (htotG := HF.total) (hmul := hgm) (hl := hl) (hunit := hunit₀) (hgt := hgt) (hU := hU)
    Ec s hs Zb l
  have hfixR := fun l => Palette.superBlockState_starStateR (htot := hP.total) (h₁f := h₁f) (horthU := hP.orthU)
    (hee := hP.ee) (hη := hP.unit) (hγ := hγ) (hst := hst) (horthG := HF.orth) (hadj := HF.adj)
    (htotG := HF.total) (hmul := hgm) (hr := hr) (hunit := hunit₀) (hgt := hgt) (hU := hU) Ec s hs Zb l
  let e₁ := Equiv.ofBijective gtr hgtr
  have hinvl : ∀ t, mulIdx (e₁.symm (gtr t)⁻¹) t = t₀ := fun t => hgtr.1 (by
    rw [htm, ht₀, show gtr (e₁.symm (gtr t)⁻¹) = (gtr t)⁻¹ from e₁.apply_symm_apply _, inv_mul_cancel])
  have hinvr : ∀ t, mulIdx t (e₁.symm (gtr t)⁻¹) = t₀ := fun t => hgtr.1 (by
    rw [htm, ht₀, show gtr (e₁.symm (gtr t)⁻¹) = (gtr t)⁻¹ from e₁.apply_symm_apply _, mul_inv_cancel])
  have huniq : ∀ h t, mulIdx h t = t₀ → h = e₁.symm (gtr t)⁻¹ := fun h t hh => hgtr.1 (by
    rw [show gtr (e₁.symm (gtr t)⁻¹) = (gtr t)⁻¹ from e₁.apply_symm_apply _, eq_inv_iff_mul_eq_one, ← htm, hh, ht₀])
  have hcorner := fun w a c pq => cutCorner_strandSpans R (Bf.leftFermion Mv) hP.total h₁f hP.orthU hP.ee hP.eo
    hP.oe hP.unit Ec hs hmulA hγ hst O₀ cg HF hgm hl hr hunit₀ hinvl hinvr huniq hgt hU Du (μ := 2) (Or.inr rfl)
    (fun h2 => absurd h2 (by norm_num)) cc hcc w a c pq
  exact ⟨Z, hZalg, hZproj, exists_cutVecUnits_superAt_two R Mv Z hZalg hZproj O₀ Q₀ hQ hPr hP eqv hs laws hn hm0 h₁f hε h1
    hvpin hc₀ hX hscale Zb hk hDk hfixL hfixR hPZ hpu cg hcg HF hgm hl hr hP0 hcomm hassoc hcancel gtr hgtr htm ht₀ hA
    hpassA hc hadd ha hpin htotal hvac hQ₀ hgr hadj hidem hKK hlet hcopy cc hfu hblk hvp cCounit hcCopy hcA hcX hcV
    hgrS hgrP hcorner (hOps Z hZalg hZproj) x₀ Y yL hqw (hdepR Z hZalg hZproj) (hwtR Z hZalg hZproj) Rf h hxp hEL hER
    hcent hWL hWR hcentW Bf (hg Z hZalg hZproj) (hq Z hZalg hZproj) hκ (hEE Z hZalg hZproj) (hfaithL Z hZalg hZproj)
    (hfaithR Z hZalg hZproj)⟩

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
