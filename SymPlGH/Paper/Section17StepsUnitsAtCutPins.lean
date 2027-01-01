module

public import SymPlGH.Paper.Section17StepsUnitsAtCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixPins

/-!
# Matrix-unit vectors of the algebra of grade zero at the fermionic cut, with the grade pins (type M)

`exists_cutVecUnits_superAt_one` with the grade pins and the passages of the opened points of the code given as
`FermionCutPins`, the grade readers the inverse scale times the scaled pins (`exists_cutVecUnits_superAt_one_pins`).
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
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity gradeOf)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra
open SymPlGH.Algebra.Super (sgn gradingOp)
open SymPlGH.CopyPartition (SpecialDaggerFrobeniusMatrix)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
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

/-! ## The inputs at the cut of type M -/

section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "zpS" => fun l : Fin Zb.r => centrePt Ue (evenBlockCoord Zb e l) Dk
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
local notation "fdS" => fun (l : Fin Zb.r) (p q : Fin B) => coordPt Ue (fun n => s * cu l p q (e (.inl n)))

include Mv in
/-- **Matrix-unit vectors of the algebra of grade zero at the fermionic cut, type M, with the grade pins.** -/
theorem exists_cutVecUnits_superAt_one_pins
    (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {D : ℕ} [NeZero D] (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
      (R.w (Word.letter (none : PLetter Lf.period))) D)
    -- the super points of the read strand and their coordinate superalgebra
    (Q₀ : (statePalette (PD) (PW)).homSpan αA αA)
    (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac) {Pr : R.w αA ⟶ R.w αA} (hPr : R.G Q₀ = Pr)
    {m m' : ℕ} {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M eu)
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n) (hm0 : m ≠ 0)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    -- the coordinate superalgebra of the points, its graded blocks of type M and their homogeneous matrix units
    {A : FinSuperStarAlgebra} (e : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hmulA : ∀ x y k, A.mul x y (e k) = ∑ a, ∑ b, s * M a b k * x (e a) * y (e b))
    (hγ : ∀ x k, (A.γ *ᵥ x) (e k) = sgn (GeneratedReading.ptPar k) * x (e k))
    (hue : ∀ k, A.u (e k) = s⁻¹ * eu k) (hsp : A.m * A.mᴴ = 1)
    (hMp : ∀ k a b, s • M (.inl a) (.inl b) (.inl k) = A.m (e (.inl k)) (e (.inl a), e (.inl b)))
    (hev : ∀ k, s⁻¹ • eu (.inl k) = A.u (e (.inl k)))
    (Zb : A.EvenBlocks) (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {B : ℕ} [NeZero B] {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk)
    (hDk : Dk = B ^ 2)
    {cu : Fin Zb.r → Fin B → Fin B → Fin A.N → ℂ} (hcu : StarMatrixUnits A cu) (hcz : ∀ l, ∑ p, cu l p p = Zb.z l)
    (upar : Fin Zb.r → Fin B → ZMod 2)
    (hγc : ∀ l p q, A.γ *ᵥ cu l p q = (sgn (upar l p) * sgn (upar l q)) • cu l p q)
    (hNmul : (pointsProj dK Ue ⊗ₘ pointsProj dK Ue) ≫ Palette.mulReadA _ _ R ≫ pointsProj dK Ue =
      (pointsProj dK Ue ⊗ₘ pointsProj dK Ue) ≫ Palette.mulReadA _ _ R)
    (hNunit : unitReadA _ _ R ≫ pointsProj dK Ue = unitReadA _ _ R)
    (hfixL : ∀ l, Palette.starState _ _ R (superBlockState Zb e Ue s l) = superBlockState Zb e Ue s l)
    (hfixR : ∀ l, Palette.starStateR _ _ R (superBlockState Zb e Ue s l) = superBlockState Zb e Ue s l)
    (hPZ : R.G (Palette.statePZ (PD) (PW)) = pointsProj dK zpS)
    (hpu : PointsPass R Ue)
    -- the grade pins of the palette at the opened points of the code
    (cg : ℂ) (hcg : cg ≠ 0)
    {mulIdx : Fin D → Fin D → Fin D}
    {t₀ : Fin D}
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) Ue (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    -- the passages of the opened points of the code and the readers of the grades
    {c : ℂ} (hc : c ≠ 0)
    (pins : FermionCutPins R O₀ cg c mulIdx t₀)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    -- the constants of the record
    (cCounit : ℂ) (hcga : cg ∈ algNum) (hca : c ∈ algNum) (hsa : s ∈ algNum)
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
    (hcorner : ∀ (w : Fin (D * (Zb.r * Zb.r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ 1 ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1) ≫
          Palette.rmulA _ _ R ((fdS) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2 pq.2))
        (a, false) (c, true) n₁)
    (hOps : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj),
      OpsLiteral ((Palette.recordZReading Z R).openedCodeFibre Pl
        (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs)
        (barePlain ((Palette.recordZReading Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ Z (cCS * cCS)⁻¹ cCounit))
    (x₀ : J₀) (Y : Type) (yL : J₀ → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hdepR : ∀ (sT sF : ℂ) (zr : ∀ i, zpS i ≫ R.G Z.proj = zpS i)
      (zo : ∀ i j, zpS j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) = if i = j then 𝟙 _ else 0)
      (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zpS i) ≫ zpS i = R.G Z.proj)
      (n : ℕ) (N : Mat (cutPalB (pdS (cutScaleOf sT sF))).dim (kWord (ι := CompiledLetter Lf.period) n) .empty)
      (_ : RReal (F := cutPal Lf hdiag scale frt hr₀ hrh₀ hW₀ Z) N)
      (hN : N ∈ (cutPalB (pdS (cutScaleOf sT sF))).homSpan (kWord (ι := CompiledLetter Lf.period) n) .empty)
      (w : PIdx (D * (Zb.r * Zb.r)) (kWord (ι := CompiledLetter Lf.period) n)),
      ∃ g : Y → ℂ, ∀ b : J₀ × Bool,
        rval (cutCodeFibreR (pdS (cutScaleOf sT sF)) R Pl (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs))
          b N hN w = g (yL b.1))
    (hwtR : ∀ (sT sF : ℂ) (g : Y → ℂ), ∑ b : J₀ × Bool,
        loopWeight (cutPlainR (pdS (cutScaleOf sT sF)) R Pl).fibre (pdS (cutScaleOf sT sF)).ω
          (pdS (cutScaleOf sT sF)).ω_memB (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1)))
    -- the record field, the passages of the points and the commutations of the pinned readers
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra))
    (hcR : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .copy)))
    (hrR : RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon .root)))
    (hw₁ : cutSigIn Tu Rf .copy = [(physRoles Tu Rf).letter .even])
    (hw₂ : cutSigOut Tu Rf .copy = [(physRoles Tu Rf).letter .even, (physRoles Tu Rf).letter .even])
    (hv₀ : cutSigIn Tu Rf .root = []) (hv₁ : cutSigOut Tu Rf .root = [(physRoles Tu Rf).letter .even])
    (hxp : ∀ (o : Bool) i, R.PointPasses (Ue i)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hEL : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (Ue i) =
      Palette.leftActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ o k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (Ue i) =
      Palette.splitActX _ _ R o (Ue i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i, Palette.prodStates _ _ R (superBlockState Zb e Ue s j) (Ue i) =
      Palette.prodStates _ _ R (Ue i) (superBlockState Zb e Ue s j))
    (hWL : ∀ o k j, (fo ◁ R.pinned O₀ (Palette.stateReadX _ _ o) k) ≫ Palette.leftActXW _ _ R o (Vo j) =
      Palette.leftActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hWR : ∀ o k j, (R.pinned O₀ (Palette.stateReadX _ _ o) k ▷ fo) ≫ Palette.splitActXW _ _ R o (Vo j) =
      Palette.splitActXW _ _ R o (Vo j) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcentW : ∀ i j, Palette.prodWS _ _ R (Vo j) (superBlockState Zb e Ue s i) =
      Palette.prodSW _ _ R (superBlockState Zb e Ue s i) (Vo j))
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (hg : ∀ sT sF : ℂ, ∀ o i, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).PointPasses
      (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
      ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
        (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ sT sF : ℂ, ∀ o j, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).OddPointPasses Bf.toHalfBraiding
      (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
      ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
        (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o))))) :
    ∃ sT sF : ℂ,
      RegularFibre.VecUnits ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdS (cutScaleOf sT sF))))
        ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdS (cutScaleOf sT sF)))
          (unitF (pdS (cutScaleOf sT sF))))
        ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdS (cutScaleOf sT sF))))
        (fun l p q b => (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
          (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
          (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) e s (cu l p q) b) ∧
      (∀ l p q b, gradingOp ((cutFermionFibre (pdS (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) e s (cu l p q) b =
        sgn (upar l p + upar l q) • (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) e s (cu l p q) b) ∧
      ∀ b, Function.Injective ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).unitChart
          (fun l p q b => (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) e s (cu l p q) b) b) ∧
        ∀ v, (cutFermionFibre (pdS (cutScaleOf sT sF)) R Mv).liftPair (fun faceL faceR => (cutReadingB (pdS (cutScaleOf sT sF)) R).fibreMor Pl
            (strandConj (pdS (cutScaleOf sT sF)) R (cg • statePinA _ _ R O₀ t₀)) faceL faceR) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).unitChart
          (fun l p q b => (cutReadingB (pdS (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq) e s (cu l p q) b) b X = v := by
  have hgr : ∀ g g', (cg • statePinA _ _ R O₀ g) ≫ (cg • statePinA _ _ R O₀ g') =
      if g = g' then cg • statePinA _ _ R O₀ g else 0 := fun g g' => by
    by_cases hgg : g = g'
    · subst hgg
      rw [ite_eq_left rfl]
      exact pins.factors.idem g
    · rw [ite_eq_right hgg]
      exact pins.factors.orth g g' hgg
  have hcon := Palette.superNorms_mem_algNum hcga hca (inv_mem hcga) hsa Dk Zb.r
  exact exists_cutVecUnits_superAt_one R Mv (a := cg⁻¹) (gr := fun g => cg • statePinA _ _ R O₀ g) Z hZalg
    hZproj O₀ Q₀ hQ hPr hP eqv hs laws hn hm0 h₁f e hmulA hγ hue hsp hMp hev Zb hodd hk hDk hcu hcz upar hγc hNmul
    hNunit hfixL hfixR hPZ hpu cg hcg pins.factors pins.graded pins.one_left pins.one_right hP0 pins.comm pins.assoc
    pins.cancel gtr hgtr htm ht₀ hA (pins.letter .even) hc pins.add (inv_ne_zero hcg) (FermionCutPins.pinned O₀ hcg)
    pins.factors.total pins.vacuum hQ₀ hgr pins.factors.adj hidem pins.code pins.letter pins.copy cCounit hcon.1
    hcon.2.1 hcon.2.2.1 hcon.2.2.2 hgrS hgrS hcorner hOps x₀ Y yL hqw hdepR hwtR Rf hcR hrR hw₁ hw₂ hv₀ hv₁
    hxp hEL hER hcent hWL hWR hcentW Bf hg hq

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
