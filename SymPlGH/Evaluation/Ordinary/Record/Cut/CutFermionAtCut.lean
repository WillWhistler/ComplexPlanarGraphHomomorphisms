module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionStrandInputs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperClosed
public import SymPlGH.Algebra.SuperStar.QueerParityTrace
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordFieldEdge
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperBlockPoints
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs at the fermionic cut of type Q from super points of the read strand

Lemma 17.27 (type Q, rule 3); Lemma 17.19;
Lemma 17.16. Let super points of the read strand have a coordinate
superalgebra whose graded blocks have dimension `2 B²` (type Q). The even points carry the graded blocks
(`SuperPoints.blockData_of_read`) and their span is closed under the read product and contains the read
unit (`SuperPoints.mul_pointsProj_even_closed`); the parity has trace zero at blocks of queer type
(`EvenBlocks.trace_γ_eq_zero_of_queer`), so there are as many even as odd points and as many even matrix units as
even points (`card_evenUnits`), and the normalized graded block points are the points of the
record. The regular facts and the even units at the cut then exist (`exists_evenUnitsFP_superAt`), with multiplicity
two; the odd units of the even units and the odd central involution of the super points give the inputs at the
fermionic cut (`CutFieldsFP.nonempty_inputs_of_strand`; `nonempty_cutRecordInputs_superAt_two`).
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

open scoped Notation.Ec Notation.zpS Notation.cbS_cCS_etc Notation.pdS Notation.RQX_3

set_option maxHeartbeats 8000000 in
/-- **The inputs at the fermionic cut of type Q from super points of the read strand**
(Lemmas 17.16, 17.19, 17.20 and 17.27, Clifford summands): for super points of the read strand whose coordinate
superalgebra has graded blocks of dimension `2 B²`, at a chart of the record code letter
at the projection onto the normalized graded block points, with the grade pins of the palette, the passages of the
points, matrix units of the blocks with coordinates in the even points, block states fixed by the two involutions of
the strand and the remaining laws at the chart, the record tags carry inputs at the fermionic cut: the regular facts
and the even units exist with multiplicity two (`exists_evenUnitsFP_superAt`), and their odd units with the odd
central involution of the super points give the inputs (`CutFieldsFP.nonempty_inputs_of_strand`). -/
theorem nonempty_cutRecordInputs_superAt_two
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
    (hε : (DaggerKaroubi.monoidalDagger d).adjoint ε.hom = ε.inv)
    (h1 : 𝟙 (𝟙_ (DaggerKaroubi d.toComplexDagger)) ≠ 0)
    {c₀ : ℂ} (hvpin : R.diag (Palette.recordGenMapX (PD) (PW) 0) Palette.vacPinDiag =
      c₀ • superProj (DaggerKaroubi.monoidalDagger d) Ue Vo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips Ue Vo (Palette.strandCrossRead R)) (hscale : Palette.pzScale (PD) * c₀ ^ 20 = s * star s)
    -- the graded blocks of type Q
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {B : ℕ} [NeZero B] {Dk : ℕ}
    (hk : ∀ l, Zb.k l = Dk) (hDk : Dk = 2 * B ^ 2)
    (hfixL : ∀ l, Palette.starState _ _ R (superBlockState Zb Ec Ue s l) = superBlockState Zb Ec Ue s l)
    (hfixR : ∀ l, Palette.starStateR _ _ R (superBlockState Zb Ec Ue s l) = superBlockState Zb Ec Ue s l)
    (hPZ : R.G (Palette.statePZ (PD) (PW)) = pointsProj dK zpS)
    (hpu : PointsPass R Ue)
    -- the grade pins of the palette at the opened points of the code
    (cg : ℂ) (hcg : cg ≠ 0) (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
    (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) Ue (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    {Gl : Type} [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀] (gtr : Fin D → Gl)
    (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    -- the passages of the opened points of the code and the readers of the grades
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _)
    (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₀)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    -- the matrix units of the blocks
    (cc : Fin Zb.r × Fin B × Fin B → Fin m → ℂ)
    (hfu : StateMatrixUnits _ _ R fun i p q => coordPt Ue (cc (i, p, q)))
    (hblk : ∀ l, ∑ p, coordPt Ue (cc (l, p, p)) = superBlockState Zb Ec Ue s l)
    (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter
    Lf.period)),
      a ≫ R.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK Ue)
    -- the constants of the record
    (cCounit : ℂ) (hcCopy : (cCS * cCS)⁻¹ ∈ algNum) (hcA : Palette.readBNorm cg cbS ∈ algNum)
    (hcX : Palette.readXNorm c a cbS ∈ algNum) (hcV : (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    -- the laws not produced from the chart
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr) (hgrP : Pl.PairGradeSupport gr gtr)
    (hcorner : ∀ (w : Fin (D * (Zb.r * Zb.r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ 2 ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (coordPt Ue (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1, pq.1, pq.1))) ≫
          Palette.rmulA _ _ R (coordPt Ue (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2, pq.2, pq.2))))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (coordPt Ue (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1, pq.1, pq.1))) ≫
          Palette.rmulA _ _ R (coordPt Ue (cc ((finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2, pq.2, pq.2))))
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
    (hg : ∀ sT sF : ℂ, ∀ o i, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).PointPasses
      (Ue i ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
      ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
        (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    (hq : ∀ sT sF : ℂ, ∀ o j, (Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).OddPointPasses Bf.toHalfBraiding
      (Vo j ≫ cutOutEven (pdS (cutScaleOf sT sF)) R _ cutL_even_eq)
      ((Palette.stateZReading (pdS (cutScaleOf sT sF)).Z R).G
        (crossZ (pdS (cutScaleOf sT sF)) o _ (cutL_eq .even) _ (cutL_eq (.odd o)))))
    {κ : Bool → ℂ} (hκ : ∀ o, κ o ≠ 0)
    (hEE : ∀ sT sF : ℂ, ∀ o i k,
      ((cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (edgeLetter (pd := pdS (cutScaleOf sT sF)) Tu Rf o (h o)) i k)ᴴ *
        (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (edgeLetter (pd := pdS (cutScaleOf sT sF)) Tu Rf o (h o)) i k =
          κ o • (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) i k)
    (hfaithL : ∀ sT sF : ℂ, ∀ o i (w : (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) i i → ℂ),
      (∀ k, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).leftMulMat (actLX (pdS (cutScaleOf sT sF)) o) w k *
        (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) i k = 0) → w = 0)
    (hfaithR : ∀ sT sF : ℂ, ∀ o k (w : (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).Idx (.letter qStrandL) k k → ℂ),
      (∀ i, (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).rightMulMat (actRX (pdS (cutScaleOf sT sF)) o) w i *
        (cutFibreF (pdS (cutScaleOf sT sF)) R Mv).map (cutRPX (pdS (cutScaleOf sT sF)) o) i k = 0) → w = 0) :
    Nonempty (CutRecordInputs (Tu)) := by
  have horth := Palette.SuperPoints.pointsOrth_even R hP
  have hmul := Palette.SuperPoints.mulCoords_even R hP
  have hunit := Palette.SuperPoints.unitCoords_even R hP
  have hNmul := Palette.SuperPoints.mul_pointsProj_even_closed R hP
  have hNunit := Palette.SuperPoints.unit_comp_pointsProj_even R hP
  obtain ⟨hsp, hodd, hMp, hev⟩ := Palette.SuperPoints.blockData_of_read R hP eqv s laws hn Zb
  have hD : Dk ≠ 0 := by
    have := NeZero.ne B
    rw [hDk]
    positivity
  have hk2 : ∀ l, Zb.k l = 2 * B ^ 2 := fun l => (hk l).trans hDk
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hN : (hP.coordAlgebra eqv s laws hn).N ≠ 0 := by
    have hc' := Fintype.card_congr eqv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc'
    change n ≠ 0
    omega
  have hm : Zb.r ≠ 0 := (Zb.r_pos hN).ne'
  have hmm : m = m' := card_eq_of_trace_γ_eq_zero Ec (fun x k => hP.coordAlgebra_γ eqv s laws hn x k)
    (Zb.trace_γ_eq_zero_of_queer (NeZero.pos B) hk2)
  have hcard := Palette.card_evenUnits Zb Ec hk2 hmm
  obtain ⟨sT, sF, zr, zo, zs, F, ⟨-, hgt, htr⟩, ⟨E⟩⟩ := exists_evenUnitsFP_superAt R Mv Z hZalg hZproj O₀ horth hmul
    hunit hNmul hNunit hsp Zb Ec hodd hk hD hs hMp hev hfixL hfixR hPZ hpu hm cg HF hgm hl hr hP0 hcomm hassoc
    hcancel gtr hgtr htm ht₀ hA hpassA hc hadd ha hpin htotal hvac Q₀ hQ hQ₀ hgr hadj hidem hKK hlet hcopy cc hfu
    hblk hvp cCounit hcCopy hcA hcX hcV hcard hgrS hgrP 2 (Or.inr rfl) hcorner hOps x₀ Y yL hqw hdepR hwtR
  exact CutFieldsFP.nonempty_inputs_of_strand O₀ zpS zr zo zs F E.oddUnits Q₀ hQ hPr hP eqv hs laws hn h₁f hε h1
    hvpin hc₀ hX hscale Zb (fun _ => ⟨⟨0, Zb.r_pos hN⟩, B, NeZero.pos B, hk2 _⟩) Rf h
    (cutPd_RQ Z hZalg hZproj (cCS * cCS)⁻¹ cCounit (Palette.readBNorm cg cbS) (Palette.readXNorm c a cbS)
      (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹ (cutScaleOf sT sF))
    (fun o l => Palette.SuperPoints.blockPts_pass hP eqv s laws hn Zb (fun i => hxp o i) l)
    (mul_ne_zero hs hsD) (superBlockState Zb Ec Ue s)
    (fun l => Palette.SuperPoints.blockStates_smul hP eqv s laws hn Zb hD l) hfixR hfixL hEL hER hcent hWL hWR
    hcentW O₀ hvac hcg hgt htr Bf (hg sT sF) (hq sT sF) hκ (hEE sT sF) (hfaithL sT sF) (hfaithR sT sF)

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
