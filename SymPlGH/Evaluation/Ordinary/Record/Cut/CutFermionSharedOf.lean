module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionShared
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperOps
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEdgeScale
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionQFaithChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordFieldEdge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperClosed
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionTypedBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutZPointPasses
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperPointsPinComm
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperPointsCentral
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperSharedPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutVacPinPoints
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The shared data of the records assembly at the fermionic cut from the passages of the super points

See Lemmas 17.27, 17.19 and 17.16.
At super points of the read strand whose coordinate superalgebra has graded blocks of one dimension `Dk`, when the
vacuum pin reads as the projection of the points and as the scaled grade pin at the neutral grade, the even points pass
the read crossings of the strand literally and the odd points pass them with the half-braiding of the fermion, the
shared data of the records assembly (`FermionCutShared.ofPasses`) consist of the given cup, grade and loop data and of
data produced from the points and the palette: the vacuum range on the states
(`SuperPoints.states_comp_G`), the neutral pin (`SuperPoints.neutralPin`), an even point
(`SuperPoints.m_ne_zero_of_vacPin`: the read vacuum pin is not zero), the passages through the crossings of the record
(`crossZ_pointsPass`, `crossZ_oddPointsPass`), the commutations of the pinned readers
(`SuperPoints.pinned_readX_comm_points`) and of the block states (`SuperPoints.prodStates_superEvenPt_comm`,
`SuperPoints.prodWS_superEvenPt_comm`), the literal code maps (`cutFermion_opsLiteral`), the edge laws
(`cutFC_adj_edge_scale`), the faithful odd actions (`cutFermion_faithL`, `cutFermion_faithR`) and the loop data
(`cutFermion_rval_dep`, `cutFermion_loopWeight_avg`), at a record field with even edges
(`exists_physRecordField_edgeParity`).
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
  unitReadA PointsPass superBlockState evenBlockCoord stateCodeVacuum StateMatrixUnits RoleParity
  superEvenPt)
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

/-- **The block state of a graded block is the even point of the block vector.** -/
theorem superBlockState_eq_superEvenPt {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M eu) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    (l : Fin Zb.r) : superBlockState Zb Ec Ue s l = superEvenPt Ue Ec s (Zb.z l) := by
  rw [superBlockState, coordPt_apply, superEvenPt, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]

/-- **Super points whose projection is the read vacuum pin have an even point**: with no even point the read unit and
so the coordinate unit vanish, the coordinates are empty, and the read vacuum pin would be zero. -/
theorem SuperPoints.m_ne_zero_of_vacPin {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M eu) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n)
    (hPr : R.G (Palette.stateVacPin (PD) (PW)) = Pr) : m ≠ 0 := by
  intro hm
  subst hm
  have he : ∀ k, eu k = 0 := by
    intro k
    rcases k with i | j
    · exact i.elim0
    · simpa using congrFun hP.shapeE (.inr j)
  have hu : coordUnit eqv s eu = 0 := funext fun k => by simp [coordUnit, he]
  have hn0 : (n : ℂ) = 0 := by rw [← hn, hu]; simp
  have hm' : m' = 0 := by
    have hc := Fintype.card_congr eqv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    have : n = 0 := by exact_mod_cast hn0
    omega
  subst hm'
  have hPr0 : pointsProj dK Ue = Pr := by
    rw [hP.total]
    simp only [pointsProj, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact Palette.pointsProj_vacPin_ne_zero _ _ R Ue one_ne_zero (hPr0.trans (one_smul ℂ _).symm)
    (hPr.trans (one_smul ℂ _).symm) rfl

set_option maxHeartbeats 1700000 in
/-- **The shared data of the records assembly at the fermionic cut from the passages of the super
points** (Lemmas 17.27, 17.19 and 17.16): at super points of the read strand with graded blocks of dimension `Dk`, a
vacuum pin reading as the projection of the points and as the scaled grade pin at `t₀`, even points passing the read
crossings of the strand literally and odd points passing them with the half-braiding of the fermion, the grade factors
and laws of the scaled pins, the literal passages at the opened points, and the cup, grade and loop
data. -/
def FermionCutShared.ofPasses {D : ℕ} [NeZero D]
    (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter Lf.period))) D)
    {Pr : R.w αA ⟶ R.w αA} {m m' : ℕ}
    {Ue : Fin m → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ R.w αA)} {Vo : Fin m' → (fo ⟶ R.w αA)}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {eu : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DaggerKaroubi.monoidalDagger d) ε Pr Ue Vo (Palette.mulReadA _ _ R) (Palette.unitReadA _ _ R)
      M eu) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s eu)) 1)
    (hn : star (coordUnit eqv s eu) ⬝ᵥ coordUnit eqv s eu = n) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (cg : ℂ) {mulIdx : Fin D → Fin D → Fin D} {t₀ : Fin D} {c : ℂ}
    (Bf : FermionBraiding (DaggerKaroubi.monoidalDagger d) fo ε)
    (h₁f : ∀ g : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ fo, g = 0)
    (hε : (DaggerKaroubi.monoidalDagger d).adjoint ε.hom = ε.inv)
    (hPr : R.G (Palette.stateVacPin (PD) (PW)) = Pr)
    (hQ₀ : R.G (Palette.stateVacPin (PD) (PW)) = cg • statePinA _ _ R O₀ t₀)
    (hpU : PointsPass R Ue)
    (hpV : ∀ (b : PLetter Lf.period) j, R.OddPointPasses Bf.toHalfBraiding (Vo j)
      (R.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) b)))
    {c₀ : ℂ} (hvpin : R.diag (Palette.recordGenMapX (PD) (PW) 0) Palette.vacPinDiag =
      c₀ • superProj (DaggerKaroubi.monoidalDagger d) Ue Vo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips Ue Vo (Palette.strandCrossRead R)) (hscale : Palette.pzScale (PD) * c₀ ^ 20 = s * star s)
    (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
    (hgm : Palette.GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hl : ∀ k, mulIdx t₀ k = k) (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h) (hc : c ≠ 0)
    (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀) (hcounit : Palette.CounitPassLiteral _ _ R O₀)
    (Gl : Type) [CommGroup Gl] [Fintype Gl] [DecidableEq Gl] [MulAction Gl J₀]
    (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr) (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t)
    (ht₀ : gtr t₀ = 1)
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (PD) (PW)))
    (hgrS : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
    (x₀ : J₀) (Y : Type) (yL : J₀ → Y) {qw : ℂ} (hqw : qw ≠ 0)
    (hY : ∀ E : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ 𝟙_ (DaggerKaroubi d.toComplexDagger), ∃ g : Y → ℂ, ∀ b,
      Pl.coeff b ((λ_ (Pl.obj b)).inv ≫ (E ▷ Pl.obj b) ≫ (λ_ (Pl.obj b)).hom) = g (yL b.1))
    (hwtZ : ∀ (Z : ZChart (PD) (PW)) (_ : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (_ : Z.proj = Palette.statePZ (PD) (PW)) (g : Y → ℂ), ∑ b : J₀ × Bool,
        Palette.cupWeight Pl (Palette.recordZReading Z R) (Palette.recordZCupA Z) (x₀, false) b * g (yL b.1) =
      qw * ((Fintype.card (J₀ × Bool) : ℂ)⁻¹ * ∑ x : J₀ × Bool, g (yL x.1))) :
    FermionCutShared R Mv O₀ hP eqv laws hn Zb cg Bf (Dk := Dk) (mulIdx := mulIdx) (t₀ := t₀) (c := c) := by
  have hm0 : m ≠ 0 := SuperPoints.m_ne_zero_of_vacPin R hP eqv s hn hPr
  have hE : ∃ Rf : PhysRecordField P (physCover Tu ∅),
      ∀ o, RoleParity (physRoleOf Tu Rf ((physRoles Tu Rf).coupon (.edge o))) :=
    exists_physRecordField_edgeParity Lf hdiag scale frt hr₀ hrh₀ hW₀
  subst hPr
  have hN : (hP.coordAlgebra eqv s laws hn).N ≠ 0 := by
    have hc' := Fintype.card_congr eqv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc'
    change n ≠ 0
    omega
  have hD : Dk ≠ 0 := by
    rw [← hk ⟨0, Zb.r_pos hN⟩]
    exact Zb.k_ne_zero' _
  have hsD : (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD)
  have hcU : star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hs) (mul_ne_zero hsD (Nat.cast_ne_zero.mpr hD))
  obtain ⟨hsp, hodd, hMp, hev⟩ := Palette.SuperPoints.blockData_of_read R hP eqv s laws hn Zb
  have hPZ := Palette.SuperPoints.statePZ_eq_superCentre_of_read R hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale
    Zb hk
  have hcomms := Palette.SuperPoints.pinned_readX_comm_points _ _ R O₀ HF hgm hcomm hassoc hl hcancel (hlet .even) hc
    hadd (Palette.stateVacPin (PD) (PW)) (Palette.stateVacPin_host (PD) (PW)) hQ₀ hP h₁f Bf.toHalfBraiding
    (fun i o => hpU _ i) (fun j o => hpV _ j)
  let cCounit : ℂ := ((star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) *
    (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))))⁻¹
  exact
  { Q₀ := Palette.stateVacPin (PD) (PW)
    hQ := Palette.stateVacPin_host (PD) (PW)
    hPr := rfl
    hm0 := hm0
    hpu := hpU
    hP0 := Palette.SuperPoints.neutralPin R hP h₁f hQ₀.symm (Palette.SuperPoints.mul_pointsProj_even_closed R hP)
    Gl := Gl
    gtr := gtr
    hgtr := hgtr
    htm := htm
    ht₀ := ht₀
    hA := hA
    hQ₀ := hQ₀
    hvp := Palette.SuperPoints.states_comp_G R hP h₁f rfl
    cCounit := cCounit
    hgrS := hgrS
    hOps := fun Z hZalg hZproj sT sF zr zo zs =>
      cutFermion_opsLiteral R Z hZalg hZproj O₀ (Palette.SuperPoints.mulCoords_even R hP)
        (Palette.SuperPoints.unitCoords_even R hP)
        hsp Zb Ec hodd hk hD hs hMp hev hPZ hpU cg _ (inv_mul_cancel₀ (mul_ne_zero hcU hcU)) hKK hlet hcopy hcounit
        sT sF zr zo zs
    x₀ := x₀
    Y := Y
    yL := yL
    qw := qw
    hqw := hqw
    hdepR := fun Z hZalg hZproj sT sF zr zo zs _ N _ hN' w =>
      cutFermion_rval_dep R (pdS (cutScaleOf sT sF)) Pl yL hY
        (cutFermionPoints (pdS (cutScaleOf sT sF)) R O₀ zpS zr zo zs) N hN' w
    hwtR := fun Z hZalg hZproj sT sF g =>
      cutFermion_loopWeight_avg R Z hZalg hZproj Zb cg _ x₀ yL (hwtZ Z hZalg hZproj) sT sF g
    extra := ∅
    Rf := Classical.choose hE
    h := Classical.choose_spec hE
    hxp := fun o i => hpU _ i
    hEL := hcomms.1
    hER := hcomms.2.1
    hcent := fun j i => by
      rw [superBlockState_eq_superEvenPt R hP eqv s laws hn Zb j]
      exact Palette.SuperPoints.prodStates_superEvenPt_comm hP eqv s laws hn hs (Zb.central j).1 (Zb.central j).2 i
    hWL := hcomms.2.2.1
    hWR := hcomms.2.2.2
    hcentW := fun i j => by
      rw [superBlockState_eq_superEvenPt R hP eqv s laws hn Zb i]
      exact Palette.SuperPoints.prodWS_superEvenPt_comm hP eqv s laws hn hs (Zb.central i).1 (Zb.central i).2 j
    hg := fun Z hZalg hZproj sT sF o i => crossZ_pointsPass (pdS (cutScaleOf sT sF)) R hpU o i
    hq := fun Z hZalg hZproj sT sF o j =>
      crossZ_oddPointsPass (pdS (cutScaleOf sT sF)) R Bf.toHalfBraiding (fun o' j' => hpV _ j') o j
    κ := fun _ => star (PD).tri.scale * (PD).tri.scale
    hκ := fun _ => edgeScale_ne_zero
    hEE := fun Z hZalg hZproj sT sF o a c' =>
      cutFC_adj_edge_scale (pdS (cutScaleOf sT sF)) R Mv o Tu (Classical.choose hE) (fun _ => rfl)
        (Classical.choose_spec hE o) a c'
    hfaithL := fun Z hZalg hZproj sT sF o a w hw =>
      cutFermion_faithL (pdS (cutScaleOf sT sF)) R Mv (fun _ => rfl) o a w hw
    hfaithR := fun Z hZalg hZproj sT sF o c' w hw =>
      cutFermion_faithR (pdS (cutScaleOf sT sF)) R Mv (fun _ => rfl) o c' w hw }

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
