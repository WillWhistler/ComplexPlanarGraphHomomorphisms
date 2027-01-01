module

public import SymPlGH.Paper.Section17StepsUnitsAtCutPins
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixShared

/-!
# Matrix-unit vectors of the algebra of grade zero at the fermionic cut, from the shared data (type M)

At super points of the read strand whose graded blocks have dimension `B²`, with the grade pins (`FermionCutPins`) and
the data shared by the records assembly at the cut (`FermionCutShared`): there are a chart `Z` of the record code
letter with algebraic entries at the projection onto the normalized graded block points, homogeneous star matrix units
`c_{ipq}` of the graded blocks of the coordinate superalgebra summing to the block units, and scales of the copy of the
code maps, at which the components of the `c_{ipq}` in the fibre over the pairs at the cut are matrix-unit vectors of
the algebra of grade zero at every face label, homogeneous of the parities of their indices
(`exists_cutVecUnits_matrix_shared`).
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


section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

set_option hygiene false in
local notation "Ec" => SuperPoints.coordEquiv hP eqv s laws hn
set_option hygiene false in
local notation "cbS" => (s * ((Real.sqrt Dk : ℝ) : ℂ))
set_option hygiene false in
local notation "cCS" => ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star s)⁻¹)
set_option hygiene false in
local notation "cZS" => star (star s * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)))
set_option hygiene false in
local notation "pdM" => cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj (cCS * cCS)⁻¹ sh.cCounit
  (Palette.readBNorm cg cbS) (Palette.readXNorm c cg⁻¹ cbS) (cZS * cZS * ((Zb.r : ℂ) * Zb.r))⁻¹

/-- **Matrix-unit vectors of the algebra of grade zero at the fermionic cut, type M, from the shared data.** -/
theorem exists_cutVecUnits_matrix_shared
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
    (hDk : Dk = B ^ 2)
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
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) (upar : Fin Zb.r → Fin B → ZMod 2)
      (cu : Fin Zb.r → Fin B → Fin B → Fin (hP.coordAlgebra eqv s laws hn).N → ℂ),
      StarMatrixUnits (hP.coordAlgebra eqv s laws hn) cu ∧ (∀ l, ∑ p, cu l p p = Zb.z l) ∧
      ∃ sT sF : ℂ,
      RegularFibre.VecUnits ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdM (cutScaleOf sT sF))))
        ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdM (cutScaleOf sT sF)))
          (unitF (pdM (cutScaleOf sT sF))))
        ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdM (cutScaleOf sT sF))))
        (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
          (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
          (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) ∧
      (∀ l p q b, gradingOp ((cutFermionFibre (pdM (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b =
        sgn (upar l p + upar l q) • (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) ∧
      ∀ b, Function.Injective ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitChart
          (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) b) ∧
        ∀ v, (cutFermionFibre (pdM (cutScaleOf sT sF)) R Mv).liftPair (fun faceL faceR => (cutReadingB (pdM (cutScaleOf sT sF)) R).fibreMor Pl
            (strandConj (pdM (cutScaleOf sT sF)) R (cg • statePinA _ _ R O₀ t₀)) faceL faceR) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitChart
          (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) b X = v := by
  letI := sh.instGl1
  letI := sh.instGl2
  letI := sh.instGl3
  letI := sh.instGl4
  have hD : Dk ≠ 0 := by
    have := NeZero.ne B
    rw [hDk]
    positivity
  have hkB : ∀ l, Zb.k l = B ^ 2 := fun l => (hk l).trans hDk
  obtain ⟨hidem, Z, hZproj, hZalg⟩ := Palette.SuperPoints.exists_zChart_of_read R hP eqv hs laws hn h₁f hε hvpin hc₀
    hX hscale Zb hk hD
  have hPZ := Palette.SuperPoints.statePZ_eq_superCentre_of_read R hP eqv hs laws hn h₁f hε hvpin hc₀ hX hscale Zb hk
  obtain ⟨hsp, hodd, hMp, hev⟩ := Palette.SuperPoints.blockData_of_read R hP eqv s laws hn Zb
  have hgt : cg • statePinA _ _ R O₀ t₀ = Pr := sh.hQ₀.symm.trans sh.hPr
  have hU : ∀ i, Ue i ≫ Pr = Ue i := fun i => hP.U_comp_proj h₁f i
  have hmulA := fun x y k => hP.coordAlgebra_mul eqv s laws hn x y k
  have hγ := fun x k => hP.coordAlgebra_γ eqv s laws hn x k
  have hue := fun k => hP.coordAlgebra_u eqv s laws hn k
  have hu := fun k => hP.coordAlgebra_u eqv s laws hn (.inl k)
  have hst := fun x a => hP.coordAlgebra_sstar eqv s laws hn x a
  obtain ⟨upar, cu, Du, hcu, hγc, hcz, hDu, hDodd⟩ :=
    exists_matrixStarMatrixUnits_diagonal Zb (NeZero.pos B) hkB
  have hfixL := fun l => Palette.superBlockState_starState (htot := hP.total) (h₁f := h₁f) (horthU := hP.orthU)
    (hee := hP.ee) (hη := hP.unit) (hmulA := hmulA) (hγ := hγ) (hu := hu) (hst := hst) (horthG := pins.factors.orth)
    (hadj := pins.factors.adj) (htotG := pins.factors.total) (hmul := pins.graded) (hl := pins.one_left)
    (hunit := pins.unit) (hgt := hgt) (hU := hU) Ec s hs Zb l
  have hfixR := fun l => Palette.superBlockState_starStateR (htot := hP.total) (h₁f := h₁f) (horthU := hP.orthU)
    (hee := hP.ee) (hη := hP.unit) (hγ := hγ) (hst := hst) (horthG := pins.factors.orth) (hadj := pins.factors.adj)
    (htotG := pins.factors.total) (hmul := pins.graded) (hr := pins.one_right) (hunit := pins.unit) (hgt := hgt)
    (hU := hU) Ec s hs Zb l
  let e₁ := Equiv.ofBijective sh.gtr sh.hgtr
  have hinvl : ∀ t, mulIdx (e₁.symm (sh.gtr t)⁻¹) t = t₀ := fun t => sh.hgtr.1 (by
    rw [sh.htm, sh.ht₀, show sh.gtr (e₁.symm (sh.gtr t)⁻¹) = (sh.gtr t)⁻¹ from e₁.apply_symm_apply _,
      inv_mul_cancel])
  have hinvr : ∀ t, mulIdx t (e₁.symm (sh.gtr t)⁻¹) = t₀ := fun t => sh.hgtr.1 (by
    rw [sh.htm, sh.ht₀, show sh.gtr (e₁.symm (sh.gtr t)⁻¹) = (sh.gtr t)⁻¹ from e₁.apply_symm_apply _,
      mul_inv_cancel])
  have huniq : ∀ h t, mulIdx h t = t₀ → h = e₁.symm (sh.gtr t)⁻¹ := fun h t hh => sh.hgtr.1 (by
    rw [show sh.gtr (e₁.symm (sh.gtr t)⁻¹) = (sh.gtr t)⁻¹ from e₁.apply_symm_apply _, eq_inv_iff_mul_eq_one,
      ← sh.htm, hh, sh.ht₀])
  have hcc : ∀ l p, (fun x : Fin Zb.r × Fin B × Fin B => fun n : Fin m => s * cu x.1 x.2.1 x.2.2 (Ec (.inl n)))
      (l, p, p) = fun i => s * Du.y l p (Ec (.inl i)) := fun l p => by
    funext i
    rw [hDu]
  have hcorner : ∀ (w : Fin (D * (Zb.r * Zb.r))) (a c : J₀) (pq : Fin B × Fin B), ∃ n₀ n₁ : ℕ, n₀ + n₁ ≤ 1 ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (coordPt Ue (fun n => s * cu (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1
          (Ec (.inl n)))) ≫
          Palette.rmulA _ _ R (coordPt Ue (fun n => s * cu (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2
            pq.2 (Ec (.inl n)))))
        (a, false) (c, false) n₀ ∧
      StrandSpan R Pl ((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (coordPt Ue (fun n => s * cu (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 pq.1 pq.1
          (Ec (.inl n)))) ≫
          Palette.rmulA _ _ R (coordPt Ue (fun n => s * cu (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 pq.2
            pq.2 (Ec (.inl n)))))
        (a, false) (c, true) n₁ := fun w a c pq => by
    obtain ⟨n₀, n₁, hle, h₀, h₁⟩ := cutCorner_strandSpans R (Bf.leftFermion Mv) hP.total h₁f hP.orthU hP.ee hP.eo
      hP.oe hP.unit Ec hs hmulA hγ hst O₀ cg pins.factors pins.graded pins.one_left pins.one_right pins.unit hinvl
      hinvr huniq hgt hU Du (μ := 1) (Or.inl rfl) (fun _ l p x hx => hDodd l p x hx)
      (fun x : Fin Zb.r × Fin B × Fin B => fun n : Fin m => s * cu x.1 x.2.1 x.2.2 (Ec (.inl n))) hcc w a c pq
    exact ⟨n₀, n₁, hle, h₀, h₁⟩
  have hcR : RoleParity (physRoleOf (Tu) sh.Rf ((physRoles (Tu) sh.Rf).coupon .copy)) := by
    rw [physRoles_roleOf_coupon]
    exact trivial
  have hrR : RoleParity (physRoleOf (Tu) sh.Rf ((physRoles (Tu) sh.Rf).coupon .root)) := by
    rw [physRoles_roleOf_coupon]
    exact trivial
  have hcon := Palette.superNorms_mem_algNum hcga hca (inv_mem hcga) hsa Dk Zb.r
  refine ⟨Z, hZalg, hZproj, upar, cu, hcu, hcz, ?_⟩
  exact exists_cutVecUnits_superAt_one_pins R Mv Z hZalg hZproj O₀ sh.Q₀ sh.hQ sh.hPr hP eqv hs laws hn sh.hm0
    h₁f (A := hP.coordAlgebra eqv s laws hn) Ec hmulA hγ hue hsp hMp hev Zb hodd hk hDk hcu hcz upar hγc
    (Palette.SuperPoints.mul_pointsProj_even_closed R hP)
    (Palette.SuperPoints.unit_comp_pointsProj_even R hP) hfixL hfixR hPZ sh.hpu cg hcg sh.hP0 sh.gtr
    sh.hgtr sh.htm sh.ht₀ sh.hA hc pins sh.hQ₀ hidem sh.cCounit hcga hca hsa sh.hgrS hcorner
    (sh.hOps Z hZalg hZproj) sh.x₀ sh.Y sh.yL sh.hqw (sh.hdepR Z hZalg hZproj) (sh.hwtR Z hZalg hZproj) sh.Rf hcR hrR
    (cutSigIn_copy _ _) (cutSigOut_copy _ _) (cutSigIn_root _ _) (cutSigOut_root _ _) sh.hxp sh.hEL sh.hER sh.hcent
    sh.hWL sh.hWR sh.hcentW Bf (sh.hg Z hZalg hZproj) (sh.hq Z hZalg hZproj)

/-- **The shared data of the records at the cut with matrix-unit vectors of the algebra of grade zero**: the shared
data `sh`, and, when the graded blocks of the coordinate superalgebra of the super points have dimension `B²`, a chart
of the record code letter, homogeneous star matrix units of the graded blocks and scales at which the components of the
units in the fibre over the pairs at the cut are matrix-unit vectors of the algebra of grade zero at every face label,
of the parities of their indices. -/
def UnitsSharedM {D : ℕ} [NeZero D]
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
    PLift (∀ (B : ℕ) [NeZero B], Dk = B ^ 2 →
    ∃ (Z : ZChart (PD) (PW)) (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
      (hZproj : Z.proj = Palette.statePZ (PD) (PW)) (upar : Fin Zb.r → Fin B → ZMod 2)
      (cu : Fin Zb.r → Fin B → Fin B → Fin (hP.coordAlgebra eqv s laws hn).N → ℂ),
      StarMatrixUnits (hP.coordAlgebra eqv s laws hn) cu ∧ (∀ l, ∑ p, cu l p p = Zb.z l) ∧
      ∃ sT sF : ℂ,
      RegularFibre.VecUnits ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).mulFam (mulF (pdM (cutScaleOf sT sF))))
        ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).cupVec (mulF (pdM (cutScaleOf sT sF)))
          (unitF (pdM (cutScaleOf sT sF))))
        ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitVec (unitF (pdM (cutScaleOf sT sF))))
        (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
          (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
          (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) ∧
      (∀ l p q b, gradingOp ((cutFermionFibre (pdM (cutScaleOf sT sF)) R Mv).pairPar (.letter qStrandL) b b) *ᵥ
          (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b =
        sgn (upar l p + upar l q) • (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) ∧
      ∀ b, Function.Injective ((cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitChart
          (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) b) ∧
        ∀ v, (cutFermionFibre (pdM (cutScaleOf sT sF)) R Mv).liftPair (fun faceL faceR => (cutReadingB (pdM (cutScaleOf sT sF)) R).fibreMor Pl
            (strandConj (pdM (cutScaleOf sT sF)) R (cg • statePinA _ _ R O₀ t₀)) faceL faceR) b b *ᵥ v = v ↔
          ∃ X, (cutFibreF (pdM (cutScaleOf sT sF)) R Mv).unitChart
          (fun l p q b => (cutReadingB (pdM (cutScaleOf sT sF)) R).superComp Mv (Bf.leftFermion Mv)
            (fun k => Ue k ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq)
            (fun j => Vo j ≫ cutOutEven (pdM (cutScaleOf sT sF)) R _ cutL_even_eq) (Ec) s (cu l p q) b) b X = v)

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
