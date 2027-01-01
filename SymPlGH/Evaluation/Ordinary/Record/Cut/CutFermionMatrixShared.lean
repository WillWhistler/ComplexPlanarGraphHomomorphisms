module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionMatrixPins
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionShared
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperCorners
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperClosed
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockData
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperQueerUnits
public import SymPlGH.Algebra.SuperStar.MatrixDiagonalUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The inputs at the fermionic cut of type M from super points, the grade pins and the shared data

Lemma 17.27 (type M); Lemma 17.19;
Lemma 17.16. At super points of the read strand whose graded blocks have dimension `B²`,
the centre projection is the projection onto the normalized graded block points and has a chart with algebraic entries
(`SuperPoints.statePZ_eq_superCentre_of_read`, `SuperPoints.exists_zChart_of_read`), the blocks have homogeneous
matrix units whose diagonal ones are diagonal units with corners killing the odd elements
(`exists_matrixStarMatrixUnits_diagonal`), the block states are fixed by both stars of the strand
(`superBlockState_starState`, `superBlockState_starStateR`), the span of the even points is closed under the read
product and contains the read unit, the corners of the tags are spanned by families of total size at most one
(`cutCorner_strandSpans`), and the copy and the root of every record field have their signatures and parities. With
the grade pins (`FermionCutPins`) and the data shared by the two types (`FermionCutShared`) the inputs at the fermionic
cut of type M exist (`nonempty_cutRecordInputs_matrix_shared`, by `nonempty_cutRecordInputs_superAt_one_pins`).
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


section Fields

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.Ec

/-- **The inputs at the fermionic cut of type M from super points, the grade pins and the shared
data** (Lemma 17.27, type M; Lemmas 17.16, 17.19 and 17.27 and Theorem 17.23):
`nonempty_cutRecordInputs_superAt_one_pins` with the
chart of the centre projection, the matrix units and the diagonal units of the blocks, the fixed block states, the
closed span of the even points, the spanned corners and the signatures of the copy and the root produced, and the data
not depending on the type of the blocks gathered as `FermionCutShared`. -/
theorem nonempty_cutRecordInputs_matrix_shared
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
    Nonempty (CutRecordInputs (Tu)) := by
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
  exact nonempty_cutRecordInputs_superAt_one_pins R Mv Z hZalg hZproj O₀ sh.Q₀ sh.hQ sh.hPr hP eqv hs laws hn sh.hm0
    h₁f (A := hP.coordAlgebra eqv s laws hn) Ec hmulA hγ hue hsp hMp hev Zb hodd hk hDk hcu hcz upar hγc
    (Palette.SuperPoints.mul_pointsProj_even_closed R hP)
    (Palette.SuperPoints.unit_comp_pointsProj_even R hP) hfixL hfixR hPZ sh.hpu cg hcg sh.hP0 sh.gtr
    sh.hgtr sh.htm sh.ht₀ sh.hA hc pins sh.hQ₀ hidem sh.cCounit hcga hca hsa sh.hgrS hcorner
    (sh.hOps Z hZalg hZproj) sh.x₀ sh.Y sh.yL sh.hqw (sh.hdepR Z hZalg hZproj) (sh.hwtR Z hZalg hZproj) sh.Rf hcR hrR
    (cutSigIn_copy _ _) (cutSigOut_copy _ _) (cutSigIn_root _ _) (cutSigOut_root _ _) sh.hxp sh.hEL sh.hER sh.hcent
    sh.hWL sh.hWR sh.hcentW Bf (sh.hg Z hZalg hZproj) (sh.hq Z hZalg hZproj)

end Fields

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
