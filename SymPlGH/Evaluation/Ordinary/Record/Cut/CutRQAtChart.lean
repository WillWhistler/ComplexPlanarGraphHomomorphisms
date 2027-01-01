module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreAtDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordsAssembly

/-!
# The controlled projectors of the records assembly at a chart of the record code letter

Lemma 17.27 (the reciprocal factor is kept if a different normalization is used). At a chart
of the record code letter at the centre projection with algebraic entries, the maps read by the assembly at the cut
with the scales of the components on a typed `X` and on its dual (`cutPd` at `cutScaleOf sT sF`) carry the fields of
the records assembly concerning the controlled projectors (`cutRQ_fields_at_chart`): the scales come from the copy of
the code maps of the record (`cutScales_exist_of_ops`), which reads only the chart, and the fields from the block
states (`cutRQ_fields_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real readANorm recordZPointsA recordZPointsOf PointsOrth
  MulCoords UnitCoords GradeTagsA GradedMulR statePinA unitReadA productPoints stateCodeVacuum GradeFactorsA)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

section Chart

variable (Z : ZChart (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
  (hZalg : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
  (hZproj : Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))

variable {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA _ _ R Pl (fun t => cg • statePinA _ _ R O₀ t) shift)
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {Dk : ℕ}
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk =
    R.G Z.proj)

include horth hmul hunit HF hgm hl hr hP0 hNunit in
/-- **The fields of the records assembly at the cut concerning the controlled projectors at a chart**, with the maps
read at the chart and the scales of the copy of the code maps of the record Lemma 17.27. -/
theorem cutRQ_fields_at_chart_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0) (hpu : Palette.PointsPass R u)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) = cZ • 𝟙 _)
    (hm : Zb.r ≠ 0)
    (Q₀ : (statePalette _ _).homSpan (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
    (hQ : Palette.hostA _ _ Q₀ = (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.P
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.vac)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    {B : ℕ} (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : Fin Zb.r → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q))
    (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l)
    {sA : Fin D → Lab → Lab} (hsA : ∀ g h, sA (mulIdx g h) = sA h ∘ sA g)
    (hA : ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (sA t))
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    {cCopy cC : ℂ} (cCounit : ℂ) (hcc : cCopy * (cC * cC) = 1) (hcCopy : cCopy ∈ algNum)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    (zc : ∀ i, centrePt u (Zb.z i) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (Palette.stateMulA _ _)) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).hom ≫
      (R.G Z.proj ⊗ₘ R.G Z.proj) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).inv =
        cC • R.tensorPoint (centrePt u (Zb.z i) Dk) (centrePt u (Zb.z i) Dk))
    (hcga : cg ∈ algNum) (hsNa : sN ∈ algNum) (hca : c ∈ algNum) (haa : a ∈ algNum) (hcZa : cZ ∈ algNum) :
    ∃ sT sF : ℂ, sT ≠ 0 ∧ sF ≠ 0 ∧ IsAlgebraic ℚ sT ∧ IsAlgebraic ℚ sF ∧
      CutRQFields (Dp := D * (Zb.r * Zb.r))
        (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj cCopy cCounit (readANorm cg sN Dk)
          (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))) (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹
          (cutScaleOf sT sF)) R Pl (recordZPointsA Z O₀ laws hn Zb zr zo zs) f
        (fun v : Fin (D * (Zb.r * Zb.r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2)
        (fun v : Fin (D * (Zb.r * Zb.r)) => sA (finProdFinEquiv.symm v).1) := by
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hN := Palette.neutral_mul_closed hgm hl hP0
  have hcm := Palette.neutral_comm_proj_ofF horth HF hgm hl hr hP0
  have hbx : ∀ i, Palette.centreBlockState u laws hn Zb i ≫ (cg • statePinA _ _ R O₀ t₀) =
      Palette.centreBlockState u laws hn Zb i := fun i => hP0.coordPt _
  have hbp : ∀ i (o : Bool), R.PointPasses (Palette.centreBlockState u laws hn Zb i)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))) :=
    fun i o => Palette.coordPt_passes hpu _ _
  have hacts := fun
      (o : Bool) k i => Palette.pinned_readX_comm_acts_ofF _ _ R O₀ HF hgm hcomm hassoc hl hcancel hpassA hc
    hadd Q₀ hQ hQ₀ (Palette.centreBlockState u laws hn Zb i) (hbx i) (hbp i) o k
  obtain ⟨hcA, hcX, hcV⟩ := cutNorms_mem_algNum hcga hsNa hca haa hcZa Dk Zb.r
  obtain ⟨sT, sF, hT, hF, hTa, hFa, hs⟩ := cutScales_exist_of_ops (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg
      hZproj cCopy cCounit (readANorm cg sN Dk)
          (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))) (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹ fun _ => 0) R
              Pl O₀ (fun i => centrePt u (Zb.z i) Dk) zr zo zs
    hidem hZproj cCounit hcc hcCopy hKK hlet hcopy (fun b i => Palette.coordPt_passes hpu _ _) zc (mul_ne_zero hsN hsD)
    (fun l => Palette.centreBlockState u laws hn Zb l)
    (fun i => Palette.centreBlockState_eq_smul_centrePt laws hn Zb hD i)
    (Palette.prodStates_blockState horth hmul hN laws hn Zb)
    (Palette.starStateR_blockState horth hmul hunit hN hNunit laws hn Zb hcm hsN)
    (Palette.starState_blockState horth hmul hunit hN hNunit laws hn Zb hcm hsN) hpassA hc hadd ha hpin hgr hadj
    (fun o k i => (hacts o k i).1) (fun o k i => (hacts o k i).2) hcX
  exact ⟨sT, sF, hT, hF, hTa, hFa, cutRQ_fields_of_blocks_ofF (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj
      cCopy cCounit (readANorm cg sN Dk)
          (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))) (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹ (cutScaleOf sT
              sF)) R Pl O₀ laws hn Zb horth hmul hunit HF hgm hl hr
    hP0 hNunit zr zo zs hsN hD hpu hcomm hassoc hcancel hpassA hc hadd ha hpin htotal hvac hcZ hzu hm Q₀ hQ hQ₀ f y hf
    hblk hsA hA hT hF hTa hFa hs hcA hcX hcV (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

include horth hmul hunit HG hgm hl hr hP0 hNunit in
/-- The same with grade factors carrying label supports. -/
theorem cutRQ_fields_at_chart (hsN : sN ≠ 0) (hD : Dk ≠ 0) (hpu : Palette.PointsPass R u)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) = cZ • 𝟙 _)
    (hm : Zb.r ≠ 0)
    (Q₀ : (statePalette _ _).homSpan (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
    (hQ : Palette.hostA _ _ Q₀ = (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.P
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.vac)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    {B : ℕ} (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : Fin Zb.r → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q))
    (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l)
    {sA : Fin D → Lab → Lab} (hsA : ∀ g h, sA (mulIdx g h) = sA h ∘ sA g)
    (hA : ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (sA t))
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    {cCopy cC : ℂ} (cCounit : ℂ) (hcc : cCopy * (cC * cC) = 1) (hcCopy : cCopy ∈ algNum)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    (zc : ∀ i, centrePt u (Zb.z i) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (Palette.stateMulA _ _)) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).hom ≫
      (R.G Z.proj ⊗ₘ R.G Z.proj) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).inv =
        cC • R.tensorPoint (centrePt u (Zb.z i) Dk) (centrePt u (Zb.z i) Dk))
    (hcga : cg ∈ algNum) (hsNa : sN ∈ algNum) (hca : c ∈ algNum) (haa : a ∈ algNum) (hcZa : cZ ∈ algNum) :
    ∃ sT sF : ℂ, sT ≠ 0 ∧ sF ≠ 0 ∧ IsAlgebraic ℚ sT ∧ IsAlgebraic ℚ sF ∧
      CutRQFields (Dp := D * (Zb.r * Zb.r))
        (cutPd Lf hdiag scale frt hr₀ hrh₀ hW₀ Z hZalg hZproj cCopy cCounit (readANorm cg sN Dk)
          (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))) (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹
          (cutScaleOf sT sF)) R Pl (recordZPointsA Z O₀ laws hn Zb zr zo zs) f
        (fun v : Fin (D * (Zb.r * Zb.r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2)
        (fun v : Fin (D * (Zb.r * Zb.r)) => sA (finProdFinEquiv.symm v).1) :=
  cutRQ_fields_at_chart_ofF (HF := HG.factors) (hsN := hsN) (hD := hD) (hpu := hpu) (hcomm := hcomm)
      (hassoc := hassoc) (hcancel := hcancel) (hpassA := hpassA) (c := c) (hc := hc) (hadd := hadd) (a := a)
      (ha := ha) (gr := gr) (hpin := hpin) (htotal := htotal) (t₁ := t₁) (hvac := hvac) (cZ := cZ) (hcZ := hcZ)
      (hzu := hzu) (hm := hm) (Q₀ := Q₀) (hQ := hQ) (hQ₀ := hQ₀) (B := B) (f := f) (y := y) (hf := hf) (hblk := hblk)
      (sA := sA) (hsA := hsA) (hA := hA) (hgr := hgr) (hadj := hadj) (hidem := hidem) (cCopy := cCopy) (cC := cC)
      (cCounit := cCounit) (hcc := hcc) (hcCopy := hcCopy) (hKK := hKK) (hlet := hlet) (hcopy := hcopy) (zc := zc)
      (hcga := hcga) (hsNa := hsNa) (hca := hca) (haa := haa) (hcZa := hcZa) (horth := horth) (hmul := hmul)
      (hunit := hunit) (hgm := hgm) (hl := hl) (hr := hr) (hP0 := hP0) (hNunit := hNunit) (O₀ := O₀) (Pl := Pl)
      (R := R) (Z := Z) (Zb := Zb) (hZalg := hZalg) (hZproj := hZproj) (hn := hn) (laws := laws) (zo := zo) (zr := zr)
      (zs := zs)

end Chart

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
