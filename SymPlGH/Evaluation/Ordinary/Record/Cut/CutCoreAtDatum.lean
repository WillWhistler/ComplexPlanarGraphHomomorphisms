module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTags
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreAlg
public import SymPlGH.Evaluation.Ordinary.Palette.StateXUnitComm
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCopyAlg

/-!
# The controlled projectors of the records assembly at the cut, all fields at once

Theorem 17.23 (the identity of a range is `p_T`; the total grade reader `E_k` and the two centre readers; the
output tags specify the block and `k`; the reciprocal factor is kept if a different normalization is used),
Lemmas 17.19, 17.27 and 17.29.

The fields of the records assembly at the cut that concern the controlled projectors (`CutRQFields`: the sums, the
absorption by the read projections, the scales, the commutation with the matrix units, the label support and the
blocks of the tags on a typed `X` and its dual, and the algebraic entries) hold at the product points of the opened
points of the code and the normalized block points, for controlled projectors, read projections and scales of the
data at the cut that are those of the compiled letters (`cutRQ_fields_of`).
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
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

/-- **The fields of the records assembly at the cut concerning the controlled projectors** (Lemma 17.27), at
opened points `O` of the code letter of the palette of the assembly, for the matrix units `f`, the blocks `blk` and the
label shifts `sh` of the tags. -/
structure CutRQFields {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((recordZReading pd.Z R).w (.letter none)) Dp)
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (blk : Fin Dp → Blk × Blk) (sh : Fin Dp → Lab → Lab) : Prop where
  hRQsum : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (a b : Lab),
    ∑ v, codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
      (cutFibre pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b
  hRQP : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (v : Fin Dp) (a b : Lab),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) *
        (cutFibre pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b =
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) ∧
    (cutFibre pd R Pl).map ⟨pd.RP x, pd.RP_memB x⟩ a b *
        codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v) =
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ x, pd.RQ_memB x⟩ a b (Equiv.refl (Fin Dp) v)
  hRQsq : ∀ (o : Bool) (v : Fin Dp) (a b : Lab),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) *
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) =
    pd.rqScale (compiledLetterIdx Lf.period (.odd o)) •
      codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v)
  hRQm : ∀ (x : CompiledLetter Lf.period), ActsOn x → ∀ (v : Fin Dp) (i : Blk) (p q : Fin B) (a b : Lab),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) * cutUnitL pd R Pl f (cutL x) i p q a b =
      cutUnitL pd R Pl f (cutL x) i p q a b *
        codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v) ∧
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) * cutUnitR pd R Pl f (cutL x) i p q a b =
      cutUnitR pd R Pl f (cutL x) i p q a b *
        codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period x), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v)
  hRQX : ∀ (o : Bool) (v : Fin Dp) (a b : Lab), b ≠ sh v a →
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
      (Equiv.refl (Fin Dp) v) = 0
  hRQXblk : ∀ (o : Bool) (v : Fin Dp) (a b : Lab),
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
        (Equiv.refl (Fin Dp) v) =
      (∑ p, cutUnitL pd R Pl f (cutL (.odd o)) (blk v).1 p p a b) *
        (∑ q, cutUnitR pd R Pl f (cutL (.odd o)) (blk v).2 q q a b) *
        codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
          (Equiv.refl (Fin Dp) v)
  hRQalg : ∀ (x : Fin (Fintype.card (CompiledLetter Lf.period))) (i j), IsAlgebraic ℚ (pd.RQ x i j)
  hScale : ∀ x, pd.rqScale x ≠ 0
  hScaleA : pd.rqScale (compiledLetterIdx Lf.period .even) = 1
  hScaleAlg : ∀ x, IsAlgebraic ℚ (pd.rqScale x)

/-- **The field `hRQX` from its values at the odd compiled letters.** -/
theorem cutRQX_field {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    (sh : Fin Dp → Lab → Lab) (cA cX cV : ℂ)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hall : ∀ (o : Bool) (c : CompiledLetter Lf.period), c = .odd o →
      ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c)))) (v : Fin Dp) (a b : Lab), b ≠ sh v a →
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ a b v = 0)
    (o : Bool) (v : Fin Dp) (a b : Lab) (hne : b ≠ sh v a) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ a b
      (Equiv.refl (Fin Dp) v) = 0 := by
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  have e1 : (⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
    Subtype.ext (h_rq _)
  rw [e1]
  exact hall o _ ((compiledLetterIdx Lf.period).symm_apply_apply _) hB v a b hne

section All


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
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G pd.Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk =
    R.G pd.Z.proj)
  (hpassZ : ∀ j, R.PointPasses (centrePt u (Zb.z j) Dk)
    (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))))

include horth hmul hunit HF hgm hl hr hP0 hNunit hpassZ in
/-- **The fields of the records assembly at the cut concerning the controlled projectors hold** (Lemma 17.27)
at the product points of the opened points of the code and the normalized block points, for the controlled
projectors, read projections and scales of the compiled letters, under the facts of the reading at the cut on the
neutral points, the block states, the grade readers, the code and the vacuum. -/
theorem cutRQ_fields_of_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0)
    (hpassX : ∀ (o : Bool) b, R.PointPasses (centrePt u (Zb.z b) Dk)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0)
    (bs : Fin Zb.r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • centrePt u (Zb.z i) Dk)
    (hbmul : ∀ i j, Palette.prodStates _ _ R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, Palette.starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, Palette.starState _ _ R (bs i) = bs i) (hbsum : ∑ i, bs i = unitReadA _ _ R)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add)
    {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) = cZ • 𝟙 _)
    (hm : Zb.r ≠ 0)
    (hL3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (bs i) =
      Palette.leftActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (h3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (bs i) =
      Palette.splitActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    {B : ℕ} (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : Fin Zb.r → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q))
    (hblk : ∀ l, ∑ p, f l p p = bs l)
    (hEL : ∀ (o : Bool) k i p q, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (f i p q) =
      Palette.leftActX _ _ R o (f i p q) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ (o : Bool) k i p q, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (f i p q) =
      Palette.splitActX _ _ R o (f i p q) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i p q, Palette.prodStates _ _ R (bs j) (f i p q) = Palette.prodStates _ _ R (f i p q) (bs j))
    {sA : Fin D → Lab → Lab} (hsA : ∀ g h, sA (add g h) = sA h ∘ sA g)
    (hA : ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (sA t))
    {sT sF : ℂ} (hT : sT ≠ 0) (hF : sF ≠ 0) (hTa : IsAlgebraic ℚ sT) (hFa : IsAlgebraic ℚ sF)
    (hs : ∀ (o : Bool) t (a' b' : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t *
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t =
      cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t)
    (hcA : readANorm cg sN Dk ∈ algNum) (hcX : Palette.readXNorm c a σ ∈ algNum)
    (hcV : (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (readANorm cg sN Dk) (Palette.readXNorm c a σ)
      (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹ ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) :
    CutRQFields (Dp := D * (Zb.r * Zb.r)) pd R Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs) f
      (fun v : Fin (D * (Zb.r * Zb.r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2)
      (fun v : Fin (D * (Zb.r * Zb.r)) => sA (finProdFinEquiv.symm v).1) where
  hRQsum := cutRQ_sum_field pd R Pl _ _ _ _ h_rq hRP fun y hB hP a' b' =>
    cutRQ_sum_all_ofF pd R Pl O₀ laws hn Zb horth hmul hunit HF hgm hl hr hP0 hNunit zr zo zs hpassZ hsN hD hpassX hσ bs
      hbs hbstar hbstarL hbsum hpassA hc hadd ha hpin htotal hvac hcZ hzu hm y hB hP a' b'
  hRQP := cutRQ_projR_field pd R Pl _ _ _ _ h_rq hRP fun y hB hP t a' b' =>
    cutRQ_projR_all pd R Pl O₀ laws hn Zb zr zo zs hpassX hσ bs hbs hbmul hbstar hbstarL hbsum hpassA hc hadd _ a _ y
      hB hP t a' b'
  hRQsq := cutRQ_sq_field pd R Pl _ _ _ _ (cutScaleOf sT sF) h_rq hsc
    (cutRQ_sq_hall pd R Pl _ (barePlain _) _ _ _ sT sF hs)
  hRQm := cutRQ_comm_field pd R Pl _ f _ _ _ h_rq fun x' hy hB t i p q a' b' =>
    cutRQ_comm_all_ofF pd R Pl O₀ laws hn Zb horth hmul hunit HF hgm hl hr hP0 hNunit zr zo zs hpassZ hsN hD hpassX hσ
      bs
      hbs hbstar hbstarL c a _ f y hf hEL hER hcent x' hy hB t i p q a' b'
  hRQX := cutRQX_field pd R Pl _ _ _ _ _ h_rq fun o y hy hB v a' b' hne => by
    subst hy
    exact cutRQX_support pd R Pl O₀ (fun i => centrePt u (Zb.z i) Dk) zr zo zs o (hpassX o) hσ bs hbs hpassA hc hadd a
      hsA hA hB v a' b' hne
  hRQXblk := cutRQX_blk_field pd R Pl _ f _ _ _ _ h_rq
    (cutRQX_blk_all pd R Pl O₀ (fun i => centrePt u (Zb.z i) Dk) zr zo zs hpassX hσ bs hbs hbmul hbstar hbstarL c a
      _ _ hL3 h3 f hblk)
  hRQalg := cutRQ_alg_field pd h_rq hcA hcX hcV
  hScale := cutScale_ne_zero hT hF hsc
  hScaleA := cutScale_even hsc
  hScaleAlg := cutScale_alg hTa hFa hsc

end All

section Scales

variable {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)

include zr zo zs in
/-- **The scales of the components on a typed `X` and on its dual** (Theorem 17.23: the reciprocal factor is kept): one
nonzero algebraic scale for each (`recordZReadX_codeComp_scale` at both odd letters), in the form of the hypothesis
`hs` of `cutRQ_fields_of`. -/
theorem cutScales_exist
    (copy : (recordZPalette _ _ pd.Z).homSpan (.letter none) (.tensor (.letter none) (.letter none)))
    (hcopyLit : ∀ i, (recordZPointsOf pd.Z R O₀ z zr zo zs).pt i ≫ (recordZReading pd.Z R).G copy =
      (λ_ (𝟙_ _)).inv ≫ ((recordZPointsOf pd.Z R O₀ z zr zo zs).pt i ⊗ₘ (recordZPointsOf pd.Z R O₀ z zr zo zs).pt i) ≫
        ((recordZReading pd.Z R).e (.letter none) (.letter none)).inv)
    (hpass : ∀ (o : Bool) b, R.PointPasses (z b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, Palette.prodStates _ _ R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, Palette.starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, Palette.starState _ _ R (bs i) = bs i)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add)
    {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hL3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (bs i) =
      Palette.leftActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (h3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (bs i) =
      Palette.splitActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hfin : ∀ o : Bool, SymPlGH.Evaluation.Frames.FinitePowerRays
      (GeneratedReading.codeBlockH copy (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ))).1)
    (halg : ∀ (o : Bool) i j,
      (GeneratedReading.codeBlockH copy (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ))).1 i j ∈
        algNum) :
    ∃ sT sF : ℂ, sT ≠ 0 ∧ sF ≠ 0 ∧ IsAlgebraic ℚ sT ∧ IsAlgebraic ℚ sF ∧ ∀ (o : Bool) t (a' b' : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) (barePlain _))
          (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t *
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) (barePlain _))
          (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t =
      cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) (barePlain _))
          (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t := by
  obtain ⟨sT, hT, hTa, hTs⟩ := Palette.recordZReadX_codeComp_scale pd.Z R true O₀ z zr zo zs Pl (barePlain _) copy
    hcopyLit (hpass true) hσ bs hbs hbmul hbstar hbstarL hpassA hc hadd ha hpin hgr hadj (hL3 true) (h3 true)
    (hfin true) (halg true)
  obtain ⟨sF, hF, hFa, hFs⟩ := Palette.recordZReadX_codeComp_scale pd.Z R false O₀ z zr zo zs Pl (barePlain _) copy
    hcopyLit (hpass false) hσ bs hbs hbmul hbstar hbstarL hpassA hc hadd ha hpin hgr hadj (hL3 false) (h3 false)
    (hfin false) (halg false)
  refine ⟨sT, sF, hT, hF, hTa, hFa, fun o => ?_⟩
  cases o
  · exact hFs
  · exact hTs

include zr zo zs in
/-- **The scales of the components on a typed `X` and on its dual from the code maps of the record** (Lemma 17.27):
the copy of the record code letter normalized by `cCopy * cZ ^ 2 = 1` copies the product points
(`productPoints_hcopy`), its code blocks with the controlled projectors of the odd strands have algebraic entries
(`recordZCopy_mem_algNum`, `recordZReadX_mem_algNum`) and powers with finitely many rays
(`recordZPalette_rays_finite_statePZ`), so `cutScales_exist` applies. -/
theorem cutScales_exist_of_ops
    (hidem : (Palette.statePZ _ _).1 * (Palette.statePZ _ _).1 =
      (Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)).1)
    (hZp : pd.Z.proj = Palette.statePZ (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))
    {cCopy cZ : ℂ} (cCounit : ℂ) (hcc : cCopy * (cZ * cZ) = 1) (hcCopy : cCopy ∈ algNum)
    (hKK : Palette.CodePassLiteral _ _ R O₀)
    (hlet : ∀ y, Palette.PassLiteral _ _ R O₀ (.letter (some y)) (Palette.stateCodePassage _ _ (.letter (some y))))
    (hcopy : Palette.CopyPassLiteral _ _ R O₀)
    (zp : ∀ b i, R.PointPasses (z i) (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) b)))
    (zc : ∀ i, z i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (R.G (Palette.stateMulA _ _)) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).hom ≫
      (R.G pd.Z.proj ⊗ₘ R.G pd.Z.proj) ≫
      (R.e (Word.letter (some CompiledLetter.even)) (Word.letter (some CompiledLetter.even))).inv =
        cZ • R.tensorPoint (z i) (z i))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, Palette.prodStates _ _ R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, Palette.starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, Palette.starState _ _ R (bs i) = bs i)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add)
    {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (hadj : ∀ g, (DaggerKaroubi.monoidalDagger d).adjoint (gr g) = gr g)
    (hL3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (bs i) =
      Palette.leftActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (h3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (bs i) =
      Palette.splitActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcX : Palette.readXNorm c a σ ∈ algNum) :
    ∃ sT sF : ℂ, sT ≠ 0 ∧ sF ≠ 0 ∧ IsAlgebraic ℚ sT ∧ IsAlgebraic ℚ sF ∧ ∀ (o : Bool) t (a' b' : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) (barePlain _))
          (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t *
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) (barePlain _))
          (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t =
      cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ z zr zo zs) (barePlain _))
          (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) a' b' t := by
  have hPz : ∀ i j, pd.Z.proj.1 i j ∈ algNum := fun i j => by
    rw [hZp]
    exact mem_algNum.mpr (Palette.statePZ_algebraic _ _ hidem i j)
  have hcopyLit : ∀ k, (recordZPointsOf pd.Z R O₀ z zr zo zs).pt k ≫
      (recordZReading pd.Z R).G (Palette.recordZCodeOps _ _ pd.Z cCopy cCounit).copyH =
      (λ_ (𝟙_ _)).inv ≫ ((recordZPointsOf pd.Z R O₀ z zr zo zs).pt k ⊗ₘ (recordZPointsOf pd.Z R O₀ z zr zo zs).pt k) ≫
        ((recordZReading pd.Z R).e (.letter none) (.letter none)).inv := fun k =>
    R.rangePoint_copy (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z)
      (Palette.productPoints_projK pd.Z R O₀ z zr k) _
      (Palette.productPoints_hcopy pd.Z R O₀ z cCounit hcc zr hKK hlet hcopy zp zc k)
  exact cutScales_exist pd R Pl O₀ z zr zo zs _ hcopyLit (fun o b => zp _ b) hσ bs hbs hbmul hbstar hbstarL hpassA
    hc hadd ha hpin hgr hadj hL3 h3
    (fun o => Palette.codeBlockH_finitePowerRays _ _ (Palette.recordZCodeOps _ _ pd.Z cCopy cCounit).copy_real
      (Palette.recordZReadX_real _ _ pd.Z o _) (Palette.recordZPalette_rays_finite pd.Z pd.hPz _ _))
    (fun o => Palette.codeBlockH_mem_algNum _ _ (Palette.recordZCopy_mem_algNum _ _ pd.Z pd.hZalg hPz hcCopy cCounit)
      (Palette.recordZReadX_mem_algNum pd.Z pd.hZalg o hcX))

/-- **The normalizations of the controlled projectors at the cut are algebraic** (Lemma 17.29)
when the constants they are made of are: the square root of the size of a block is algebraic. -/
theorem cutNorms_mem_algNum {cg sN c a cZ : ℂ} (hcg : cg ∈ algNum) (hsN : sN ∈ algNum) (hc : c ∈ algNum)
    (ha : a ∈ algNum) (hcZ : cZ ∈ algNum) (Dk r : ℕ) :
    readANorm cg sN Dk ∈ algNum ∧ Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ)) ∈ algNum ∧
      (cZ * cZ * ((r : ℂ) * r))⁻¹ ∈ algNum := by
  have hD : ((Real.sqrt Dk : ℝ) : ℂ) ∈ algNum :=
    sqrt_mem_algNum (Nat.cast_nonneg Dk) (by rw [Complex.ofReal_natCast]; exact natCast_mem_algNum Dk)
  have hs : star (sN * ((Real.sqrt Dk : ℝ) : ℂ)) ∈ algNum :=
    SymPlGH.Evaluation.Odd.Overlap.ShiftClock.star_mem_algNum (mul_mem hsN hD)
  refine ⟨mul_mem (mul_mem hcg hs) hs, mul_mem (mul_mem (inv_mem (mul_mem hc (_root_.pow_mem ha 2))) hs) hs, ?_⟩
  exact inv_mem (mul_mem (mul_mem hcZ hcZ) (mul_mem (natCast_mem_algNum r) (natCast_mem_algNum r)))

end Scales

section Blocks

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
  (zr : ∀ i, centrePt u (Zb.z i) Dk ≫ R.G pd.Z.proj = centrePt u (Zb.z i) Dk)
  (zo : ∀ i j, centrePt u (Zb.z j) Dk ≫ (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) =
    if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (centrePt u (Zb.z i) Dk) ≫ centrePt u (Zb.z i) Dk =
    R.G pd.Z.proj)

include horth hmul hgm hl hP0 in
/-- **The block states are central against the points of the neutral part.** -/
theorem blockState_central (hsN : sN ≠ 0) (l : Fin Zb.r) (x : Fin k → ℂ) :
    Palette.prodStates _ _ R (Palette.centreBlockState u laws hn Zb l) (coordPt u x) =
      Palette.prodStates _ _ R (coordPt u x) (Palette.centreBlockState u laws hn Zb l) := by
  have hN := Palette.neutral_mul_closed hgm hl hP0
  unfold Palette.centreBlockState
  rw [Palette.prodStates_coordPt horth hmul hN, Palette.prodStates_coordPt horth hmul hN, vecTensor_smul_left,
    vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, Palette.centreBlockCoord_central laws hn Zb hsN l x]

include horth hmul hunit HF hgm hl hr hP0 hNunit in
/-- **The fields of the records assembly at the cut concerning the controlled projectors hold at the block states**
(Lemma 17.27): `cutRQ_fields_of` with the blocks of the coordinate algebra of the neutral part as the block
states, their commutation with the total grade readers from Lemma 17.8 (`pinned_readX_comm_acts`,
`pinned_readX_comm_coordPt`), at a map `Q₀` of the strand with host `P_0` reading as the neutral grade factor. -/
theorem cutRQ_fields_of_blocks_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0) (hpu : Palette.PointsPass R u)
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
    {sT sF : ℂ} (hT : sT ≠ 0) (hF : sF ≠ 0) (hTa : IsAlgebraic ℚ sT) (hFa : IsAlgebraic ℚ sF)
    (hs : ∀ (o : Bool) t (a' b' : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))))
          a' b' t *
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))))
          a' b' t =
      cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ))))
          a' b' t)
    (hcA : readANorm cg sN Dk ∈ algNum) (hcX : Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ)) ∈ algNum)
    (hcV : (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹ ∈ algNum)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (readANorm cg sN Dk) (Palette.readXNorm c a (sN * ((Real.sqrt Dk : ℝ) : ℂ)))
      (cZ * cZ * ((Zb.r : ℂ) * Zb.r))⁻¹ ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) :
    CutRQFields (Dp := D * (Zb.r * Zb.r)) pd R Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs) f
      (fun v : Fin (D * (Zb.r * Zb.r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2)
      (fun v : Fin (D * (Zb.r * Zb.r)) => sA (finProdFinEquiv.symm v).1) := by
  have hN := Palette.neutral_mul_closed hgm hl hP0
  have hcm := Palette.neutral_comm_proj_ofF horth HF hgm hl hr hP0
  have hsD : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  have hbx : ∀ i, Palette.centreBlockState u laws hn Zb i ≫ (cg • statePinA _ _ R O₀ t₀) =
      Palette.centreBlockState u laws hn Zb i := fun i => hP0.coordPt _
  have hbp : ∀ i (o : Bool), R.PointPasses (Palette.centreBlockState u laws hn Zb i)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))) :=
    fun i o => Palette.coordPt_passes hpu _ _
  have hacts := fun
      (o : Bool) k i => Palette.pinned_readX_comm_acts_ofF _ _ R O₀ HF hgm hcomm hassoc hl hcancel hpassA hc
    hadd Q₀ hQ hQ₀ (Palette.centreBlockState u laws hn Zb i) (hbx i) (hbp i) o k
  have hunits := fun
      (o : Bool) => Palette.pinned_readX_comm_coordPt_ofF _ _ R O₀ HF hgm hcomm hassoc hl hcancel hpassA hc
    hadd Q₀ hQ hQ₀ hpu hP0 f y hf o
  exact cutRQ_fields_of_ofF pd R Pl O₀ laws hn Zb horth hmul hunit HF hgm hl hr hP0 hNunit zr zo zs
    (fun j => Palette.coordPt_passes hpu _ _) hsN hD (fun o b => Palette.coordPt_passes hpu _ _)
    (mul_ne_zero hsN hsD) (fun l => Palette.centreBlockState u laws hn Zb l)
    (fun i => Palette.centreBlockState_eq_smul_centrePt laws hn Zb hD i)
    (Palette.prodStates_blockState horth hmul hN laws hn Zb)
    (Palette.starStateR_blockState horth hmul hunit hN hNunit laws hn Zb hcm hsN)
    (Palette.starState_blockState horth hmul hunit hN hNunit laws hn Zb hcm hsN)
    (Palette.sum_blockState horth hunit hNunit laws hn Zb hsN) hpassA hc hadd ha hpin htotal hvac hcZ hzu hm
    (fun o k i => (hacts o k i).1) (fun o k i => (hacts o k i).2) f y hf hblk
    (fun o => (hunits o).1) (fun o => (hunits o).2)
    (fun j i p q => by rw [hf]; exact blockState_central R O₀ laws hn Zb horth hmul hgm hl hP0 hsN j _)
    hsA hA hT hF hTa hFa hs hcA hcX hcV h_rq hRP hsc

end Blocks

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
