module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreSums
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeLaws

/-!
# The tags of the strand at the cut

The component `L_i R_j B_g` is nonzero exactly when `i = g . j`, and the record is `Tr(P_g L_i R_j)`
(Lemma 17.19); the tag is pinned in the fibre, and a pin need not be a map of the original palette (Lemma 17.27).

At the product points of the opened points of the code and the normalized block points, the component at the cut of
the controlled projector of the strand at a refined tag is the fibre of its tag `P_g L_i R_j` read in the range of the
letter of `A` (`cutTagA_fibre`). The tags of a grade sum to the grade reader of that grade (`cutTagA_gradeSum`), since
the block states resolve the unit on both sides, and when the grades of the tags of the code are distinct a tag is its
grade reader followed by the multiplications by the block units of its two blocks (`cutTagA_blocks`). On a typed `X`
or its dual the components at the cut vanish off the label support of the grade of their tag (`cutRQX_support`) and
are fixed by the traces of the left and the right matrix units of the two blocks of their tag (`cutRQX_blk`).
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

section Tags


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
/-- **The component at the cut of the controlled projector of the strand at a refined tag is the fibre of the tag read
in the range of the letter of `A`** (Lemma 17.19 and Theorem 17.23: the tag is pinned in the fibre). -/
theorem cutTagA_fibre_ofF (hsN : sN ≠ 0) (hD : Dk ≠ 0) {cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV ((compiledLetterIdx Lf.period).symm x))
    (w : Fin (D * (Zb.r * Zb.r))) (a b : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs))
        ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b w =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (Palette.tagA R O₀ u laws hn Zb cg w)) a b := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even)
      (hB : cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV c ∈
        (cutPalB pd).homSpan (.letter (some c)) (.tensor (.letter none) (.letter (some c)))),
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs)) ⟨_, hB⟩ a b w =
        (cutReadingB pd R).fibreMor Pl (strandConjAt pd R c hc (Palette.tagA R O₀ u laws hn Zb cg w)) a b := by
    intro c hc hB
    subst hc
    exact (cutCodeFibre_comp pd R Pl _ ⟨_, hB⟩ a b w).trans (congrArg (fun g => (cutReadingB pd R).fibreMor Pl g a b)
      (Palette.recordZReadA_pinned_tagA_ofF pd.Z laws hn Zb horth hmul hunit HF hgm hl hr hP0 hNunit zr zo zs hpassZ hsN
        hD w))
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period .even)
  rw [h_rq] at hB
  have e1 : (⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
    Subtype.ext (h_rq _)
  rw [e1]
  exact key _ cutL_even_eq hB

include horth hmul hunit HG hgm hl hr hP0 hNunit hpassZ in
/-- The same with grade factors carrying label supports. -/
theorem cutTagA_fibre (hsN : sN ≠ 0) (hD : Dk ≠ 0) {cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (readANorm cg sN Dk) cX cV ((compiledLetterIdx Lf.period).symm x))
    (w : Fin (D * (Zb.r * Zb.r))) (a b : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsA pd.Z O₀ laws hn Zb zr zo zs))
        ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b w =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (Palette.tagA R O₀ u laws hn Zb cg w)) a b :=
  cutTagA_fibre_ofF (HF := HG.factors) (hsN := hsN) (hD := hD) (cX := cX) (cV := cV) (h_rq := h_rq) (w := w) (a := a)
      (b := b) (horth := horth) (hmul := hmul) (hunit := hunit) (hgm := hgm) (hl := hl) (hr := hr) (hP0 := hP0)
      (hNunit := hNunit) (hpassZ := hpassZ) (O₀ := O₀) (Pl := Pl) (R := R) (Zb := Zb) (hn := hn) (laws := laws)
      (pd := pd) (zo := zo) (zr := zr) (zs := zs)

include horth hunit hNunit in
/-- **The tags of the strand of a grade sum to the grade reader of that grade**: the block states resolve the unit
on both sides. -/
theorem cutTagA_gradeSum (hsN : sN ≠ 0) {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) (h : Gl) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin (D * (Zb.r * Zb.r)) => tagTr (finProdFinEquiv.symm w).1 = h),
        Palette.tagA R O₀ u laws hn Zb cg w =
      Palette.gradeOf (fun t => cg • statePinA _ _ R O₀ t) tagTr h := by
  have hS : ∀ t, ∑ ij : Fin Zb.r × Fin Zb.r, (cg • statePinA _ _ R O₀ t) ≫
      Palette.lmulA _ _ R (Palette.centreBlockState u laws hn Zb ij.1) ≫
        Palette.rmulA _ _ R (Palette.centreBlockState u laws hn Zb ij.2) = cg • statePinA _ _ R O₀ t := by
    intro t
    rw [Fintype.sum_prod_type]
    simp only [← Preadditive.comp_sum]
    rw [← Preadditive.sum_comp, Palette.sum_rmulA_blockState horth hunit hNunit laws hn Zb hsN, Category.comp_id,
      Palette.sum_lmulA_blockState horth hunit hNunit laws hn Zb hsN, Category.comp_id]
  unfold Palette.gradeOf
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.symm_apply_apply]
  split_ifs with ht
  · rw [← hS t, ← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [Palette.tagA, Equiv.symm_apply_apply]
  · exact Finset.sum_const_zero

/-- **A tag of the strand is its grade reader followed by the multiplications by the block units of its blocks**
(Lemma 17.19, `P_g L_i R_j`), when the grades of the tags of the code are distinct and the block states are the
traces of the matrix units. -/
theorem cutTagA_blocks {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
    (htr : Function.Injective tagTr) {B : ℕ}
    (f : Fin Zb.r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hblk : ∀ l, ∑ p, f l p p = Palette.centreBlockState u laws hn Zb l) (w : Fin (D * (Zb.r * Zb.r))) :
    Palette.tagA R O₀ u laws hn Zb cg w =
      Palette.gradeOf (fun t => cg • statePinA _ _ R O₀ t) tagTr (tagTr (finProdFinEquiv.symm w).1) ≫
        Palette.lmulA _ _ R (∑ p, f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 p p) ≫
          Palette.rmulA _ _ R (∑ q, f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 q q) := by
  have hg : Palette.gradeOf (fun t => cg • statePinA _ _ R O₀ t) tagTr (tagTr (finProdFinEquiv.symm w).1) =
      cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1 := by
    unfold Palette.gradeOf
    refine Finset.sum_eq_single _ (fun s hs hne => absurd (htr (Finset.mem_filter.mp hs).2) hne) fun hn' =>
      (hn' (by simp)).elim
  rw [hg, hblk, hblk]
  rfl

end Tags

/-- **The field `hRQXblk` from its values at the compiled letters**: when the controlled projectors of the data at the
cut are those of the compiled letters (`cutRQc`), the components on a typed `X` or its dual are fixed by the traces of
the left and the right matrix units of the blocks `blk v` of their tag once they are at every odd compiled letter. -/
theorem cutRQX_blk_field {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (blk : Fin Dp → Blk × Blk) (cA cX cV : ℂ)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z cA cX cV ((compiledLetterIdx Lf.period).symm x))
    (hall : ∀ (o : Bool) (c : CompiledLetter Lf.period), c = .odd o →
      ∀ (hB : cutRQc _ _ pd.Z cA cX cV c ∈ (cutPalB pd).homSpan (.letter (some c))
        (.tensor (.letter none) (.letter (some c)))) (v : Fin Dp) (b b' : Lab),
      codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ b b' v =
        (∑ p, cutUnitL pd R Pl f (some c) (blk v).1 p p b b') * (∑ q, cutUnitR pd R Pl f (some c) (blk v).2 q q b b') *
          codeCompOf (cutCodeFibre pd R Pl O) ⟨_, hB⟩ b b' v)
    (o : Bool) (v : Fin Dp) (b b' : Lab) :
    codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b b'
        (Equiv.refl (Fin Dp) v) =
      (∑ p, cutUnitL pd R Pl f (cutL (.odd o)) (blk v).1 p p b b') *
        (∑ q, cutUnitR pd R Pl f (cutL (.odd o)) (blk v).2 q q b b') *
        codeCompOf (cutCodeFibre pd R Pl O) ⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ b b'
          (Equiv.refl (Fin Dp) v) := by
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period (.odd o))
  rw [h_rq] at hB
  have e1 : (⟨pd.RQ (compiledLetterIdx Lf.period (.odd o)), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
    Subtype.ext (h_rq _)
  rw [e1]
  exact hall o _ ((compiledLetterIdx Lf.period).symm_apply_apply _) hB v b b'

section Odd

variable {D m : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  (z : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
  (zr : ∀ i, z i ≫ R.G pd.Z.proj = z i)
  (zo : ∀ i j, z j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (z i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (z i) ≫ z i = R.G pd.Z.proj)

include zr zo zs in
/-- **The components at the cut of the controlled projector of a typed `X` or its dual vanish off the label support
of the grade of their tag** (Theorem 17.23: the action of the total grade on `X` composes the actions of both
factors), when the pinned grade readers of the strand have the supports of their tags and the supports compose
along the group law: the field `hRQX`. -/
theorem cutRQX_support (o : Bool)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add) (a : ℂ)
    {sh : Fin D → Lab → Lab} (hsh : ∀ g h, sh (add g h) = sh h ∘ sh g)
    (hA : ∀ t, Pl.LabelSupport (R.pinned O₀ (Palette.stateReadA _ _) t) (sh t))
    (hB : Palette.recordZReadX _ _ pd.Z o (Palette.readXNorm c a σ) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.tensor (.letter none)
        (.letter (some (CompiledLetter.odd o)))))
    (w : Fin (D * (m * m))) (b b' : Lab) (hne : b' ≠ sh (finProdFinEquiv.symm w).1 b) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w = 0 := by
  refine (cutCodeFibre_comp pd R Pl _ ⟨_, hB⟩ b b' w).trans ?_
  have hpin := Palette.recordZReadX_pinned_compX pd.Z R o O₀ z zr zo zs hpass hσ bs hbs c a w
  have hS := PointedLabels.LabelSupport.conj Pl (Palette.compX_labelSupport _ _ R bs O₀ Pl hpassA hc hadd hsh hA a o
    (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2) (Palette.rangeInclX pd.Z R o) (Palette.rangeOutX pd.Z R o)
  have h0 := GeneratedReading.fibreMor_eq_zero_of_support Pl (cutReadingB pd R) hS hne
  exact (congrArg (fun g => (cutReadingB pd R).fibreMor Pl g b b') hpin).trans h0

include zr zo zs in
/-- **The blocks of its tag absorb a component of a typed `X` or its dual at the cut** (Theorem 17.23: the output
tags specify the block and `k`; Lemma 17.19): the traces of the left and the right matrix units of the two
blocks of the tag fix the component, when the matrix units trace to the block states and the total grade readers
commute with the left and the right actions of the blocks: the values of the field `hRQXblk` at the compiled
letter. -/
theorem cutRQX_blk (o : Bool)
    (hpass : ∀ b, R.PointPasses (z b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, Palette.prodStates _ _ R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, Palette.starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, Palette.starState _ _ R (bs i) = bs i) (c a : ℂ)
    (hL3 : ∀ k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (bs i) =
      Palette.leftActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (h3 : ∀ k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (bs i) =
      Palette.splitActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    {B : ℕ} (f : Fin m → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hblk : ∀ l, ∑ p, f l p p = bs l)
    (hB : Palette.recordZReadX _ _ pd.Z o (Palette.readXNorm c a σ) ∈
      (cutPalB pd).homSpan (.letter (some (CompiledLetter.odd o))) (.tensor (.letter none)
        (.letter (some (CompiledLetter.odd o)))))
    (w : Fin (D * (m * m))) (b b' : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w =
      (∑ p, cutUnitL pd R Pl f (some (CompiledLetter.odd o)) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 p p
          b b') *
        (∑ q, cutUnitR pd R Pl f (some (CompiledLetter.odd o)) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 q q
          b b') *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' w := by
  have hL : ∑ p, cutUnitL pd R Pl f (some (CompiledLetter.odd o)) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1
      p p b b' = (cutReadingB pd R).fibreMor Pl (Palette.rangeConjX pd.Z R o
        (Palette.leftActX _ _ R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1))) b b' := by
    refine ((cutReadingB pd R).fibreMor_sum Pl Finset.univ
      (fun p => cutLetterUnitL pd R f (some (CompiledLetter.odd o))
        (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 p p) b b').symm.trans ?_
    congr 1
    change ∑ p, Palette.rangeConjX pd.Z R o
      (Palette.leftActX _ _ R o (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1 p p)) = _
    rw [Palette.rangeConjX_sum, ← Palette.leftActX_sum, hblk]
  have hR : ∑ q, cutUnitR pd R Pl f (some (CompiledLetter.odd o)) (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2
      q q b b' = (cutReadingB pd R).fibreMor Pl (Palette.rangeConjX pd.Z R o
        (Palette.splitActX _ _ R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))) b b' := by
    refine ((cutReadingB pd R).fibreMor_sum Pl Finset.univ
      (fun p => cutLetterUnitR pd R f (some (CompiledLetter.odd o))
        (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 p p) b b').symm.trans ?_
    congr 1
    change ∑ p, Palette.rangeConjX pd.Z R o
      (Palette.splitActX _ _ R o (f (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2 p p)) = _
    rw [Palette.rangeConjX_sum, ← Palette.splitActX_sum, hblk]
  have h := (Palette.recordZReadX_pinned_absorb pd.Z R o O₀ z zr zo zs hpass hσ bs hbs hbmul hbstar hbstarL c a hL3 h3
    w).1
  rw [← Palette.rangeConjX_comp] at h
  have key : (recordZReading pd.Z R).fibreMor Pl (Palette.rangeConjX pd.Z R o
        (Palette.leftActX _ _ R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1))) b b' *
      (recordZReading pd.Z R).fibreMor Pl (Palette.rangeConjX pd.Z R o
        (Palette.splitActX _ _ R o (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))) b b' *
      (recordZReading pd.Z R).fibreMor Pl ((recordZReading pd.Z R).pinned (recordZPointsOf pd.Z R O₀ z zr zo zs)
        (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) w) b b' =
      (recordZReading pd.Z R).fibreMor Pl ((recordZReading pd.Z R).pinned (recordZPointsOf pd.Z R O₀ z zr zo zs)
        (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a σ)) w) b b' := by
    rw [← (recordZReading pd.Z R).fibreMor_comp, ← (recordZReading pd.Z R).fibreMor_comp, h]
  rw [hL, hR]
  refine (cutCodeFibre_comp pd R Pl _ ⟨_, hB⟩ b b' w).trans (key.symm.trans ?_)
  congr 1
  exact (cutCodeFibre_comp pd R Pl _ ⟨_, hB⟩ b b' w).symm

include zr zo zs in
/-- **The values at the odd compiled letters of the field `hRQXblk`** at the product points of the opened points of
the code and the normalized block points (`cutRQX_blk` at every compiled letter equal to `X` or its dual). -/
theorem cutRQX_blk_all
    (hpassX : ∀ (o : Bool) b, R.PointPasses (z b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    {σ : ℂ} (hσ : σ ≠ 0) (bs : Fin m → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hbs : ∀ i, bs i = σ • z i)
    (hbmul : ∀ i j, Palette.prodStates _ _ R (bs i) (bs j) = if i = j then bs i else 0)
    (hbstar : ∀ i, Palette.starStateR _ _ R (bs i) = bs i)
    (hbstarL : ∀ i, Palette.starState _ _ R (bs i) = bs i) (c a cA cV : ℂ)
    (hL3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (bs i) =
      Palette.leftActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (h3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (bs i) =
      Palette.splitActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    {B : ℕ} (f : Fin m → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (hblk : ∀ l, ∑ p, f l p p = bs l) :
    ∀ (o : Bool) (y : CompiledLetter Lf.period), y = .odd o →
      ∀ (hB : cutRQc _ _ pd.Z cA (Palette.readXNorm c a σ) cV y ∈ (cutPalB pd).homSpan (.letter (some y))
        (.tensor (.letter none) (.letter (some y)))) (v : Fin (D * (m * m))) (b b' : Lab),
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' v =
        (∑ p, cutUnitL pd R Pl f (some y) (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).1 p p b b') *
          (∑ q, cutUnitR pd R Pl f (some y) (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).2 q q b b') *
          codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ z zr zo zs)) ⟨_, hB⟩ b b' v := by
  intro o y hy hB v b b'
  subst hy
  exact cutRQX_blk pd R Pl O₀ z zr zo zs o (hpassX o) hσ bs hbs hbmul hbstar hbstarL c a (hL3 o) (h3 o) f hblk hB v
    b b'

end Odd

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
