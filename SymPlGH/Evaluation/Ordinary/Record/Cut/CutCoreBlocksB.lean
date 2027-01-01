module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreAtDatum
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreCups
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZTagsB

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tags and the controlled projectors at the cut at block data

Lemmas 17.27 and 17.16. The facts of the records
assembly at the cut about the tags of `A` and the controlled projectors hold for block data of the neutral part
(`CentreBlockData`) as for the block units of an ordinary coordinate algebra: the tags slide through the COPY cup to
the partner tags (`Palette.tagB_cup_slide`), the component of the controlled projector of `A` at a refined tag is the
fibre of the tag (`cutTagB_fibre`), the tags of a grade sum to its grade reader (`cutTagB_gradeSum`), the components
sum to the fibres of the read projections and commute with the matrix units (`cutRQ_sum_all_ofB`,
`cutRQ_comm_all_ofB`, `cutRQ_projR_allB`), and the fields of the controlled projectors hold
(`cutRQ_fields_of_ofB`, `cutRQ_fields_of_blocks_ofB`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

open SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents in
attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words)} {D : ℕ}
  {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) (R.w (Word.letter (none : PLetter L.period))) D}
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {cg : ℂ} (horth : PointsOrth R u)
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA P words R O t₀) (mulReadA P words R))
  (hNunit : unitReadA P words R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA P words R)
  {r : ℕ} {bs zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))} {cb : ℂ}
  (Bd : CentreBlockData P words R u bs zp cb)

include horth HF hgm hl hr hP0 hNunit Bd in
/-- **The tags at block data slide through the COPY cup of the strand to the partner tags**
(Lemma 17.19 and Theorem 17.23): the tag of `(g, (i, j))` on the first leg is the tag of
`(g⁻¹, (j, i))` on the second, for an inverse of the
grades of the graded product. -/
theorem tagB_cup_slide (inv : Fin D → Fin D) (hinv : ∀ h k, mulIdx h k = t₀ ↔ inv h = k)
    (hinvol : Function.Involutive inv) (w w' : Fin (D * (r * r)))
    (h1 : (finProdFinEquiv.symm w').1 = inv (finProdFinEquiv.symm w).1)
    (h2 : finProdFinEquiv.symm (finProdFinEquiv.symm w').2 = (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).swap) :
    (unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA P words R)) ≫
        (tagB R O bs cg w ▷ R.w αA) =
      (unitReadA P words R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA P words R)) ≫
        (R.w αA ◁ tagB R O bs cg w') := by
  have hη : unitReadA P words R ≫ (cg • statePinA P words R O t₀) = unitReadA P words R := by
    exact hP0.of_proj hNunit
  unfold tagB
  rw [h1, h2]
  exact cupA_tagShape_slide P words R (fun t => cg • statePinA P words R O t) mulIdx t₀ inv HF.adj HF.orth HF.total
    hgm hη hinv hinvol _ _ _ (Bd.rmulA_adjoint _) (Bd.lmulA_adjoint _)
    (blockState_comm_gradeB horth HF hgm hl hr hP0 Bd _ _).1 (blockState_comm_gradeB horth HF hgm hl hr hP0 Bd _ _).2

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  recordZReadA recordZReadA_real recordZReadVac recordZReadVac_real recordZPointsOf PointsOrth
  MulCoords UnitCoords GradedMulR statePinA unitReadA productPoints stateCodeVacuum GradeFactorsA CentreBlockData)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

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
  {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ} {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {r : ℕ} {bs zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))} {cb : ℂ}
  (Bd : CentreBlockData _ _ R u bs zp cb)
  (zr : ∀ i, zp i ≫ R.G pd.Z.proj = zp i)
  (zo : ∀ i j, zp j ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = if i = j then 𝟙 _ else 0)
  (zs : ∑ i, (DaggerKaroubi.monoidalDagger d).adjoint (zp i) ≫ zp i = R.G pd.Z.proj)
  (hpassZ : ∀ j, R.PointPasses (zp j)
    (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some CompiledLetter.even))))

/-- **The fields of the records assembly at the cut concerning the controlled projectors, without the label support
of the components of the odd letters** (Lemma 17.27): over the labels of the pairs of a fermion the support of a
component of an odd letter is a pair of labels, stated separately. -/
structure CutRQFieldsB {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((recordZReading pd.Z R).w (.letter none)) Dp)
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (blk : Fin Dp → Blk × Blk) : Prop where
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

/-- The fields without the label support of the odd components. -/
theorem CutRQFields.toB {Dp : ℕ}
    {O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((recordZReading pd.Z R).w (.letter none)) Dp}
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    {f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    {blk : Fin Dp → Blk × Blk} {sh : Fin Dp → Lab → Lab} (F : CutRQFields pd R Pl O f blk sh) :
    CutRQFieldsB pd R Pl O f blk :=
  ⟨F.hRQsum, F.hRQP, F.hRQsq, F.hRQm, F.hRQXblk, F.hRQalg, F.hScale, F.hScaleA, F.hScaleAlg⟩

include horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ

/-- **The component at the cut of the controlled projector of the strand at a refined tag is the fibre of the tag read
in the range of the letter of `A`** (Lemma 17.19 and Theorem 17.23: the tag is pinned in the fibre). -/
theorem cutTagB_fibre {cX cV : ℂ}
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (Palette.readBNorm cg cb) cX cV ((compiledLetterIdx Lf.period).symm x))
    (w : Fin (D * (r * r))) (a b : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs))
        ⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ a b w =
      (cutReadingB pd R).fibreMor Pl (strandConj pd R (Palette.tagB R O₀ bs cg w)) a b := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .even)
      (hB : cutRQc _ _ pd.Z (Palette.readBNorm cg cb) cX cV c ∈
        (cutPalB pd).homSpan (.letter (some c)) (.tensor (.letter none) (.letter (some c)))),
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a b w =
        (cutReadingB pd R).fibreMor Pl (strandConjAt pd R c hc (Palette.tagB R O₀ bs cg w)) a b := by
    intro c hc hB
    subst hc
    exact (cutCodeFibre_comp pd R Pl _ ⟨_, hB⟩ a b w).trans (congrArg (fun g => (cutReadingB pd R).fibreMor Pl g a b)
      (Palette.recordZReadA_pinned_tagB pd.Z Bd zr zo zs hpassZ w))
  have hB := pd.RQ_memB (compiledLetterIdx Lf.period .even)
  rw [h_rq] at hB
  have e1 : (⟨pd.RQ (compiledLetterIdx Lf.period .even), pd.RQ_memB _⟩ : (cutPalB pd).homSpan _ _) = ⟨_, hB⟩ :=
    Subtype.ext (h_rq _)
  rw [e1]
  exact key _ cutL_even_eq hB

/-- **The tags of the strand of a grade sum to the grade reader of that grade**: the block states resolve the unit
on both sides. -/
theorem cutTagB_gradeSum {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) (h : Gl) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin (D * (r * r)) => tagTr (finProdFinEquiv.symm w).1 = h),
        Palette.tagB R O₀ bs cg w =
      Palette.gradeOf (fun t => cg • statePinA _ _ R O₀ t) tagTr h := by
  have hS : ∀ t, ∑ ij : Fin r × Fin r, (cg • statePinA _ _ R O₀ t) ≫
      Palette.lmulA _ _ R (bs ij.1) ≫
        Palette.rmulA _ _ R (bs ij.2) = cg • statePinA _ _ R O₀ t := by
    intro t
    rw [Fintype.sum_prod_type]
    simp only [← Preadditive.comp_sum]
    rw [← Preadditive.sum_comp, Bd.sum_rmulA, Category.comp_id,
      Bd.sum_lmulA, Category.comp_id]
  unfold Palette.gradeOf
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.symm_apply_apply]
  split_ifs with ht
  · rw [← hS t, ← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [Palette.tagB, Equiv.symm_apply_apply]
  · exact Finset.sum_const_zero

/-- **The components at the cut of the controlled projector of the strand sum to the fibre of its read projection**
(Theorem 17.23: the constant of the reader is chosen so that capping by the code counit gives the identity): the
field `hRQsum` on `A`. -/
theorem cutRQ_sum_even_ofB
    (hB : recordZReadA _ _ pd.Z (Palette.readBNorm cg cb) ∈
      (cutPalB pd).homSpan (.letter (some CompiledLetter.even)) (.tensor (.letter none)
        (.letter (some CompiledLetter.even))))
    (hP : cutReadProj pd.Z CompiledLetter.even ∈
      (cutPalB pd).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
    (a b : Lab) :
    ∑ w, codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a b w =
      (cutFibre pd R Pl).map ⟨_, hP⟩ a b := by
  rw [show (cutFibre pd R Pl).map ⟨_, hP⟩ a b = 1 from cutFibre_map_one pd R Pl _ hP a b]
  exact cutCodeFibre_sum_of_record pd R Pl _ (barePlain _) _ hB (recordZReadA_real _ _ pd.Z _).mem a b
    (Palette.recordZReadA_codeComp_sumB pd.Z HF Bd zr zo zs hpassZ
      (barePlain _) a b)

/-- **The components at the cut of the controlled projector of the strand commute with the matrix
units** (Lemmas 17.19 and 17.27) when the units are combinations of the points of the neutral part:
the field `hRQm` on `A`. -/
theorem cutRQ_comm_even_ofB
    (hB : recordZReadA _ _ pd.Z (Palette.readBNorm cg cb) ∈
      (cutPalB pd).homSpan (.letter (some CompiledLetter.even)) (.tensor (.letter none)
        (.letter (some CompiledLetter.even))))
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (x : Blk → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q_, f i p q_ = coordPt u (x i p q_))
    (w : Fin (D * (r * r))) (i : Blk) (p q_ : Fin B) (a b : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a b w *
        cutUnitL pd R Pl f (some CompiledLetter.even) i p q_ a b =
      cutUnitL pd R Pl f (some CompiledLetter.even) i p q_ a b *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a b w ∧
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a b w *
        cutUnitR pd R Pl f (some CompiledLetter.even) i p q_ a b =
      cutUnitR pd R Pl f (some CompiledLetter.even) i p q_ a b *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a b w := by
  have hpin : (cutReadingB pd R).pinned (recordZPointsOf pd.Z R O₀ zp zr zo zs) ⟨_, hB⟩ w =
      Palette.rangeConjA pd.Z R (Palette.tagB R O₀ bs cg w) :=
    Palette.recordZReadA_pinned_tagB pd.Z Bd zr zo zs hpassZ
      w
  refine ⟨GeneratedReading.codeCompOf_openedCodeFibre_comm Pl (cutReadingB pd R) _ (cutPlain pd R Pl) ⟨_, hB⟩ w
      (Palette.rangeConjA pd.Z R (Palette.lmulA _ _ R (f i p q_))) ?_ a b _ rfl,
    GeneratedReading.codeCompOf_openedCodeFibre_comm Pl (cutReadingB pd R) _ (cutPlain pd R Pl) ⟨_, hB⟩ w
      (Palette.rangeConjA pd.Z R (Palette.rmulA _ _ R (f i p q_))) ?_ a b _ rfl⟩
  · rw [hpin]
    refine (Palette.rangeConjA_comp (Z := pd.Z) (R := R) _ _).trans
      ((congrArg (Palette.rangeConjA pd.Z R) ?_).trans (Palette.rangeConjA_comp (Z := pd.Z) (R := R) _ _).symm)
    rw [hf]
    exact Palette.tagB_comm_lmulA horth HF hgm hl hr hP0 Bd w (x i p q_)
  · rw [hpin]
    refine (Palette.rangeConjA_comp (Z := pd.Z) (R := R) _ _).trans
      ((congrArg (Palette.rangeConjA pd.Z R) ?_).trans (Palette.rangeConjA_comp (Z := pd.Z) (R := R) _ _).symm)
    rw [hf]
    exact Palette.tagB_comm_rmulA horth HF hgm hl hr hP0 Bd w (x i p q_)

/-- **The components at the cut of the controlled projector of every compiled letter sum to the fibre of its read
projection** (Lemma 17.27), at the product points of the opened points of the code and the normalized block points:
the values at the compiled letters of the field `hRQsum`. -/
theorem cutRQ_sum_all_ofB
    (hpassX : ∀ (o : Bool) b, R.PointPasses (zp b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hcb : cb ≠ 0)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add)
    {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = cZ • 𝟙 _)
    (hm : r ≠ 0) (y : CompiledLetter Lf.period)
    (hB : cutRQc _ _ pd.Z (Palette.readBNorm cg cb) (Palette.readXNorm c a cb) (cZ * cZ * ((r : ℂ) * r))⁻¹ y ∈
      (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hP : cutReadProj pd.Z y ∈ (cutPalB pd).homSpan (.letter (some y)) (.letter (some y))) (a' b' : Lab) :
    ∑ t, codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t =
      (cutFibre pd R Pl).map ⟨_, hP⟩ a' b' := by
  cases y with
  | even =>
    exact cutRQ_sum_even_ofB pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ
      hB hP a' b'
  | odd o =>
    exact cutRQ_sum_odd pd R Pl O₀ zp zr zo zs o (hpassX o) hcb bs Bd.smul Bd.fixR
      Bd.fixL Bd.sum hpassA hc hadd ha hpin htotal hB hP a' b'
  | line r s =>
    exact cutRQ_sum_line pd R Pl O₀ zp zr zo zs r s hvac hcZ hzu hm hB hP a' b'

/-- **The fibre of the read projection of every compiled letter absorbs its components at the cut on both sides**
(Lemma 17.27): the values at the compiled letters of the field `hRQP`. -/
theorem cutRQ_projR_allB
    (hpassX : ∀ (o : Bool) b, R.PointPasses (zp b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hcb : cb ≠ 0)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add)
    (cA a cV : ℂ) (y : CompiledLetter Lf.period)
    (hB : cutRQc _ _ pd.Z cA (Palette.readXNorm c a cb) cV y ∈
      (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (hP : cutReadProj pd.Z y ∈ (cutPalB pd).homSpan (.letter (some y)) (.letter (some y)))
    (t : Fin (D * (r * r))) (a' b' : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t *
        (cutFibre pd R Pl).map ⟨_, hP⟩ a' b' =
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t ∧
    (cutFibre pd R Pl).map ⟨_, hP⟩ a' b' *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t =
      codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t := by
  cases y with
  | even => exact cutRQ_projR_one pd R Pl _ _ rfl hP t a' b'
  | odd o =>
    exact cutRQ_projR_odd pd R Pl O₀ zp zr zo zs o (hpassX o) hcb bs Bd.smul Bd.mul Bd.fixR
      Bd.fixL Bd.sum hpassA hc hadd a hB hP t a' b'
  | line r s => exact cutRQ_projR_one pd R Pl _ _ rfl hP t a' b'

/-- **The components at the cut of the controlled projector of every compiled letter acting on the matrix units
commute with the units** (Lemmas 17.19 and 17.27): the values at the compiled letters of the field `hRQm`. -/
theorem cutRQ_comm_all_ofB
    (hpassX : ∀ (o : Bool) b, R.PointPasses (zp b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hcb : cb ≠ 0)
    (c a cV : ℂ)
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (x : Blk → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q_, f i p q_ = coordPt u (x i p q_))
    (hEL : ∀ (o : Bool) k i p q_, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (f i p q_) =
      Palette.leftActX _ _ R o (f i p q_) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ (o : Bool) k i p q_, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (f i p q_) =
      Palette.splitActX _ _ R o (f i p q_) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i p q_, Palette.prodStates _ _ R (bs j) (f i p q_) = Palette.prodStates _ _ R (f i p q_) (bs j))
    (y : CompiledLetter Lf.period) (hy : ActsOn y)
    (hB : cutRQc _ _ pd.Z (Palette.readBNorm cg cb) (Palette.readXNorm c a cb) cV y ∈
      (cutPalB pd).homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y))))
    (t : Fin (D * (r * r))) (i : Blk) (p q_ : Fin B) (a' b' : Lab) :
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t *
        cutUnitL pd R Pl f (some y) i p q_ a' b' =
      cutUnitL pd R Pl f (some y) i p q_ a' b' *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t ∧
    codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t *
        cutUnitR pd R Pl f (some y) i p q_ a' b' =
      cutUnitR pd R Pl f (some y) i p q_ a' b' *
        codeCompOf (cutCodeFibre pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)) ⟨_, hB⟩ a' b' t := by
  cases y with
  | even =>
    exact cutRQ_comm_even_ofB pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ
      hB f x hf t i p q_ a' b'
  | odd o =>
    exact cutRQ_comm_odd pd R Pl O₀ zp zr zo zs o (hpassX o) hcb bs Bd.smul Bd.fixR
      Bd.fixL c a hB f (hEL o) (hER o) hcent t i p q_ a' b'
  | line r s =>
    exfalso
    rcases hy with h | ⟨o, h⟩ <;> cases h

/-- **The fields of the records assembly at the cut concerning the controlled projectors hold** (Lemma 17.27)
at the product points of the opened points of the code and the normalized block points, for the controlled
projectors, read projections and scales of the compiled letters, under the facts of the reading at the cut on the
neutral points, the block states, the grade readers, the code and the vacuum. -/
theorem cutRQ_fields_of_ofB
    (hpassX : ∀ (o : Bool) b, R.PointPasses (zp b)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hcb : cb ≠ 0)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : Palette.AddPassLiteral _ _ R O₀ c add)
    {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = cZ • 𝟙 _)
    (hm : r ≠ 0)
    (hL3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (bs i) =
      Palette.leftActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (h3 : ∀ (o : Bool) k i, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (bs i) =
      Palette.splitActX _ _ R o (bs i) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    {B : ℕ} (f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : Fin r → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q))
    (hblk : ∀ l, ∑ p, f l p p = bs l)
    (hEL : ∀ (o : Bool) k i p q, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.leftActX _ _ R o (f i p q) =
      Palette.leftActX _ _ R o (f i p q) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hER : ∀ (o : Bool) k i p q, R.pinned O₀ (Palette.stateReadX _ _ o) k ≫ Palette.splitActX _ _ R o (f i p q) =
      Palette.splitActX _ _ R o (f i p q) ≫ R.pinned O₀ (Palette.stateReadX _ _ o) k)
    (hcent : ∀ j i p q, Palette.prodStates _ _ R (bs j) (f i p q) = Palette.prodStates _ _ R (f i p q) (bs j))
    {sT sF : ℂ} (hT : sT ≠ 0) (hF : sF ≠ 0) (hTa : IsAlgebraic ℚ sT) (hFa : IsAlgebraic ℚ sF)
    (hs : ∀ (o : Bool) t (a' b' : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a cb)) a' b' t *
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a cb)) a' b' t =
      cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a cb)) a' b' t)
    (hcA : Palette.readBNorm cg cb ∈ algNum) (hcX : Palette.readXNorm c a cb ∈ algNum)
    (hcV : (cZ * cZ * ((r : ℂ) * r))⁻¹ ∈ algNum)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (Palette.readBNorm cg cb) (Palette.readXNorm c a cb)
      (cZ * cZ * ((r : ℂ) * r))⁻¹ ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) :
    CutRQFieldsB (Dp := D * (r * r)) pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs) f
      (fun v : Fin (D * (r * r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2) where
  hRQsum := cutRQ_sum_field pd R Pl _ _ _ _ h_rq hRP fun y hB hP a' b' =>
    cutRQ_sum_all_ofB pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ hpassX hcb hpassA hc
      hadd ha hpin       htotal hvac hcZ hzu hm y hB hP a' b'
  hRQP := cutRQ_projR_field pd R Pl _ _ _ _ h_rq hRP fun y hB hP t a' b' =>
    cutRQ_projR_allB pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ hpassX hcb hpassA hc
      hadd _ a _ y
      hB hP t a' b'
  hRQsq := cutRQ_sq_field pd R Pl _ _ _ _ (cutScaleOf sT sF) h_rq hsc
    (cutRQ_sq_hall pd R Pl _ (barePlain _) _ _ _ sT sF hs)
  hRQm := cutRQ_comm_field pd R Pl _ f _ _ _ h_rq fun x' hy hB t i p q a' b' =>
    cutRQ_comm_all_ofB pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ hpassX hcb
      c a _ f y hf hEL hER hcent x' hy hB t i p q a' b'
  hRQXblk := cutRQX_blk_field pd R Pl _ f _ _ _ _ h_rq
    (cutRQX_blk_all pd R Pl O₀ zp zr zo zs hpassX hcb bs Bd.smul Bd.mul Bd.fixR Bd.fixL c a
      _ _ hL3 h3 f hblk)
  hRQalg := cutRQ_alg_field pd h_rq hcA hcX hcV
  hScale := cutScale_ne_zero hT hF hsc
  hScaleA := cutScale_even hsc
  hScaleAlg := cutScale_alg hTa hFa hsc

/-- **The fields of the records assembly at the cut concerning the controlled projectors hold at the block states**
(Lemma 17.27): `cutRQ_fields_of` with the blocks of the coordinate algebra of the neutral part as the block
states, their commutation with the total grade readers from Lemma 17.8 (`pinned_readX_comm_acts`,
`pinned_readX_comm_coordPt`), at a map `Q₀` of the strand with host `P_0` reading as the neutral grade factor. -/
theorem cutRQ_fields_of_blocks_ofB (hpu : Palette.PointsPass R u) (hcb : cb ≠ 0)
    (hcomm : ∀ g h, mulIdx g h = mulIdx h g) (hassoc : ∀ g h k, mulIdx (mulIdx g h) k = mulIdx g (mulIdx h k))
    (hcancel : ∀ g h k, mulIdx g k = mulIdx h k → g = h)
    (hpassA : Palette.PassLiteral _ _ R O₀ (.letter (some CompiledLetter.even))
      (Palette.stateCodePassage _ _ (.letter (some .even))))
    {c : ℂ} (hc : c ≠ 0) (hadd : Palette.AddPassLiteral _ _ R O₀ c mulIdx) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
    (hpin : ∀ g, R.pinned O₀ (Palette.stateReadA _ _) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _)
    {t₁ : Fin D} (hvac : R.e₀.inv ≫ R.G (stateCodeVacuum _ _) = O₀.pt t₁) {cZ : ℂ} (hcZ : cZ ≠ 0)
    (hzu : ∀ i, unitReadA _ _ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint (zp i) = cZ • 𝟙 _)
    (hm : r ≠ 0)
    (Q₀ : (statePalette _ _).homSpan (Word.letter (some CompiledLetter.even : PLetter Lf.period))
      (Word.letter (some CompiledLetter.even : PLetter Lf.period)))
    (hQ : Palette.hostA _ _ Q₀ = (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.P
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).atoms.vac)
    (hQ₀ : R.G Q₀ = cg • statePinA _ _ R O₀ t₀)
    {B : ℕ} (f : Fin r → Fin B → Fin B → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period))))
    (y : Fin r → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q))
    (hblk : ∀ l, ∑ p, f l p p = bs l)
    {sT sF : ℂ} (hT : sT ≠ 0) (hF : sF ≠ 0) (hTa : IsAlgebraic ℚ sT) (hFa : IsAlgebraic ℚ sF)
    (hs : ∀ (o : Bool) t (a' b' : Lab),
      codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a cb))
          a' b' t *
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a cb))
          a' b' t =
      cutScaleOf sT sF (CompiledLetter.odd o : CompiledLetter Lf.period) •
        codeCompOf ((recordZReading pd.Z R).openedCodeFibre Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs)
          (barePlain _)) (Palette.recordZReadXH _ _ pd.Z o (Palette.readXNorm c a cb))
          a' b' t)
    (hcA : Palette.readBNorm cg cb ∈ algNum) (hcX : Palette.readXNorm c a cb ∈ algNum)
    (hcV : (cZ * cZ * ((r : ℂ) * r))⁻¹ ∈ algNum)
    (h_rq : ∀ x, pd.RQ x = cutRQc _ _ pd.Z (Palette.readBNorm cg cb) (Palette.readXNorm c a cb)
      (cZ * cZ * ((r : ℂ) * r))⁻¹ ((compiledLetterIdx Lf.period).symm x))
    (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (hsc : ∀ x, pd.rqScale x = cutScaleOf sT sF ((compiledLetterIdx Lf.period).symm x)) :
    CutRQFieldsB (Dp := D * (r * r)) pd R Pl (recordZPointsOf pd.Z R O₀ zp zr zo zs) f
      (fun v : Fin (D * (r * r)) => finProdFinEquiv.symm (finProdFinEquiv.symm v).2) := by
  have hbx : ∀ i, bs i ≫ (cg • statePinA _ _ R O₀ t₀) = bs i := fun i => by
    obtain ⟨x, hx⟩ := Bd.coord i
    rw [hx]
    exact hP0.coordPt x
  have hbp : ∀ i (o : Bool), R.PointPasses (bs i)
      (R.G (Palette.stateLetterCross _ _ (some CompiledLetter.even) (some (CompiledLetter.odd o)))) := fun i o => by
    obtain ⟨x, hx⟩ := Bd.coord i
    rw [hx]
    exact Palette.coordPt_passes hpu x _
  have hzx : ∀ i, ∃ x : Fin k → ℂ, zp i = coordPt u x := fun i => by
    obtain ⟨x, hx⟩ := Bd.coord i
    refine ⟨cb⁻¹ • x, ?_⟩
    rw [map_smul, ← hx, Bd.smul i, smul_smul, inv_mul_cancel₀ hcb, one_smul]
  have hacts := fun
      (o : Bool) k i => Palette.pinned_readX_comm_acts_ofF _ _ R O₀ HF hgm hcomm hassoc hl hcancel hpassA hc
    hadd Q₀ hQ hQ₀ (bs i) (hbx i) (hbp i) o k
  have hunits := fun
      (o : Bool) => Palette.pinned_readX_comm_coordPt_ofF _ _ R O₀ HF hgm hcomm hassoc hl hcancel hpassA hc
    hadd Q₀ hQ hQ₀ hpu hP0 f y hf o
  exact cutRQ_fields_of_ofB pd R Pl O₀ horth hmul hunit HF hgm hl hr hP0 hNunit Bd zr zo zs hpassZ
    (fun o b => by obtain ⟨x, hx⟩ := hzx b; rw [hx]; exact Palette.coordPt_passes hpu x _) hcb
    hpassA hc hadd ha hpin htotal hvac hcZ hzu hm
    (fun o k i => (hacts o k i).1) (fun o k i => (hacts o k i).2) f y hf hblk
    (fun o => (hunits o).1) (fun o => (hunits o).2)
    (fun j i p q => by rw [hf]; exact Bd.central j _)
    hT hF hTa hFa hs hcA hcX hcV h_rq hRP hsc

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
