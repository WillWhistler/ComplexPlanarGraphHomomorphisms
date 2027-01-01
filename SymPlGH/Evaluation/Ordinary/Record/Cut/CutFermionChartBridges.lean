module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionChartFacts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagPartners
public import SymPlGH.Evaluation.Ordinary.FermionPairCup
public import SymPlGH.Evaluation.Ordinary.Palette.GradeFactors
public import SymPlGH.Evaluation.Symmetric.PairGradeSupport
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreBlocksB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Laws of the fermionic cut from the chart and the pair support of the grades

Lemmas 17.16 and 17.19 and Theorem 17.23. The code maps over the labels of the
pairs are literal where the code maps of the record palette are (`cutOpsR_literal`), and the tags of `A` slide
through the cup of `A` to the transposed partner tags (`cutFermion_hC3R`), as at the plain cut; the caps over the pairs
are the adjoints of the cups (`cutFermion_hC2F`), the standard cups of the regular fibre being standard over the pairs
(`RegularFermionFibre.pair_cup_standard`). When the grade factors have the pair support of their grades
(`PointedLabels.PairGradeSupport`: the factor of grade `g` steps a label of the pair `a` to the two labels of the pair
`g • a`), a tag of `A` has the pair support of its grade (`tagA_pairSupport`), a coordinate of a word with a left
inverse into `A ⊗ A` moves the pair of its labels by a grade (`Palette.exists_pairStep_of_pair`), and so do the
coordinates of the odd letters (`cutX_shiftR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {Pl : PointedLabels d (J₀ × Bool)} {D : ℕ}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **A coordinate of a word with a left inverse into `A ⊗ A` moves the pair of its labels by a grade**, for grade
factors adding up to the identity with the pair support of their grades: its image has a coordinate of `A ⊗ A`, which
joins two coordinates of `A`. -/
theorem exists_pairStep_of_pair {G : Type} [Group G] [MulAction G J₀] (tagGr : Fin D → G)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (htot : ∑ t, gr t = 𝟙 _) (hgr : Pl.PairGradeSupport gr tagGr)
    {X : Word (PLetter L.period)}
    (f : (statePalette P words).homSpan X (.tensor αA αA)) (f' : (statePalette P words).homSpan (.tensor αA αA) X)
    (hf : f'.1 * f.1 = 1) {l l' : J₀ × Bool} (i : (R.regularFibre Pl).Idx X l l') : ∃ g : G, g • l.1 = l'.1 := by
  have hcomp : (R.regularFibre Pl).map f' l l' * (R.regularFibre Pl).map f l l' = 1 := by
    rw [← (R.regularFibre Pl).map_comp f f' l l']
    have e : (⟨f'.1 * f.1, (statePalette P words).comp_mem f.2 f'.2⟩ :
        (statePalette P words).homSpan X X) = ⟨1, (statePalette P words).one_mem X⟩ := Subtype.ext hf
    rw [e, (R.regularFibre Pl).map_one]
  obtain ⟨k⟩ : Nonempty ((R.regularFibre Pl).Idx (.tensor αA αA) l l') := by
    by_contra hk
    rw [not_nonempty_iff] at hk
    have hii := congrFun (congrFun hcomp i) i
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at hii
    exact zero_ne_one hii
  obtain ⟨⟨m, p, p'⟩⟩ : Nonempty (Σ m : J₀ × Bool, (R.regularFibre Pl).Idx αA l m ×
      (R.regularFibre Pl).Idx αA m l') := by
    by_contra hs
    rw [not_nonempty_iff] at hs
    have hkk := congrFun (congrFun ((R.regularFibre Pl).j_unitary αA αA l l').2 k) k
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at hkk
    exact zero_ne_one hkk
  obtain ⟨t, ht⟩ := GeneratedReading.exists_pairGrade_of_idx Pl R hgr htot (X := αA) p
  obtain ⟨s, hs⟩ := GeneratedReading.exists_pairGrade_of_idx Pl R hgr htot (X := αA) p'
  exact ⟨tagGr s * tagGr t, by rw [hs, ht, mul_smul]⟩

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter ZChart recordZPalette recordZReading cutReadProj statePalette
  readANorm recordZPointsA PointsOrth MulCoords UnitCoords GradeFactorsA GradedMulR statePinA unitReadA RoleParity
  gradeOf)
open OrderedCoordinateMatrix Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool))

open scoped Notation.Tu SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

/-- **The code maps over the labels of the pairs are literal** (Theorem 13.16 and Lemma 17.16) when the code maps of the
record palette at refined tags are literal at the same opened points: the field `hOpsR`. -/
theorem cutOpsR_literal {Dp : ℕ}
    (O : OpenedPoints (DaggerKaroubi.monoidalDagger d) ((cutReadingB pd R).w (.letter none)) Dp)
    (h : OpsLiteral ((recordZReading pd.Z R).openedCodeFibre Pl O
      (barePlain ((recordZReading pd.Z R).regularFibre Pl)))
      (Palette.recordZCodeOps _ _ pd.Z pd.cCopy pd.cCounit)) :
    OpsLiteral (cutCodeFibreR pd R Pl O) (cutOpsB pd) :=
  cutOps_literal pd R Pl O _ h

variable {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε) in
/-- **The cap of every letter over the pairs is the adjoint of its cup** (Lemma 17.16 and Theorem 17.23): the cup of
the dual letter is the transposed cup of the
letter by the snake of the two cups, the cups being standard over the pairs: the field `hC2F`. -/
theorem cutFermion_hC2F
    (hA : CupStandard (R.regularFibre Pl) (Palette.stateCupA (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    {extra : Finset ℂ} (Rf : PhysRecordField P (physCover Tu extra)) (x : CompiledLetter Lf.period) (l m : J₀) :
    capKB (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x m l =
      (cupKB (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x l m)ᴴ := by
  ext i i'
  rw [capKB_eq_star_cupKB (physRoles Tu Rf) (cutPlainF pd R Mv).fibre (physLetterT Tu Rf) (cutLB Tu Rf) x m l i i',
    Matrix.conjTranspose_apply]
  congr 1
  rw [cupKB_eq_cupTrim (physRoles Tu Rf) (cutPlainF pd R Mv) (cutLB Tu Rf) _ m l,
    cupKB_eq_cupTrim (physRoles Tu Rf) (cutPlainF pd R Mv) (cutLB Tu Rf) x l m]
  exact cupComp_dual_of_snake (cutFibreF pd R Mv)
    (congrArg (someL (physLetterT Tu Rf)) (congrArg (physRoles Tu Rf).letter (CompiledLetter.dualL_dualL x)))
    (cupTrim (physRoles Tu Rf) (cutLB Tu Rf) x) (cupTrim (physRoles Tu Rf) (cutLB Tu Rf) (CompiledLetter.dualL x))
    (cutCup_snakeMat pd Tu Rf x)
    ((cutFermionFibre pd R Mv).pair_cup_standard _ (cutTrim_standard pd R Pl hA Tu Rf x)) l m i i'

variable {Pl} {D : ℕ} (O₀ : OpenedPoints (DaggerKaroubi.monoidalDagger d)
    (R.w (Word.letter (none : PLetter Lf.period))) D)
  {k : ℕ} {u : Fin k → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
  {r : ℕ} {bs zp : Fin r → (𝟙_ _ ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))} {cb : ℂ} {cg : ℂ}
  (horth : PointsOrth R u) (hmul : MulCoords R u Mp) (hunit : UnitCoords R u ev)
  (HF : GradeFactorsA _ _ R (fun t => cg • statePinA _ _ R O₀ t))
  {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR _ _ R (fun t => cg • statePinA _ _ R O₀ t) mulIdx)
  {t₀ : Fin D} (hl : ∀ w, mulIdx t₀ w = w) (hr : ∀ w, mulIdx w t₀ = w)
  (hP0 : NeutralPin (DaggerKaroubi.monoidalDagger d) u (cg • statePinA _ _ R O₀ t₀) (Palette.mulReadA _ _ R))
  (hNunit : unitReadA _ _ R ≫ pointsProj (DaggerKaroubi.monoidalDagger d) u = unitReadA _ _ R)
  {Gl : Type} [CommGroup Gl] [MulAction Gl J₀] (gtr : Fin D → Gl) (hgtr : Function.Bijective gtr)
  (hgr : Pl.PairGradeSupport (fun t => cg • statePinA _ _ R O₀ t) gtr)
  (Bd : Palette.CentreBlockData _ _ R u bs zp cb)

include hgr in
/-- **A tag of the strand has the pair support of its grade** (Lemma 17.16) when the grade factors have the pair
support of their grades: the field `htAsupp`. -/
theorem tagA_pairSupport (w : Fin (D * (r * r))) :
    Pl.PairSupport (Palette.tagB R O₀ bs cg w) fun a => gtr (finProdFinEquiv.symm w).1 • a := by
  intro a c s v hc
  change v ≫ (((cg • statePinA _ _ R O₀ (finProdFinEquiv.symm w).1) ≫
      (Palette.lmulA _ _ R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).1) ≫
        Palette.rmulA _ _ R (bs (finProdFinEquiv.symm (finProdFinEquiv.symm w).2).2))) ▷
      Pl.obj (c, s)) = 0
  rw [comp_whiskerRight, ← Category.assoc, hgr _ a c false s v hc, Limits.zero_comp]

include HF hgr in
/-- **A coordinate of an odd letter over the labels of the pairs moves the pair of its labels by a grade** (the field
`hxShiftR`) when the grade factors have the pair support of their grades: through the range of the letter it is a
coordinate of the letter of the palette, which has a left inverse into `A ⊗ A`
(`Palette.exists_pairStep_of_pair`). -/
theorem cutX_shiftR (o : Bool) (l l' : J₀) (s : Bool)
    (i : (cutFibreR pd R Pl).Idx (.letter (cutL (.odd o))) (l, false) (l', s)) : ∃ g : Gl, g • l = l' := by
  have key : ∀ (c : CompiledLetter Lf.period) (hc : c = .odd o),
      Pl.Idx (l, false) ((cutReadingB pd R).w (.letter (some c)) ⊗ Pl.obj (l', s)) → ∃ g : Gl, g • l = l' := by
    intro c hc j
    subst hc
    let e : (cutReadingB pd R).w (.letter (some (CompiledLetter.odd o))) ≅
        R.w (.letter (some (CompiledLetter.odd o))) :=
      ⟨cutIncl pd R _, cutOut pd R _,
        GeneratedReading.rangeIncl_out (Palette.stateZRealization _ _ pd.Z) (Palette.stateZRealization_expands pd.Z)
          R _,
        Palette.recordZ_rangeOut_incl pd.Z R _⟩
    have hfr := (GeneratedReading.vecIso Pl (l, false) (whiskerRightIso e (Pl.obj (l', s)))).finrank_eq
    exact Palette.exists_pairStep_of_pair gtr HF.total hgr (Palette.statePair _ _ o)
      (Palette.statePairInv _ _ o) (Palette.statePairInv_mul_statePair _ _ o) (l := (l, false)) (l' := (l', s))
      (Fin.cast hfr j)
  exact key _ ((compiledLetterIdx Lf.period).symm_apply_apply _) i


include horth HF hgm hl hr hP0 hNunit Bd in
/-- **The tags of `A` over the labels of the pairs slide through the cup of `A` to the transposed partner tags**
Lemma 17.19 and Theorem 17.23: the refined tag of `(g, (i, j))` on the first leg of the COPY cup of
the strand is the tag of
`(g⁻¹, (j, i))` on the second (`Palette.tagB_cup_slide`), so their fibres slide through the cup (`cutCup_tagSlide`):
the field `hC3R`. -/
theorem cutFermion_hC3R (htm : ∀ s t, gtr (mulIdx s t) = gtr s * gtr t) {extra : Finset ℂ}
    (Rf : PhysRecordField P (physCover Tu extra)) (g : cutGy (D * (r * r)) (cutA Tu Rf)) (l m : J₀ × Bool) :
    cutTagFibT pd R Pl (fun w => Palette.tagB R O₀ bs cg w) _ g l m *
        cupKBA (physRoles Tu Rf) (cutPlainR pd R Pl).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m =
      cupKBA (physRoles Tu Rf) (cutPlainR pd R Pl).fibre (physLetterT Tu Rf) (cutLB Tu Rf) l m *
        (cutTagFibT pd R Pl (fun w => Palette.tagB R O₀ bs cg w) _
          (cutIotaA gtr hgtr r _ g) m l)ᵀ := by
  have hinv := gradeIdxInv_iff gtr hgtr htm hl
  exact cutCup_tagSlide pd R Pl Tu Rf (cutTagFibT pd R Pl (fun w => Palette.tagB R O₀ bs cg w) _)
    (cutIotaA gtr hgtr r _) (fun g => Palette.tagB R O₀ bs cg (cutGyA _ g))
    (fun g a b => cutTagFibT_even pd R Pl _ g a b)
    (fun g => Palette.tagB_cup_slide horth HF hgm hl hr hP0 hNunit Bd
      (Palette.gradeIdxInv hgtr) hinv (gradeIdxInv_involutive gtr hgtr) (cutGyA _ g)
      (cutGyA _ (cutIotaA gtr hgtr r _ g))
      ((congrArg (fun w => (finProdFinEquiv.symm w).1) ((congrArg (cutGyA _) (cutIotaA_even gtr hgtr r g)).trans
        (Equiv.apply_symm_apply _ _))).trans (tagSwap_fst gtr hgtr r _))
      ((congrArg (fun w => finProdFinEquiv.symm (finProdFinEquiv.symm w).2)
        ((congrArg (cutGyA _) (cutIotaA_even gtr hgtr r g)).trans (Equiv.apply_symm_apply _ _))).trans
        (tagSwap_blocks gtr hgtr r _)))
    g l m

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
