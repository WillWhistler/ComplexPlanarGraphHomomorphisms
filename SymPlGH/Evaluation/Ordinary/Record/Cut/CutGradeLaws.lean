module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutGradeFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grade laws of the records assembly at the cut

See Lemma 17.27. At a
fixed fibre label the projectors are `P_g, L_i, R_j`. See also Lemma 17.19 and Lemma 17.16 (the tags
`P_g L_i R_j`; the grade projectors grade the product), Lemma 17.19 (the grade
projections commute with the neutral actions).

**In the reading.** For grade factors of the strand (`GradeTagsA`) grading its product (`GradedMulR`) along a map of the
indices to a group of grades multiplying as the grades, the sum of the factors of a grade (`gradeOf`) is self-adjoint
(`gradeOf_adjoint`), grades the product by the product of the grades (`gradeOf_mul`), and its adjoint the copy
(`gradeOf_copy`); the unit lies in the unit grade (`unit_gradeOf`), and the multiplications by neutral states commute
with it (`gradeOf_comm`).

**At the cut.** Read in the range of `A`, these laws hold for the readers of the cut (`strandConj_copy`,
`unitCut_strandConj`, `strandConj_counit`). With the tags of `A` in the fibre the fibres of morphisms whose sums at a
grade are the readers of the grade, and the readings of the coupon maps of the copy, the counit and the root multiples
of the adjoint product, the adjoint unit and the unit, the grade readers of the fibre satisfy the grade laws of the
inputs of the records assembly at the cut (`cutCore_hGRcopy`, `cutCore_hGRcounit`, `cutCore_hGRroot`). When the tags
are the grade readers followed by the multiplications by the block units of their blocks, they factor through the matrix
units (`cutCore_hTagBlk`), and the grade readers commute with the matrix units (`cutCore_hGRm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open scoped Matrix

universe u v

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter _))

section Grades

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {Pl : PointedLabels d Lab} {D : ℕ}
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl]

/-- **The grade reader of a grade in the reading**: the sum of the grade factors of the indices of that grade. -/
def gradeOf (gt : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (tagTr : Fin D → Gl) (h : Gl) :
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) :=
  ∑ t ∈ Finset.univ.filter (fun t => tagTr t = h), gt t

variable {gt : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (HF : GradeFactorsA P words R gt)
  {shift : Fin D → Lab → Lab} (HG : GradeTagsA P words R Pl gt shift) (tagTr : Fin D → Gl)

include HF in
/-- Two grade factors multiply as orthogonal idempotents. -/
theorem gradeTags_comp_ofF (s t : Fin D) : gt s ≫ gt t = if s = t then gt s else 0 := by
  split_ifs with h
  · subst h
    exact HF.idem s
  · exact HF.orth s t h

include HF in
/-- A grade factor followed by the grade reader of a grade is the factor if its index has the grade, zero otherwise. -/
theorem gradeTags_comp_gradeOf_ofF (s : Fin D) (h : Gl) :
    gt s ≫ gradeOf gt tagTr h = if tagTr s = h then gt s else 0 := by
  unfold gradeOf
  rw [Preadditive.comp_sum]
  simp only [gradeTags_comp_ofF HF]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

include HF in
/-- **The grade readers are self-adjoint.** -/
theorem gradeOf_adjoint_ofF (h : Gl) : d.adjoint (gradeOf gt tagTr h) = gradeOf gt tagTr h := by
  unfold gradeOf
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => HF.adj t

include HG in
/-- The same with grade factors carrying label supports. -/
theorem gradeOf_adjoint (h : Gl) : d.adjoint (gradeOf gt tagTr h) = gradeOf gt tagTr h :=
  gradeOf_adjoint_ofF (HF := HG.factors) (h := h) (tagTr := tagTr)

variable {mulIdx : Fin D → Fin D → Fin D}

include HF in
/-- **The grade readers grade the product by the product of the grades** (Section 17): the product of the
ranges of the readers of `h` and `k` lies in the range of the reader of `k * h`. -/
theorem gradeOf_mul_ofF (hgm : GradedMulR P words R gt mulIdx)
    (htm : ∀ s t, tagTr (mulIdx s t) = tagTr s * tagTr t) (h k l : Gl) (hne : l ≠ k * h) :
    (gradeOf gt tagTr h ⊗ₘ gradeOf gt tagTr k) ≫ mulReadA P words R ≫ gradeOf gt tagTr l = 0 := by
  unfold gradeOf
  rw [sum_tensor, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [tensor_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun t ht => ?_
  have e := hgm s t
  have hst : tagTr (mulIdx s t) ≠ l := by
    rw [htm, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp ht).2, mul_comm]
    exact hne.symm
  calc (gt s ⊗ₘ gt t) ≫ mulReadA P words R ≫ ∑ u ∈ Finset.univ.filter (fun u => tagTr u = l), gt u
      = ((gt s ⊗ₘ gt t) ≫ mulReadA P words R ≫ gt (mulIdx s t)) ≫
          ∑ u ∈ Finset.univ.filter (fun u => tagTr u = l), gt u := by
        rw [e, Category.assoc]
    _ = 0 := by
        rw [Category.assoc, Category.assoc]
        change _ ≫ _ ≫ gt (mulIdx s t) ≫ gradeOf gt tagTr l = 0
        rw [gradeTags_comp_gradeOf_ofF HF]
        simp only [hst, ↓reduceIte, Limits.comp_zero]

/-- The adjoint of a tensor product of two morphisms is the tensor product of the adjoints. -/
theorem adjoint_tensorHom_cut {X Y X' Y' : Q} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
  exact (tensorHom_def' _ _).symm

include HF in
/-- **The adjoint of the product sends a grade only into pairs of grades of product that grade** (Lemma 17.27: a split
at `g` with two outputs requires `g = g₂ g₁`). -/
theorem gradeOf_copy_ofF (hgm : GradedMulR P words R gt mulIdx)
    (htm : ∀ s t, tagTr (mulIdx s t) = tagTr s * tagTr t) (g g₁ g₂ : Gl) (hne : g ≠ g₂ * g₁) :
    gradeOf gt tagTr g ≫ d.adjoint (mulReadA P words R) ≫ (gradeOf gt tagTr g₁ ⊗ₘ gradeOf gt tagTr g₂) = 0 := by
  have h0 := gradeOf_mul_ofF HF tagTr hgm htm g₁ g₂ g hne
  have h1 := congrArg d.adjoint h0
  rw [map_zero, d.adjoint_comp, d.adjoint_comp, adjoint_tensorHom_cut, gradeOf_adjoint_ofF HF, gradeOf_adjoint_ofF HF,
    gradeOf_adjoint_ofF HF, Category.assoc] at h1
  exact h1

include HG in
/-- The same with grade factors carrying label supports. -/
theorem gradeOf_copy (hgm : GradedMulR P words R gt mulIdx)
    (htm : ∀ s t, tagTr (mulIdx s t) = tagTr s * tagTr t) (g g₁ g₂ : Gl) (hne : g ≠ g₂ * g₁) :
    gradeOf gt tagTr g ≫ d.adjoint (mulReadA P words R) ≫ (gradeOf gt tagTr g₁ ⊗ₘ gradeOf gt tagTr g₂) = 0 :=
  gradeOf_copy_ofF (HF := HG.factors) (hgm := hgm) (htm := htm) (g := g) (g₁ := g₁) (g₂ := g₂) (hne := hne)
      (tagTr := tagTr)

include HF in
/-- **The unit lies in the unit grade**: when the unit lies in the range of the factor of a neutral index. -/
theorem unit_gradeOf_ofF {t₀ : Fin D} (hP : unitReadA P words R ≫ gt t₀ = unitReadA P words R) (ht₀ : tagTr t₀ = 1)
    (h : Gl) (hh : h ≠ 1) : unitReadA P words R ≫ gradeOf gt tagTr h = 0 := by
  have hne : tagTr t₀ ≠ h := by rw [ht₀]; exact Ne.symm hh
  rw [← hP, Category.assoc, gradeTags_comp_gradeOf_ofF HF]
  simp only [hne, ↓reduceIte, Limits.comp_zero]

include HG in
/-- The same with grade factors carrying label supports. -/
theorem unit_gradeOf {t₀ : Fin D} (hP : unitReadA P words R ≫ gt t₀ = unitReadA P words R) (ht₀ : tagTr t₀ = 1)
    (h : Gl) (hh : h ≠ 1) : unitReadA P words R ≫ gradeOf gt tagTr h = 0 :=
  unit_gradeOf_ofF (HF := HG.factors) (t₀ := t₀) (hP := hP) (ht₀ := ht₀) (h := h) (hh := hh) (tagTr := tagTr)

include HF in
/-- **The multiplications by neutral states commute with the grade readers** (Lemma 17.19). -/
theorem gradeOf_comm_ofF (hgm : GradedMulR P words R gt mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k)
    (hr : ∀ k, mulIdx k t₀ = k) {z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hz : z ≫ gt t₀ = z) (h : Gl) :
    gradeOf gt tagTr h ≫ lmulA P words R z = lmulA P words R z ≫ gradeOf gt tagTr h ∧
      gradeOf gt tagTr h ≫ rmulA P words R z = rmulA P words R z ≫ gradeOf gt tagTr h := by
  unfold gradeOf
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  exact ⟨Finset.sum_congr rfl fun t _ => (GradeFactorsA.comm_neutral P words R HF hgm hl hr hz t).1,
    Finset.sum_congr rfl fun t _ => (GradeFactorsA.comm_neutral P words R HF hgm hl hr hz t).2⟩

include HG in
/-- The same with grade factors carrying label supports. -/
theorem gradeOf_comm (hgm : GradedMulR P words R gt mulIdx) {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k)
    (hr : ∀ k, mulIdx k t₀ = k) {z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
    (hz : z ≫ gt t₀ = z) (h : Gl) :
    gradeOf gt tagTr h ≫ lmulA P words R z = lmulA P words R z ≫ gradeOf gt tagTr h ∧
      gradeOf gt tagTr h ≫ rmulA P words R z = rmulA P words R z ≫ gradeOf gt tagTr h :=
  gradeOf_comm_ofF (HF := HG.factors) (hgm := hgm) (t₀ := t₀) (hl := hl) (hr := hr) (z := z) (hz := hz) (h := h)
      (tagTr := tagTr)

end Grades

end SymPlGH.Evaluation.Ordinary.Palette

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette mulReadA unitReadA lmulA rmulA RoleParity
  stateZRealization stateZRealization_expands recordZ_rangeOut_incl)
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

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

section Strand

variable [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  (c : CompiledLetter Lf.period) (hc : c = .even)

/-- The projection onto the range of `A` followed by the inclusion is the identity. -/
theorem cutOut_incl_even : cutOut pd R .even ≫ cutIncl pd R .even = 𝟙 _ := recordZ_rangeOut_incl pd.Z R .even

/-- The inclusion of the range of `A` followed by the projection is the identity. -/
theorem cutIncl_out_even : cutIncl pd R .even ≫ cutOut pd R .even = 𝟙 _ :=
  GeneratedReading.rangeIncl_out (stateZRealization _ _ pd.Z) (stateZRealization_expands pd.Z) R _

/-- The adjoint of the inclusion of the range of `A` is the projection. -/
theorem adjoint_cutIncl_even :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl pd R .even) = cutOut pd R .even :=
  GeneratedReading.adjoint_rangeIncl (stateZRealization _ _ pd.Z) (stateZRealization_expands pd.Z) R _

/-- The adjoint of the projection onto the range of `A` is the inclusion. -/
theorem adjoint_cutOut_even :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutOut pd R .even) = cutIncl pd R .even :=
  GeneratedReading.adjoint_rangeOut (stateZRealization _ _ pd.Z) (stateZRealization_expands pd.Z) R _

/-- **The strand read in the range of `A` composes as the strand.** -/
theorem strandConjAt_comp (f g : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even))) :
    strandConjAt pd R c hc f ≫ strandConjAt pd R c hc g = strandConjAt pd R c hc (f ≫ g) := by
  subst hc
  simp only [strandConjAt, Category.assoc, reassoc_of% (cutOut_incl_even pd R)]

/-- **The strand read in the range of `A` is additive.** -/
theorem strandConjAt_sum {κ : Type*} (s : Finset κ)
    (f : κ → (R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even)))) :
    ∑ k ∈ s, strandConjAt pd R c hc (f k) = strandConjAt pd R c hc (∑ k ∈ s, f k) := by
  subst hc
  simp only [strandConjAt, Preadditive.sum_comp, Preadditive.comp_sum]

/-- **The grade law of the copy read in the range of `A`.** -/
theorem strandConj_copy (g g₁ g₂ : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even)))
    (hz : g ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulReadA _ _ R) ≫ (g₁ ⊗ₘ g₂) = 0) :
    strandConjAt pd R c hc g ≫ (DaggerKaroubi.monoidalDagger d).adjoint (mulCutAt pd R c hc) ≫
      (strandConjAt pd R c hc g₁ ⊗ₘ strandConjAt pd R c hc g₂) = 0 := by
  subst hc
  simp only [strandConjAt, mulCutAt]
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
    Palette.adjoint_tensorHom_cut, adjoint_cutIncl_even, adjoint_cutOut_even]
  simp only [Category.assoc, tensorHom_comp_tensorHom, reassoc_of% (cutOut_incl_even pd R)]
  rw [← tensorHom_comp_tensorHom, reassoc_of% hz, Limits.zero_comp, Limits.comp_zero]

/-- **The unit read in the range of `A` lies in the unit grade** when the unit does. -/
theorem unitCut_strandConj (g : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even)))
    (hz : unitReadA _ _ R ≫ g = 0) : unitCutAt pd R c hc ≫ strandConjAt pd R c hc g = 0 := by
  subst hc
  simp only [unitCutAt, strandConjAt, Category.assoc, reassoc_of% (cutOut_incl_even pd R)]
  rw [reassoc_of% hz, Limits.zero_comp]

/-- **The counit read in the range of `A` sees only the unit grade** when the unit lies in the unit grade. -/
theorem strandConj_counit (g : R.w (.letter (some CompiledLetter.even)) ⟶ R.w (.letter (some CompiledLetter.even)))
    (hadj : (DaggerKaroubi.monoidalDagger d).adjoint g = g) (hz : unitReadA _ _ R ≫ g = 0) :
    strandConjAt pd R c hc g ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitCutAt pd R c hc) = 0 := by
  have h := congrArg (DaggerKaroubi.monoidalDagger d).adjoint (unitCut_strandConj pd R c hc g hz)
  rw [map_zero, (DaggerKaroubi.monoidalDagger d).adjoint_comp] at h
  have e : (DaggerKaroubi.monoidalDagger d).adjoint (strandConjAt pd R c hc g) = strandConjAt pd R c hc g := by
    subst hc
    simp only [strandConjAt]
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
      adjoint_cutIncl_even, adjoint_cutOut_even, hadj, Category.assoc]
  rw [e] at h
  exact h

/-- The left units of the cut on a compiled letter equal to `A` are the left multiplications read in its range. -/
theorem cutLetterUnitL_at {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (i : Blk) (p q' : Fin B) :
    cutLetterUnitL pd R f (some c) i p q' = strandConjAt pd R c hc (lmulA _ _ R (f i p q')) := by
  subst hc
  rfl

/-- The right units of the cut on a compiled letter equal to `A` are the right multiplications read in its range. -/
theorem cutLetterUnitR_at {Blk : Type} {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))) (i : Blk) (p q' : Fin B) :
    cutLetterUnitR pd R f (some c) i p q' = strandConjAt pd R c hc (rmulA _ _ R (f i p q')) := by
  subst hc
  rfl

end Strand

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
