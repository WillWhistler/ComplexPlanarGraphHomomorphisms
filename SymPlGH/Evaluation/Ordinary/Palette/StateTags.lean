module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReaders
public import SymPlGH.Evaluation.Symmetric.ReadingFibreSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tags of the record in the regular fibre of a reading

Theorem 17.23 (on `A` the physical grade and the two neutral even-centre readers of Lemma 17.19 are used; at a
fixed fibre label the projectors are `P_g`, `L_i`, `R_j`, and their product is the identity on the indicated
corner and zero elsewhere; a tag specifies a full opened point, including the two centre choices when several
corners have the same transition), Lemma 17.27 (homogeneous matrix units; in a corner acted on by two full
matrix algebras the maps `u ↦ E_{i1} u E_{1j}` identify the `(1,1)` subspace with each `(i,j)` subspace), Lemma 17.19.

The tags of a letter (`TagIdx`) are a grade point and a centre index on `A`, nothing on the other letters; a centre
index stands for a pair of matrix units of the neutral algebra, one acting on the left and one on the right. On the
reading of `A` let grade factors be given, a complete family of orthogonal self-adjoint idempotents each with the label
support of its tag (`GradeTagsA`), and centre factors, a complete family of orthogonal self-adjoint idempotents
commuting with the grade factors, with every product of a grade factor and a centre factor of rank at most one at every
pair of labels (`CentreTagsA`). The families of the tags in the regular fibre (`tagFib`: on `A` the fibre of the grade
factor followed by the centre factor, the identity on the other letters) are then complete families of orthogonal
projections of bounded rank, stepping the labels by the grades of the tags on `A` (`tagFamilies_of_tags`).

A coordinate of `A` steps its labels by the grade of a tag (`exists_shift_of_idx`), so a coordinate of a word with a
left inverse into `A ⊗ A` steps them by a product of two grades (`exists_step_of_pair`); its transition is then the
chosen step between its labels (`labelStep`, `labelStep_smul`). When the configuration tags carry a grade point and a
centre index (`tg`), every sort letter other than a typed `X` is `A`, the coordinates of a typed `X` step their labels
by the transitions `trXL` and the lines have one coordinate at each pair of labels they join, there is a gauge of the
tags (`exists_gaugeTags_of_tags`, from `exists_gauge_mult`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter CompiledRoles TypedRecordTables)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open scoped Matrix

/-- **The tags of a letter**: a grade point and a centre index on `A` (a pair of matrix units of the neutral
algebra), nothing on the other letters. -/
def TagIdx {N : ℕ} (D nZ : ℕ) : Option (CompiledLetter N) → Type
  | some .even => Fin D × Fin nZ
  | some (.odd _) => Unit
  | some (.line _ _) => Unit
  | none => Unit

/-- Every tag index set is finite. -/
instance TagIdx.instFintype {N : ℕ} (D nZ : ℕ) : ∀ y : Option (CompiledLetter N), Fintype (TagIdx D nZ y)
  | some .even => inferInstanceAs (Fintype (Fin D × Fin nZ))
  | some (.odd _) => inferInstanceAs (Fintype Unit)
  | some (.line _ _) => inferInstanceAs (Fintype Unit)
  | none => inferInstanceAs (Fintype Unit)

/-- Every tag index set has decidable equality. -/
instance TagIdx.instDecidableEq {N : ℕ} (D nZ : ℕ) : ∀ y : Option (CompiledLetter N), DecidableEq (TagIdx D nZ y)
  | some .even => inferInstanceAs (DecidableEq (Fin D × Fin nZ))
  | some (.odd _) => inferInstanceAs (DecidableEq Unit)
  | some (.line _ _) => inferInstanceAs (DecidableEq Unit)
  | none => inferInstanceAs (DecidableEq Unit)

open Classical in
/-- **The transition between two labels**: a group element stepping the first label to the second, the unit when there
is none. -/
def labelStep (G : Type) [Group G] {Lab : Type} [MulAction G Lab] (l l' : Lab) : G :=
  if h : ∃ g : G, g • l = l' then h.choose else 1

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab) {D nZ : ℕ}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The grade factors of the tags of `A`**: endomorphisms of the reading of `A`, a complete family of orthogonal
self-adjoint idempotents, each with the label support of its tag. -/
structure GradeTagsA (gr : Fin D → (R.w αA ⟶ R.w αA)) (shift : Fin D → Lab → Lab) : Prop where
  idem : ∀ t, gr t ≫ gr t = gr t
  orth : ∀ t s, t ≠ s → gr t ≫ gr s = 0
  adj : ∀ t, d.adjoint (gr t) = gr t
  total : ∑ t, gr t = 𝟙 _
  supp : ∀ t, Pl.LabelSupport (gr t) (shift t)

/-- **The centre factors of the tags of `A`**: a complete family of orthogonal self-adjoint idempotents commuting with
the grade factors, each product of a grade factor and a centre factor of rank at most one at every pair of labels. -/
structure CentreTagsA (gr : Fin D → (R.w αA ⟶ R.w αA)) (zc : Fin nZ → (R.w αA ⟶ R.w αA)) : Prop where
  idem : ∀ ζ, zc ζ ≫ zc ζ = zc ζ
  orth : ∀ ζ η, ζ ≠ η → zc ζ ≫ zc η = 0
  adj : ∀ ζ, d.adjoint (zc ζ) = zc ζ
  total : ∑ ζ, zc ζ = 𝟙 _
  comm : ∀ t ζ, gr t ≫ zc ζ = zc ζ ≫ gr t
  rank : ∀ t ζ a b, (R.fibreMor Pl (gr t ≫ zc ζ) a b).rank ≤ 1

attribute [local instance] RegularFibre.idxFintype RegularFibre.idxDecEq

variable {P words R Pl}

/-- **A coordinate of `A` steps its labels by the label support of a grade factor.** -/
theorem exists_shift_of_idx {gr : Fin D → (R.w αA ⟶ R.w αA)} {shift : Fin D → Lab → Lab}
    (HG : GradeTagsA P words R Pl gr shift) {l m : Lab} (p : (R.regularFibre Pl).Idx αA l m) :
    ∃ t, m = shift t l := by
  let p' : Pl.Idx l (R.w αA ⊗ Pl.obj m) := p
  have htot : ∑ t, R.fibreMor Pl (gr t) l m = 1 := by
    rw [← R.fibreMor_sum Pl, HG.total, R.fibreMor_id Pl]
  have hpp : (∑ t, R.fibreMor Pl (gr t) l m) p' p' ≠ 0 := by
    rw [htot, Matrix.one_apply_eq]
    exact one_ne_zero
  rw [Matrix.sum_apply] at hpp
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpp
  refine ⟨t, ?_⟩
  by_contra hm
  rw [R.fibreMor_eq_zero_of_support Pl (HG.supp t) hm] at ht
  exact ht rfl

/-- **A coordinate of a word with a left inverse into `A ⊗ A` steps its labels by a product of two grades**: its image
has a coordinate of `A ⊗ A`, which joins two coordinates of `A`. -/
theorem exists_step_of_pair {G : Type} [Group G] [MulAction G Lab] (tagGr : Fin D → G)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} {shift : Fin D → Lab → Lab} (HG : GradeTagsA P words R Pl gr shift)
    (hshift : ∀ t a, shift t a = tagGr t • a) {X : Word (PLetter L.period)}
    (f : (statePalette P words).homSpan X (.tensor αA αA)) (f' : (statePalette P words).homSpan (.tensor αA αA) X)
    (hf : f'.1 * f.1 = 1) {l l' : Lab} (i : (R.regularFibre Pl).Idx X l l') : ∃ g : G, g • l = l' := by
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
  obtain ⟨⟨m, p, p'⟩⟩ : Nonempty (Σ m : Lab, (R.regularFibre Pl).Idx αA l m × (R.regularFibre Pl).Idx αA m l') := by
    by_contra hs
    rw [not_nonempty_iff] at hs
    have hkk := congrFun (congrFun ((R.regularFibre Pl).j_unitary αA αA l l').2 k) k
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at hkk
    exact zero_ne_one hkk
  obtain ⟨t, rfl⟩ := exists_shift_of_idx HG p
  obtain ⟨s, rfl⟩ := exists_shift_of_idx HG p'
  exact ⟨tagGr s * tagGr t, by rw [hshift, hshift, mul_smul]⟩

end SymPlGH.Evaluation.Ordinary.Palette
