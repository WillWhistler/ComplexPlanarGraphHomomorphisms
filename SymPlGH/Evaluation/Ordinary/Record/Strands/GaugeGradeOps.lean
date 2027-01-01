module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardGradeMaps

/-!
# The grade operators of a gauge of the tags

On `A` the physical grade reader; a tag specifies a full opened point and is pinned in the fibre, a pin need not
be a map of the original palette, and the product is the identity on the indicated corner and zero elsewhere
(Lemma 17.27). The grade reader of a letter at a grade is a fibre family: the sum of the families of the tags of the
grade (`tagGradeSum`). In a gauge in which the families of the tags are diagonal (`GaugeTags`), the grade operator of a
grade on the coordinates of a letter is the diagonal indicator of the coordinates of that grade (`gaugeGK`). It is
diagonal (`gaugeGK_diag`) and one at the grade of every coordinate (`gaugeGK_grT`). On `A` its blocks are the gauged
grade readers (`gaugeGK_letterCol`), and the projector of a tag of `A` lies under the grade operator of its transition
(`gaugePt_mul_gaugeGK`, `gaugeGK_mul_gaugePt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section TagGrades

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  {Gy : L → Type} [∀ y, Fintype (Gy y)] {G : Type} [DecidableEq G]

/-- **The grade reader of a letter in the fibre** (Lemma 17.27): at a grade, the sum of the
families of the tags of the letter of that grade. -/
def tagGradeSum (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
    (grOf : ∀ y, Gy y → G) (y : L) (h : G) (a b : J₀) : Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ :=
  ∑ g ∈ Finset.univ.filter (fun g => grOf y g = h), Tf y g a b

end TagGrades

section GradeOps

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)

/-- **The grade operator of a grade in the gauge**: on the coordinates of a letter, the diagonal indicator of the
coordinates of that grade. -/
def gaugeGK (h : G) (x : Fin T.letters) :
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ :=
  Matrix.diagonal fun s =>
    if grT (P.gauge gg).fibre (someL σ') (gaugeGr ρ trXL P gg σ' grOf fam) x s = h then 1 else 0

omit [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The grade operators are diagonal. -/
theorem gaugeGK_diag (h : G) (x : Fin T.letters) (s s' : Fin (pdim (P.gauge gg).fibre (someL σ') x))
    (hs : s ≠ s') : gaugeGK ρ trXL P gg σ' grOf fam h x s s' = 0 :=
  Matrix.diagonal_apply_ne _ hs

omit [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The grade operator of the grade of a coordinate is one at the coordinate. -/
theorem gaugeGK_grT (x : Fin T.letters) (t : Fin (pdim (P.gauge gg).fibre (someL σ') x)) :
    gaugeGK ρ trXL P gg σ' grOf fam (grT (P.gauge gg).fibre (someL σ') (gaugeGr ρ trXL P gg σ' grOf fam) x t) x t t =
      1 := by
  rw [gaugeGK, Matrix.diagonal_apply_eq]
  exact ite_eq_left rfl

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The index of the projection of a numbered coordinate is the index of the coordinate. -/
theorem famT_totEquiv (x : Fin T.letters) (a b : J₀) (i : R.Idx (.letter (someL σ' x)) a b) :
    famT P gg σ' fam x (totEquiv (P.gauge gg).fibre (someL σ') x ⟨(a, b), i⟩) = fam _ a b i := by
  unfold famT
  rw [Equiv.symm_apply_apply]

omit [DecidableEq G] [MulAction G J₀] [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)] in
/-- The grade of a coordinate of `A` in the gauge is the grade of the index of its projection. -/
theorem grT_gaugeGr_even (t : Fin (pdim (P.gauge gg).fibre (someL σ') (ρ.letter .even))) :
    grT (P.gauge gg).fibre (someL σ') (gaugeGr ρ trXL P gg σ' grOf fam) (ρ.letter .even) t =
      grOf (someL σ' (ρ.letter .even)) (famT P gg σ' fam (ρ.letter .even) t) :=
  gaugeGr_sort ρ trXL P gg σ' grOf fam (isSortT_even ρ) (letter_odd_ne_even ρ) _ _ _

/-- **The blocks of the grade operator of `A` are the gauged grade readers of `A`**, the gauge making the families of
the tags diagonal (`GaugeTags.diag`). -/
theorem gaugeGK_letterCol (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
    (h : G) (a b : J₀) :
    (letterCol (P.gauge gg).fibre (someL σ') (ρ.letter .even) a b)ᴴ * gaugeGK ρ trXL P gg σ' grOf fam h
        (ρ.letter .even) * letterCol (P.gauge gg).fibre (someL σ') (ρ.letter .even) a b =
      gg.U (.letter (someL σ' (ρ.letter .even))) a b * tagGradeSum Tf grOf (someL σ' (ρ.letter .even)) h a b *
        (gg.U (.letter (someL σ' (ρ.letter .even))) a b)ᴴ := by
  have hR : gg.U (.letter (someL σ' (ρ.letter .even))) a b * tagGradeSum Tf grOf (someL σ' (ρ.letter .even)) h a b *
        (gg.U (.letter (someL σ' (ρ.letter .even))) a b)ᴴ =
      Matrix.diagonal fun i => if grOf (someL σ' (ρ.letter .even)) (fam _ a b i) = h then 1 else 0 := by
    rw [tagGradeSum, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_congr rfl fun g _ => H.diag _ g a b]
    ext i i'
    rw [Matrix.sum_apply]
    by_cases hi : i = i'
    · subst hi
      simp only [Matrix.diagonal_apply_eq]
      rw [Finset.sum_ite_eq]
      exact if_congr (by simp) rfl rfl
    · simp only [Matrix.diagonal_apply_ne _ hi, Finset.sum_const_zero]
  rw [hR]
  ext i i'
  rw [letterCol_conj_apply]
  by_cases hi : i = i'
  · subst hi
    rw [gaugeGK, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    exact if_congr (by rw [grT_gaugeGr_even, famT_totEquiv]) rfl rfl
  · have hne : totEquiv (P.gauge gg).fibre (someL σ') (ρ.letter .even) ⟨(a, b), i⟩ ≠
        totEquiv (P.gauge gg).fibre (someL σ') (ρ.letter .even) ⟨(a, b), i'⟩ := by
      rw [Ne, (totEquiv _ _ _).apply_eq_iff_eq]
      intro e
      exact hi (eq_of_heq (Sigma.mk.inj e).2)
    rw [gaugeGK, Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hi]

/-- **The projector of a tag of `A` lies under the grade operator of its transition** (on the right). -/
theorem gaugePt_mul_gaugeGK (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx) (v : Fin d) :
    gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v * gaugeGK ρ trXL P gg σ' grOf fam (tagTr v) (ρ.letter .even) =
      gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v := by
  rw [gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) (letter_odd_ne_even ρ) v, gaugeGK,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases hf : famT P gg σ' fam (ρ.letter .even) s = tagIx (ρ.letter .even) v
  · have hg : grT (P.gauge gg).fibre (someL σ') (gaugeGr ρ trXL P gg σ' grOf fam) (ρ.letter .even) s = tagTr v := by
      rw [grT_gaugeGr_even, hf, H.tagGrade _ v (isSortT_even ρ) (letter_odd_ne_even ρ)]
    rw [ite_eq_left hf, ite_eq_left hg, mul_one]
  · rw [ite_eq_right hf, zero_mul]

/-- **The projector of a tag of `A` lies under the grade operator of its transition** (on the left). -/
theorem gaugeGK_mul_gaugePt (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx) (v : Fin d) :
    gaugeGK ρ trXL P gg σ' grOf fam (tagTr v) (ρ.letter .even) * gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v =
      gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v := by
  rw [gaugePt_sort ρ P gg σ' fam tagIx ptX (isSortT_even ρ) (letter_odd_ne_even ρ) v, gaugeGK,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases hf : famT P gg σ' fam (ρ.letter .even) s = tagIx (ρ.letter .even) v
  · have hg : grT (P.gauge gg).fibre (someL σ') (gaugeGr ρ trXL P gg σ' grOf fam) (ρ.letter .even) s = tagTr v := by
      rw [grT_gaugeGr_even, hf, H.tagGrade _ v (isSortT_even ρ) (letter_odd_ne_even ρ)]
    rw [ite_eq_left hf, ite_eq_left hg, mul_one]
  · rw [ite_eq_right hf, mul_zero]

end GradeOps

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
