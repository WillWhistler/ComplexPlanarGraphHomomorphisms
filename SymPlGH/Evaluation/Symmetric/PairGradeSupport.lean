module

public import SymPlGH.Evaluation.Symmetric.ReadingFibreSupport

/-!
# The pair support of a family of grade factors

See Lemmas 17.16 and 17.27. Over labels
`(c, s)` of the pairs `{b, b ⊗ f}` of a fermion `f`, a grade factor of grade `g` steps a label of the pair `a` to a
label of the pair `g • a`, of either exponent: both summands `Hom(a, X ⊗ b)` and `Hom(a, X ⊗ f ⊗ b)` of the
fermionic fibre carry it. A family of endomorphisms has the **pair support** of its grades
(`PointedLabels.PairGradeSupport`) when `(gr t ▷ (c, s'))` kills every arrow `(a, s) → W ⊗ (c, s')` with
`c ≠ gtr t • a`. Its fibres vanish between such labels (`GeneratedReading.fibreMor_eq_zero_of_pairGrade`), and when the
family adds up to the identity, every coordinate between two labels moves the pair of the first to the pair of the
second by one of the grades (`GeneratedReading.exists_pairGrade_of_idx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces
open scoped Matrix InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace PointedLabels

variable {d : MonoidalDagger Q} {J₀ : Type} (P : PointedLabels d (J₀ × Bool))

/-- **Pair support of a family of grade factors**: the factor `gr t` of grade `gtr t` kills, on the right of
`(c, s')`, every arrow `(a, s) → W ⊗ (c, s')` with `c ≠ gtr t • a`, for both exponents `s` and `s'`. -/
def PairGradeSupport {W : Q} {D : ℕ} {G : Type} [Group G] [MulAction G J₀] (gr : Fin D → (W ⟶ W))
    (gtr : Fin D → G) : Prop :=
  ∀ (t : Fin D) (a c : J₀) (s s' : Bool) (u : P.obj (a, s) ⟶ W ⊗ P.obj (c, s')), c ≠ gtr t • a →
    u ≫ (gr t ▷ P.obj (c, s')) = 0

end PointedLabels

namespace GeneratedReading

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (P : PointedLabels d (J₀ × Bool)) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
  {D : ℕ} {G : Type} [Group G] [MulAction G J₀]

/-- **The fibre of a grade factor vanishes off the pair support of its grade.** -/
theorem fibreMor_eq_zero_of_pairGrade {X : Word L} {gr : Fin D → (R.w X ⟶ R.w X)} {gtr : Fin D → G}
    (hgr : P.PairGradeSupport gr gtr) (t : Fin D) {a c : J₀} (s s' : Bool) (hc : c ≠ gtr t • a) :
    R.fibreMor P (gr t) (a, s) (c, s') = 0 := by
  funext i j
  change inner ℂ (R.basis P X (a, s) (c, s') i)
    ((P.rowState (a, s)).right (gr t ▷ P.obj (c, s')) (R.basis P X (a, s) (c, s') j)) = 0
  obtain ⟨u, hu⟩ := ((P.rowState (a, s)).vector _).surjective (R.basis P X (a, s) (c, s') j)
  rw [← hu, ComplexDagger.RowState.right_vector, hgr t a c s s' u hc, map_zero, inner_zero_right]

/-- **A coordinate between two labels moves the pair of the first to the pair of the second by a grade**, for a
family of grade factors with the pair support of their grades adding up to the identity. -/
theorem exists_pairGrade_of_idx {X : Word L} {gr : Fin D → (R.w X ⟶ R.w X)} {gtr : Fin D → G}
    (hgr : P.PairGradeSupport gr gtr) (htot : ∑ t, gr t = 𝟙 _) {l m : J₀ × Bool}
    (p : P.Idx l (R.w X ⊗ P.obj m)) : ∃ t, m.1 = gtr t • l.1 := by
  obtain ⟨a, s⟩ := l
  obtain ⟨c, s'⟩ := m
  have hsum : ∑ t, R.fibreMor P (gr t) (a, s) (c, s') = 1 := by
    rw [← R.fibreMor_sum P, htot, R.fibreMor_id P]
  have hpp : (∑ t, R.fibreMor P (gr t) (a, s) (c, s')) p p ≠ 0 := by
    rw [hsum, Matrix.one_apply_eq]
    exact one_ne_zero
  rw [Matrix.sum_apply] at hpp
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpp
  refine ⟨t, ?_⟩
  by_contra hm
  rw [R.fibreMor_eq_zero_of_pairGrade P hgr t s s' hm] at ht
  exact ht rfl

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
