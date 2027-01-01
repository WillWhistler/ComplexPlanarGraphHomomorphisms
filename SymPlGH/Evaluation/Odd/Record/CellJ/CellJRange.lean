module

public import SymPlGH.Evaluation.Odd.Fine.CutLoopProjection

/-!
# The range of the comparison code on two host letters (Section 15)

Lemma 15.17 (on the pair C (x) C impose, simultaneously: the two grades add to zero (Section
15); both ends of the first letter carry one position i of Z and both ends of the second one position j, with no
relation between i and j; and the projection onto the crossed commutants L on each letter. The range J is
an actual neutral object (Section 15); on opened copies these are commuting orthogonal projections, so their product
is one actual orthogonal projection), Lemma 15.17 (the loop projection of the whole host, its Z controls matched, the
projection onto L is actual before any individual cut).

At a cut with crossings and a vacuum on the range of its vacuum projection (`CutVacuumCentre`):

* `CutStrands.totalZero`: the total-zero projection `∑_g Π_g ⊗ Π_(-g)` on two host letters, a self-adjoint idempotent
  (`totalZero_idem`, `totalZero_adjoint`);
* `CutVacuumCentre.jUncutRange`: the loop projection of the whole host on each of the two letters, with total grade
  zero, `(Λ ⊗ Λ) ∑_g Π_g ⊗ Π_(-g)`; the two factors commute (`loopPair_comm_totalZero`, from `whole_loopProjH_comm`),
  so it is a self-adjoint idempotent (`jUncutRange_idem`, `jUncutRange_adjoint`). Its range `J′` contains the range
  `J` of Lemma 15.17, which also imposes one position of `Z` at both ends of each letter: `J` is the sum over the pairs
  `(i, j)` of positions of the cuts of `J′` by `p_i` at both ends of the first letter and by `p_j` at both ends of the
  second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutStrands

variable (K : CutStrands R)

/-- The host projections are orthogonal idempotents. -/
theorem hostProj_comp_ite (g h : K.KR.ι × K.KL.ι) :
    K.hostProj g ≫ K.hostProj h = if g = h then K.hostProj g else 0 :=
  K.host.orth g h

/-- **The total-zero projection on two host letters** (Lemma 15.17: the two grades add to zero):
`∑_g Π_g ⊗ Π_(-g)`. -/
def totalZero : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  ∑ g, K.hostProj g ⊗ₘ K.hostProj (-g)

/-- Tensor products of opposite host projections are orthogonal idempotents. -/
theorem tensor_hostProj_comp (g h : K.KR.ι × K.KL.ι) :
    (K.hostProj g ⊗ₘ K.hostProj (-g)) ≫ (K.hostProj h ⊗ₘ K.hostProj (-h)) =
      if g = h then K.hostProj g ⊗ₘ K.hostProj (-g) else 0 := by
  rw [tensorHom_comp_tensorHom, K.hostProj_comp_ite, K.hostProj_comp_ite]
  by_cases e : g = h
  · subst e
    simp
  · have e' : -g ≠ -h := fun e'' => e (neg_injective e'')
    rw [ite_eq_right e, ite_eq_right e', ite_eq_right e, MonoidalCategory.tensorHom_def,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

/-- The total-zero projection is idempotent. -/
theorem totalZero_idem : K.totalZero ≫ K.totalZero = K.totalZero := by
  unfold totalZero
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single g]
  · rw [K.tensor_hostProj_comp, ite_eq_left rfl]
  · intro h _ hne
    rw [K.tensor_hostProj_comp, ite_eq_right (Ne.symm hne)]
  · intro h
    exact absurd (Finset.mem_univ g) h

/-- The total-zero projection is self-adjoint. -/
theorem totalZero_adjoint : D.adjoint K.totalZero = K.totalZero := by
  unfold totalZero
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [adjoint_tensorHom', K.hostProj_adjoint, K.hostProj_adjoint]

end CutStrands

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The loop projections on both letters commute with the total-zero projection** (Lemma 15.17: on opened copies
these are commuting orthogonal projections): the loop projection of the whole host commutes with every grade
projection (`whole_loopProjH_comm`). -/
theorem loopPair_comm_totalZero :
    (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.totalZero =
      K.totalZero ≫ (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) := by
  unfold CutStrands.totalZero
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, W.whole_loopProjH_comm (W.hostCut_proj g),
    W.whole_loopProjH_comm (W.hostCut_proj (-g))]

/-- **The range of the comparison code before the end cuts by `Z`** (Lemma 15.17): the loop projection of the whole host
on each of the two letters, with total grade zero. -/
def jUncutRange : K.hostObj ⊗ K.hostObj ⟶ K.hostObj ⊗ K.hostObj :=
  (W.whole.loopProjH ⊗ₘ W.whole.loopProjH) ≫ K.totalZero

/-- The range projection before the end cuts is idempotent. -/
theorem jUncutRange_idem : W.jUncutRange ≫ W.jUncutRange = W.jUncutRange := by
  unfold jUncutRange
  rw [Category.assoc, ← Category.assoc K.totalZero, ← W.loopPair_comm_totalZero, Category.assoc, K.totalZero_idem,
    ← Category.assoc, tensorHom_comp_tensorHom, W.whole.loopProjH_idem]

/-- The range projection before the end cuts is self-adjoint. -/
theorem jUncutRange_adjoint : D.adjoint W.jUncutRange = W.jUncutRange := by
  unfold jUncutRange
  rw [D.adjoint_comp, K.totalZero_adjoint, adjoint_tensorHom', W.whole.adjoint_loopProjH, ← W.loopPair_comm_totalZero]

end CutVacuumCentre

namespace CutCrossingsCore

variable {K : CutStrands R} (Cr : CutCrossingsCore K)

/-- **The product of the comparison code on two pairs of host letters, before scaling** (Lemma 15.17: the product
(x_1, y_1)(x_2, y_2) := the sum of (nu(x_2' (x) x_1'), nu(y_1' (x) y_2)), r_(J,C)(x_1 (x) y_1 (x) x_2) = the sum of
x_2' (x) x_1' (x) y_1'): the pair `(x_1, y_1)` passes the third letter `x_2` by the cable of the host cable
(`hostCable3`), then the host product multiplies `x_2' x_1'` and `y_1' y_2`. -/
def pairMulRaw : (K.hostObj ⊗ K.hostObj) ⊗ (K.hostObj ⊗ K.hostObj) ⟶ K.hostObj ⊗ K.hostObj :=
  (α_ (K.hostObj ⊗ K.hostObj) K.hostObj K.hostObj).inv ≫ (Cr.hostCable3 ▷ K.hostObj) ≫
    (α_ K.hostObj (K.hostObj ⊗ K.hostObj) K.hostObj).hom ≫ (K.hostObj ◁ (α_ K.hostObj K.hostObj K.hostObj).hom) ≫
    (α_ K.hostObj K.hostObj (K.hostObj ⊗ K.hostObj)).inv ≫ (K.hostMul ⊗ₘ K.hostMul)

end CutCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
