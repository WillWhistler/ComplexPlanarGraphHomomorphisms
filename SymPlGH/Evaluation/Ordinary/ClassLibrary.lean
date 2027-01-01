module

public import SymPlGH.Evaluation.Parity.Duplicate
public import SymPlGH.Problem.Ordinary.OrdinaryBoundarySeam
public import SymPlGH.Problem.Native.NativeBoundarySeam

/-!
# The class library of an ordinary sheet

Lemmas 6.1 and 17.2 (at an all-even boundary the phase is one, and the
parity calculus has finite raw type at every typed boundary), Theorem 17.5 (the library of class tensors on the
even strand). For a cover `π : C' → C` of the physical colours
over the classes with fibres of one size `t`, the class tensors whose pullback
along `π` is, up to a nonzero scalar, a physical boundary tensor of the table
`M'` form an ordered tensor library on the classes (`pullLibrary`): seams
contract a class index with the factor `t` per contracted port
(`seam_coverPullback`), reflections and block rotations commute with the
pullback. Its rays at every boundary are finite when the physical table has
finite raw type (`pullLibrary_finite`), the pullback being injective.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity
open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {C' C : Type} [Fintype C'] [DecidableEq C'] [Fintype C] [DecidableEq C] {π : C' → C} {t : ℕ}

/-- A sum over physical colours of a class function is `t` times the sum
over classes. -/
theorem sum_comp_cover (h : UniformCover π t) (G : C → ℂ) :
    ∑ x, G (π x) = (t : ℂ) * ∑ c, G c := by
  rw [← Finset.sum_fiberwise Finset.univ π (fun x => G (π x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 1
  rw [← h c, Fintype.card_subtype]

/-- The same over `b` independent ports. -/
theorem sum_comp_cover_pi (h : UniformCover π t) :
    ∀ (b : ℕ) (G : (Fin b → C) → ℂ),
      ∑ z : Fin b → C', G (fun i => π (z i)) = (t : ℂ) ^ b * ∑ w : Fin b → C, G w
  | 0, G => by
    simp only [Fintype.sum_unique, pow_zero, one_mul]
    congr 1
    funext i
    exact i.elim0
  | b + 1, G => by
    rw [← (Fin.consEquiv fun _ : Fin (b + 1) => C').sum_comp,
      ← (Fin.consEquiv fun _ : Fin (b + 1) => C).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have inner : ∀ x : C', ∑ z : Fin b → C', G (fun i => π (Fin.consEquiv (fun _ => C') (x, z) i)) =
        (t : ℂ) ^ b * ∑ w : Fin b → C, G (Fin.consEquiv (fun _ => C) (π x, w)) := by
      intro x
      have := sum_comp_cover_pi h b (fun w => G (Fin.consEquiv (fun _ => C) (π x, w)))
      convert this using 2
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simp only [inner]
    rw [← Finset.mul_sum, sum_comp_cover h (fun c => ∑ w : Fin b → C, G (Fin.consEquiv (fun _ => C) (c, w))),
      pow_succ]
    ring

/-- The seam contraction of pullbacks is `t^b` times the pullback of the
seam contraction. -/
theorem seam_coverPullback (h : UniformCover π t) {a b c : ℕ} (f : (Fin (a + b) → C) → ℂ)
    (g : (Fin (c + b) → C) → ℂ) :
    boundarySeamContraction (coverPullback (K := ℂ) (a + b) π f) (coverPullback (c + b) π g) =
      ((t : ℂ) ^ b) • coverPullback (a + c) π (boundarySeamContraction f g) := by
  funext pins
  simp only [boundarySeamContraction, coverPullback, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul]
  have e := sum_comp_cover_pi h b (fun w => f (Fin.append (fun i : Fin a => π (pins (Fin.castAdd c i))) w) *
    g (Fin.append (fun j : Fin c => π (pins (Fin.natAdd a j.rev))) w))
  rw [← e]
  refine Finset.sum_congr rfl fun z _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  · congr 1; funext i; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  · congr 1; funext i; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp

/-- The boundary seam is homogeneous in its left argument. -/
theorem seam_smul_left {a b c : ℕ} (r : ℂ) (f : (Fin (a + b) → C) → ℂ) (g : (Fin (c + b) → C) → ℂ) :
    boundarySeamContraction (r • f) g = r • boundarySeamContraction f g := by
  funext pins
  simp only [boundarySeamContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The boundary seam is homogeneous in its right argument. -/
theorem seam_smul_right {a b c : ℕ} (r : ℂ) (f : (Fin (a + b) → C) → ℂ) (g : (Fin (c + b) → C) → ℂ) :
    boundarySeamContraction f (r • g) = r • boundarySeamContraction f g := by
  funext pins
  simp only [boundarySeamContraction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The class library**: class tensors whose pullback along the cover is,
up to a nonzero scalar, a physical boundary tensor of `M'`. -/
def pullLibrary (M' : Matrix C' C' ℂ) (h : UniformCover π t) (ht : 0 < t) :
    OrderedTensorLibrary C ℂ where
  values m := {f | ∃ g ∈ orderedBoundaryGraphValues ({M'} : Set (Matrix C' C' ℂ)) m, ∃ c : ℂ,
    c ≠ 0 ∧ g = c • coverPullback (K := ℂ) m π f}
  joinSeam := by
    rintro a b c f g ⟨g₁, hg₁, c₁, hc₁, rfl⟩ ⟨g₂, hg₂, c₂, hc₂, rfl⟩
    refine ⟨_, ordinaryBoundaryGraphValues_joinSeam _ hg₁ hg₂, c₁ * c₂ * (t : ℂ) ^ b,
      mul_ne_zero (mul_ne_zero hc₁ hc₂) (pow_ne_zero _ (by exact_mod_cast ht.ne')), ?_⟩
    rw [seam_smul_left, seam_smul_right, seam_coverPullback h, smul_smul, smul_smul]
  reflect := by
    rintro a f ⟨g, hg, c, hc, rfl⟩
    exact ⟨_, reflectBoundaryTensor_actual _ hg, c, hc, rfl⟩
  rotateBlocks := by
    rintro a b f ⟨g, hg, c, hc, rfl⟩
    exact ⟨_, rotateBlockBoundaryTensor_actual _ hg, c, hc, rfl⟩

/-- **Finite raw type of the class library** from the physical finite raw
type. -/
theorem pullLibrary_finite (M' : Matrix C' C' ℂ) (h : UniformCover π t) (ht : 0 < t)
    (frt : OrdinaryFRT M') (m : ℕ) :
    (projectiveRay ℂ '' (pullLibrary M' h ht).values m).Finite := by
  refine SymPlGH.finite_projectiveRay_of_injective_linear_image ℂ (coverPullback m π)
    (coverPullback_injective m (h.surjective ht)) _ ?_
  refine ((ordinaryFRT_iff_distinct M').mp frt m).subset ?_
  rintro r ⟨_, ⟨f, ⟨g, hg, c, hc, hgc⟩, rfl⟩, rfl⟩
  refine ⟨g, hg, ?_⟩
  rw [hgc, SymPlGH.projectiveRay_smul_nonzero ℂ c hc]

end SymPlGH.Evaluation.Ordinary
