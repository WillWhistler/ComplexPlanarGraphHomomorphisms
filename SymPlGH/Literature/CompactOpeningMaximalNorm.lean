module

public import SymPlGH.Literature.CompactOpeningHilbertRepresentation
public import SymPlGH.Literature.CompactOpeningRegularRepresentation

/-!
# The maximal norm of an algebraically bounded dagger category

At a fixed Hilbert universe, the maximal norm is the supremum of the
operator norms in the Hilbert dagger representations. Algebraic square
bounds make this supremum finite. The faithful regular row supplies
definiteness at the universe of the original Hom spaces.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ComplexDagger

open CategoryTheory ContinuousLinearMap

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
variable (d : ComplexDagger C) {X Y Z : C}

variable (bounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.SquareBound f r)

/-- The completed regular row as a bounded Hilbert dagger representation. -/
def RowState.hilbertRepresentation {P : C} (h : RowState d P) :
    HilbertStarRepresentation.{u,v,v} d where
  obj := h.Hilbert
  map := fun {_ _} =>
    { toFun := h.regular bounds
      map_add' := h.regular_add bounds
      map_smul' := h.regular_smul bounds }
  map_id := h.regular_id bounds
  map_comp := h.regular_comp bounds
  map_adjoint := h.regular_adjoint bounds

/-- The operator norm values of an arrow in all representations at the
chosen Hilbert universe. -/
def hilbertNormValues (f : X ⟶ Y) : Set ℝ :=
  Set.range fun R : HilbertStarRepresentation.{u,v,w} d => ‖R.map f‖

/-- The supremum of the operator norm values at the chosen Hilbert universe. -/
def maximalNorm (f : X ⟶ Y) : ℝ :=
  sSup (hilbertNormValues.{u,v,w} d f)

/-- The set of Hilbert norm values is nonempty. -/
theorem hilbertNormValues_nonempty (f : X ⟶ Y) :
    (hilbertNormValues.{u,v,w} d f).Nonempty :=
  ⟨_, HilbertStarRepresentation.zero, rfl⟩

include bounds in
/-- The set of Hilbert norm values is bounded above. -/
theorem hilbertNormValues_bddAbove (f : X ⟶ Y) :
    BddAbove (hilbertNormValues.{u,v,w} d f) := by
  obtain ⟨r, hr⟩ := bounds f
  refine ⟨Real.sqrt r, ?_⟩
  rintro _ ⟨R, rfl⟩
  exact R.norm_map_le_of_squareBound hr

include bounds in
/-- The maximal norm is the least upper bound of all representation norms. -/
theorem maximalNorm_isLUB (f : X ⟶ Y) :
    IsLUB (hilbertNormValues.{u,v,w} d f) (maximalNorm.{u,v,w} d f) :=
  isLUB_csSup (hilbertNormValues_nonempty d f) (hilbertNormValues_bddAbove d bounds f)

include bounds in
/-- Every Hilbert star representation is bounded by the maximal norm. -/
theorem norm_map_le_maximalNorm (R : HilbertStarRepresentation.{u,v,w} d) (f : X ⟶ Y) :
    ‖R.map f‖ ≤ maximalNorm.{u,v,w} d f :=
  (maximalNorm_isLUB d bounds f).1 ⟨R, rfl⟩

/-- The maximal norm is at most any uniform bound over representations. -/
theorem maximalNorm_le_of_forall (f : X ⟶ Y) {r : ℝ}
    (h : ∀ R : HilbertStarRepresentation.{u,v,w} d, ‖R.map f‖ ≤ r) :
    maximalNorm.{u,v,w} d f ≤ r :=
  csSup_le (hilbertNormValues_nonempty d f) (by rintro _ ⟨R, rfl⟩; exact h R)

include bounds in
/-- The maximal norm is nonnegative. -/
theorem maximalNorm_nonneg (f : X ⟶ Y) : 0 ≤ maximalNorm.{u,v,w} d f :=
  (norm_nonneg _).trans (norm_map_le_maximalNorm d bounds HilbertStarRepresentation.zero f)

/-- The maximal norm of zero is zero. -/
@[simp]
theorem maximalNorm_zero : maximalNorm.{u,v,w} d (0 : X ⟶ Y) = 0 := by
  unfold maximalNorm hilbertNormValues
  have h : (Set.range fun R : HilbertStarRepresentation.{u,v,w} d => ‖R.map (0 : X ⟶ Y)‖) = {0} := by
    ext r
    constructor
    · rintro ⟨R, rfl⟩
      simp
    · rintro (rfl : r = 0)
      exact ⟨HilbertStarRepresentation.zero, by simp⟩
  rw [h, csSup_singleton]

include bounds in
/-- The maximal norm is subadditive. -/
theorem maximalNorm_add_le (f g : X ⟶ Y) :
    maximalNorm.{u,v,w} d (f + g) ≤ maximalNorm.{u,v,w} d f + maximalNorm.{u,v,w} d g := by
  apply maximalNorm_le_of_forall d
  intro R
  rw [map_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_map_le_maximalNorm d bounds R f) (norm_map_le_maximalNorm d bounds R g))

include bounds in
/-- The maximal norm is submultiplicative. -/
theorem maximalNorm_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    maximalNorm.{u,v,w} d (f ≫ g) ≤ maximalNorm.{u,v,w} d g * maximalNorm.{u,v,w} d f := by
  apply maximalNorm_le_of_forall d
  intro R
  rw [R.map_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_map_le_maximalNorm d bounds R g) (norm_map_le_maximalNorm d bounds R f)
      (norm_nonneg _) (maximalNorm_nonneg d bounds g))

include bounds in
private theorem maximalNorm_smul_le (z : ℂ) (f : X ⟶ Y) :
    maximalNorm.{u,v,w} d (z • f) ≤ ‖z‖ * maximalNorm.{u,v,w} d f := by
  apply maximalNorm_le_of_forall d
  intro R
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_map_le_maximalNorm d bounds R f) (norm_nonneg _)

include bounds in
/-- The maximal norm is homogeneous. -/
theorem maximalNorm_smul (z : ℂ) (f : X ⟶ Y) :
    maximalNorm.{u,v,w} d (z • f) = ‖z‖ * maximalNorm.{u,v,w} d f := by
  by_cases live : z = 0
  · subst z
    simp only [zero_smul, maximalNorm_zero, norm_zero, zero_mul]
  · refine le_antisymm (maximalNorm_smul_le d bounds z f) ?_
    have h := maximalNorm_smul_le.{u,v,w} d bounds z⁻¹ (z • f)
    rw [inv_smul_smul₀ live, norm_inv] at h
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr live)).mp h

/-- The maximal norm is invariant under the adjoint. -/
theorem maximalNorm_adjoint (f : X ⟶ Y) : maximalNorm.{u,v,w} d (d.adjoint f) = maximalNorm.{u,v,w} d f := by
  have read (R : HilbertStarRepresentation.{u,v,w} d) : ‖R.map (d.adjoint f)‖ = ‖R.map f‖ := by
    rw [R.map_adjoint, LinearIsometryEquiv.norm_map]
  unfold maximalNorm hilbertNormValues
  exact congrArg (fun g : HilbertStarRepresentation.{u,v,w} d → ℝ => sSup (Set.range g))
    (funext read)

include bounds in
/-- The maximal norm satisfies the C*-identity on each algebraic Hom space. -/
theorem maximalNorm_cstar (f : X ⟶ Y) :
    maximalNorm.{u,v,w} d (f ≫ d.adjoint f) = (maximalNorm.{u,v,w} d f) ^ 2 := by
  apply le_antisymm
  · exact (maximalNorm_comp_le.{u,v,w} d bounds f (d.adjoint f)).trans_eq
      (by rw [maximalNorm_adjoint, pow_two])
  · have upper : maximalNorm.{u,v,w} d f ≤ Real.sqrt (maximalNorm.{u,v,w} d (f ≫ d.adjoint f)) := by
      apply maximalNorm_le_of_forall d
      intro R
      apply Real.le_sqrt_of_sq_le
      simpa only [R.map_comp, R.map_adjoint, ContinuousLinearMap.norm_adjoint_comp_self, ← pow_two]
        using norm_map_le_maximalNorm d bounds R (f ≫ d.adjoint f)
    calc
      (maximalNorm.{u,v,w} d f) ^ 2 ≤ (Real.sqrt (maximalNorm.{u,v,w} d (f ≫ d.adjoint f))) ^ 2 :=
        (sq_le_sq₀ (maximalNorm_nonneg d bounds f) (Real.sqrt_nonneg _)).mpr upper
      _ = _ := Real.sq_sqrt (maximalNorm_nonneg d bounds _)

include bounds in
/-- The faithful regular row at the source makes the maximal norm definite. -/
theorem maximalNorm_eq_zero_iff (hX : RowState d X) (f : X ⟶ Y) :
    maximalNorm.{u,v,v} d f = 0 ↔ f = 0 := by
  constructor
  · intro zero
    let R := hX.hilbertRepresentation d bounds
    have h := norm_map_le_maximalNorm d bounds R f
    have op : R.map f = 0 := norm_le_zero_iff.mp (zero ▸ h)
    have read : R.map f = R.map (0 : X ⟶ Y) := by rw [map_zero, op]
    exact RowState.regular_injective bounds hX read
  · rintro rfl
    exact maximalNorm_zero d

/-- The maximal norm as an additive group norm at a fixed source and target. -/
def maximalAddGroupNorm (hX : RowState d X) (Y : C) : AddGroupNorm (X ⟶ Y) where
  toFun := maximalNorm.{u,v,v} d
  map_zero' := maximalNorm_zero d
  add_le' := maximalNorm_add_le d bounds
  neg' := by
    intro f
    rw [← neg_one_smul ℂ f, maximalNorm_smul d bounds, norm_neg, norm_one, one_mul]
  eq_zero_of_map_eq_zero' f hf := (maximalNorm_eq_zero_iff d bounds hX f).mp hf


/-- The maximal-norm topology on an algebraic Hom space. -/
@[instance_reducible]
def maximalNormedAddCommGroup (hX : RowState d X) (Y : C) :
    NormedAddCommGroup (X ⟶ Y) :=
  (maximalAddGroupNorm d bounds hX Y).toNormedAddCommGroup

/-- Complex scalar multiplication for the maximal-norm topology. -/
@[instance_reducible]
def maximalNormedSpace (hX : RowState d X) (Y : C) :
    letI := maximalNormedAddCommGroup d bounds hX Y
    NormedSpace ℂ (X ⟶ Y) := by
  letI := maximalNormedAddCommGroup d bounds hX Y
  exact
    { (inferInstance : Module ℂ (X ⟶ Y)) with
      norm_smul_le z f := (maximalNorm_smul.{u,v,v} d bounds z f).le }

section Functor

universe u' v'

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D]
variable (e : ComplexDagger D) (F : C ⥤ D) [F.Additive] [F.Linear ℂ]

include bounds in
/-- The maximal norms in the same Hilbert universe make any linear
dagger functor contractive. -/
theorem maximalNorm_functor_map_le
    (dagger : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adjoint f) = e.adjoint (F.map f))
    (f : X ⟶ Y) :
    maximalNorm.{u',v',w} e (F.map f) ≤ maximalNorm.{u,v,w} d f := by
  apply maximalNorm_le_of_forall e
  intro T
  exact norm_map_le_maximalNorm d bounds (T.pullback F dagger) f

end Functor

end SymPlGH.ComplexDagger
