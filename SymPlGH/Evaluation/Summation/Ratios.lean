module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedRecordMarginalHeight
public import SymPlGH.Problem.ScaledRecordFamily
public import SymPlGH.Statement.CoordinateVariableProduct

/-!
# Ratios of entries in a family of finite type

Lemma 12.1 and the proof of Theorem 12.10. In a closed record family with finitely many rays at the
square arity `d * d`, the ratios `f b / f a` of two entries of one member,
with `f a ≠ 0`, form a finite set. Every pair of tuples is read through
one pullback to arity `d * d`, so finiteness at that single arity
suffices; the paper's root-of-unity statement is not needed for the
height bound. Consequently a normalized record has entries in one fixed
finite set and one common coordinate bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.Problem.CaiChen
open scoped BigOperators

variable {d : ℕ} {P : Presentation d}

/-- The first and second letters of a pair, as tuples of arity `d * d`. -/
def pairFirst (d : ℕ) : Fin (d * d) → Fin d := fun k => (finProdFinEquiv.symm k).1

/-- See `pairFirst`. -/
def pairSecond (d : ℕ) : Fin (d * d) → Fin d := fun k => (finProdFinEquiv.symm k).2

/-- The address map reading two tuples through one pullback. -/
def pairIndex {n : ℕ} (a b : Fin n → Fin d) : Fin n → Fin (d * d) :=
  fun i => finProdFinEquiv (a i, b i)

/-- The first projection of a paired index is the first tuple. -/
theorem pairFirst_comp {n : ℕ} (a b : Fin n → Fin d) : pairFirst d ∘ pairIndex a b = a := by
  funext i
  simp [pairFirst, pairIndex]

/-- The second projection of a paired index is the second tuple. -/
theorem pairSecond_comp {n : ℕ} (a b : Fin n → Fin d) : pairSecond d ∘ pairIndex a b = b := by
  funext i
  simp [pairSecond, pairIndex]

/-- The ratio read from a ray at the two pair tuples. -/
private def rayRatio (P : Presentation d) (ray : Submodule P.K ((Fin (d * d) → Fin d) → P.K)) : P.K := by
  classical
  exact if h : ∃ g : (Fin (d * d) → Fin d) → P.K, projectiveRay P.K g = ray ∧ g (pairFirst d) ≠ 0 then
    h.choose (pairSecond d) / h.choose (pairFirst d) else 0

private theorem rayRatio_eq (g : (Fin (d * d) → Fin d) → P.K) (live : g (pairFirst d) ≠ 0) :
    rayRatio P (projectiveRay P.K g) = g (pairSecond d) / g (pairFirst d) := by
  classical
  have key : ∀ g' : (Fin (d * d) → Fin d) → P.K, projectiveRay P.K g' = projectiveRay P.K g →
      g' (pairSecond d) / g' (pairFirst d) = g (pairSecond d) / g (pairFirst d) := by
    intro g' same
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff P.K g' g).mp same
    rw [← hc]
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul]
    have unit : (c : P.K) ≠ 0 := c.ne_zero
    by_cases zero : g' (pairFirst d) = 0
    · simp [zero]
    · field_simp
  unfold rayRatio
  split_ifs with h
  · exact key _ h.choose_spec.1
  · exact absurd ⟨g, rfl, live⟩ h

/-- Lemma 12.1: the entry ratios of all members of a closed family
with finitely many rays at arity `d * d` lie in one finite set. -/
theorem exists_finite_ratios (family : ClosedRecordFamily P)
    (finite : (projectiveRay P.K '' family.functions (d * d)).Finite) :
    ∃ ratios : Finset P.K, ∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ ratios := by
  classical
  refine ⟨finite.toFinset.image (rayRatio P), ?_⟩
  intro n f mem a b live
  let g : (Fin (d * d) → Fin d) → P.K := fun c => f (c ∘ pairIndex a b)
  have gmem : g ∈ family.functions (d * d) := family.reindex mem (pairIndex a b)
  have gFirst : g (pairFirst d) = f a := by
    change f (pairFirst d ∘ pairIndex a b) = f a
    rw [pairFirst_comp]
  have gSecond : g (pairSecond d) = f b := by
    change f (pairSecond d ∘ pairIndex a b) = f b
    rw [pairSecond_comp]
  refine Finset.mem_image.mpr ⟨projectiveRay P.K g, ?_, ?_⟩
  · exact finite.mem_toFinset.mpr ⟨g, gmem, rfl⟩
  · rw [rayRatio_eq g (gFirst ▸ live), gFirst, gSecond]

/-- The same ratios for the nonzero rescalings of the family. -/
theorem exists_finite_scaled_ratios (family : ClosedRecordFamily P)
    (finite : (projectiveRay P.K '' family.functions (d * d)).Finite) :
    ∃ ratios : Finset P.K, ∀ n (f : (Fin n → Fin d) → P.K), f ∈ family.scaled.functions n →
      ∀ a b, f a ≠ 0 → f b / f a ∈ ratios := by
  obtain ⟨ratios, mem⟩ := exists_finite_ratios family finite
  refine ⟨ratios, ?_⟩
  rintro n _ ⟨c, hc, f, hf, rfl⟩ a b live
  have fa : f a ≠ 0 := by
    intro zero
    apply live
    simp [zero]
  have same : (c • f) b / (c • f) a = f b / f a := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [same]
  exact mem n f hf a b fa

/-- One common denominator and numerator bound for all members of a
finite set of field elements. -/
theorem coordinateBound_of_mem_finset (values : Finset P.K) {x : P.K} (mem : x ∈ values) :
    P.CoordinateBound (commonDenominator (values.biUnion P.coordinateValues))
      (commonNumeratorBound (values.biUnion P.coordinateValues)) x := by
  classical
  have leaf : ∀ i, P.coordinates x i ∈ values.biUnion P.coordinateValues := fun i =>
    Finset.mem_biUnion.mpr ⟨x, mem, P.coordinate_mem_coordinateValues x i⟩
  refine ⟨commonDenominator_pos _, fun i => ⟨commonNumerator (values.biUnion P.coordinateValues) (P.coordinates x i), ?_, ?_⟩⟩
  · exact (commonNumerator_eq _ (leaf i)).symm
  · exact commonNumerator_natAbs_le _ (leaf i)

end SymPlGH.Evaluation.Summation
