module

public import SymPlGH.Evaluation.Odd.Record.PhaseMemberTrace
public import SymPlGH.Statement.FieldColumnBasis

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace form: projections and flagged columns by Gram matrices

Lemma 15.24 (all coordinates use inner products linear in the second variable; the projection of `B` onto the common
fixed space is `BK(K^*GK)^{-1}K^*G`, and independent columns of this product are kept;
the coordinate of a projected ambient vector is `G^{-1} B^* e_i`).

For maps `X, Y : R → F` (matrices with columns `R.Reg × Unit`) the trace form is `⟨X, Y⟩ = tr(X^* Y)`; it is
anisotropic (trace positivity).

* `eq_proj_of_gram`: for a self-adjoint `P` fixing a family `g` whose span contains `P v`, any solution `λ` of
  `∑_l ⟨g_i, g_l⟩ λ_l = ⟨g_i, v⟩` gives `∑ λ_l g_l = P v`.
* `mem_span_flagged_gram`, `linearIndependent_flagged_gram`: the members of a family at the flagged columns of
  its Gram matrix span the family and are linearly independent.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement.FieldSolve (Flagged colVec colVec_mem_span_flagged linearIndependent_flagged)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **The trace form** `⟨X, Y⟩ = tr(X^* Y)`. -/
def trForm {m : Type} [Fintype m] (X Y : Matrix m (R.Reg × Unit) L.K) : L.K := Matrix.trace (R.adj X * Y)

section Form

variable {m : Type} [Fintype m]

omit [Fintype m] in
/-- The adjoint of a linear combination is the combination of the adjoints with conjugated coefficients. -/
theorem adj_lincomb {k : Type} {ι : Type} [Fintype ι] (a : ι → L.K) (X : ι → Matrix m k L.K) :
    R.adj (∑ i, a i • X i) = ∑ i, R.conj (a i) • R.adj (X i) := by
  ext p q
  simp [RecordDatum.adj, Matrix.sum_apply, map_sum]

/-- The trace form is linear in its second argument. -/
theorem trForm_sum_right {ι : Type} [Fintype ι] (X : Matrix m (R.Reg × Unit) L.K) (b : ι → L.K)
    (Y : ι → Matrix m (R.Reg × Unit) L.K) :
    trForm R X (∑ j, b j • Y j) = ∑ j, b j * trForm R X (Y j) := by
  simp only [trForm, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

/-- The trace form is conjugate-linear in its first argument. -/
theorem trForm_sum_left {ι : Type} [Fintype ι] (a : ι → L.K) (X : ι → Matrix m (R.Reg × Unit) L.K)
    (Y : Matrix m (R.Reg × Unit) L.K) :
    trForm R (∑ i, a i • X i) Y = ∑ i, R.conj (a i) * trForm R (X i) Y := by
  simp only [trForm, adj_lincomb, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]

/-- The trace form of two linear combinations is the double sum of the trace forms with the conjugated left and the
right coefficients. -/
theorem trForm_sum_sum {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → L.K) (X : ι → Matrix m (R.Reg × Unit) L.K)
    (b : κ → L.K) (Y : κ → Matrix m (R.Reg × Unit) L.K) :
    trForm R (∑ i, a i • X i) (∑ j, b j • Y j) = ∑ i, ∑ j, R.conj (a i) * b j * trForm R (X i) (Y j) := by
  rw [trForm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trForm_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A self-adjoint `P` moves across the trace form: `⟨P X, Y⟩ = ⟨X, P Y⟩`. -/
theorem trForm_selfAdj (P : Matrix m m L.K) (hP : R.adj P = P) (X Y : Matrix m (R.Reg × Unit) L.K) :
    trForm R (P * X) Y = trForm R X (P * Y) := by
  simp only [trForm]
  rw [R.adj_mul, hP, Matrix.mul_assoc]

variable (laws : R.Laws)

include laws in
/-- **The trace form is anisotropic.** -/
theorem trForm_self_eq_zero (X : Matrix m (R.Reg × Unit) L.K) (h : trForm R X X = 0) : X = 0 :=
  PhaseMember.eq_zero_of_trace_adj_mul laws X h

include laws in
/-- **The projection by a Gram solve** (Lemma 15.24; the coordinate of a projected ambient vector is
`G^{-1} B^* e_i`): for `P` self-adjoint fixing the family `g`, with `P v` in its span, a solution `λ` of
`∑_l ⟨g_i, g_l⟩ λ_l = ⟨g_i, v⟩` gives `∑ λ_l g_l = P v`. -/
theorem eq_proj_of_gram (P : Matrix m m L.K) (hP : R.adj P = P) {k : ℕ} (g : Fin k → Matrix m (R.Reg × Unit) L.K)
    (hg : ∀ i, P * g i = g i) (v : Matrix m (R.Reg × Unit) L.K)
    (hv : P * v ∈ Submodule.span L.K (Set.range g)) (lam : Fin k → L.K)
    (hlam : ∀ i, ∑ l, trForm R (g i) (g l) * lam l = trForm R (g i) v) :
    ∑ l, lam l • g l = P * v := by
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hv
  have hw : ∀ i, trForm R (g i) (∑ l, (lam l - μ l) • g l) = 0 := by
    intro i
    have h1 : trForm R (g i) (P * v) = trForm R (g i) v := by rw [← trForm_selfAdj P hP, hg]
    rw [← hμ, trForm_sum_right] at h1
    rw [trForm_sum_right]
    have h2 : ∑ l, (lam l - μ l) * trForm R (g i) (g l) =
        ∑ l, trForm R (g i) (g l) * lam l - ∑ l, μ l * trForm R (g i) (g l) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h2, hlam i, h1, sub_self]
  have h0 : ∑ l, (lam l - μ l) • g l = 0 := by
    refine trForm_self_eq_zero laws _ ?_
    conv_lhs => rw [trForm_sum_left]
    simp [hw]
  have h3 : ∑ l, (lam l - μ l) • g l = ∑ l, lam l • g l - ∑ l, μ l • g l := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => sub_smul _ _ _
  rw [h3, sub_eq_zero] at h0
  rw [h0, hμ]

end Form

section Gram

variable {m : Type} [Fintype m] {n : ℕ}

variable (R) in
/-- The Gram matrix of a family in the trace form. -/
def gramMat (h : Fin n → Matrix m (R.Reg × Unit) L.K) : Matrix (Fin n) (Fin n) L.K :=
  Matrix.of fun i j => trForm R (h i) (h j)

/-- The trace form against the members of a family, as a linear map. -/
def formMap (h : Fin n → Matrix m (R.Reg × Unit) L.K) : Matrix m (R.Reg × Unit) L.K →ₗ[L.K] (Fin n → L.K) where
  toFun v i := trForm R (h i) v
  map_add' v w := funext fun i => by simp [trForm, Matrix.mul_add, Matrix.trace_add]
  map_smul' a v := funext fun i => by simp [trForm, Matrix.mul_smul, Matrix.trace_smul]

/-- Column `k` of the Gram matrix of a family is the trace-form map of the family at member `k`. -/
theorem colVec_gramMat (h : Fin n → Matrix m (R.Reg × Unit) L.K) (k : Fin n) :
    colVec (gramMat R h) k = formMap h (h k) := rfl

variable (laws : R.Laws)

include laws in
/-- A vector in the span of a family whose trace forms against all members vanish is zero. -/
theorem eq_zero_of_formMap (h : Fin n → Matrix m (R.Reg × Unit) L.K) (v : Matrix m (R.Reg × Unit) L.K)
    (hv : v ∈ Submodule.span L.K (Set.range h)) (h0 : formMap h v = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L.K).mp hv
  refine trForm_self_eq_zero laws _ ?_
  rw [trForm_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun h0 i
  change trForm R (h i) (∑ j, a j • h j) = 0 at this
  rw [this, mul_zero]

include laws in
/-- **The flagged columns of the Gram matrix span the family.** -/
theorem mem_span_flagged_gram (h : Fin n → Matrix m (R.Reg × Unit) L.K) (k : Fin n) :
    h k ∈ Submodule.span L.K (h '' {j | Flagged (gramMat R h) j}) := by
  have hc := colVec_mem_span_flagged (gramMat R h) k
  have himg : colVec (gramMat R h) '' {j | Flagged (gramMat R h) j} =
      formMap h '' (h '' {j | Flagged (gramMat R h) j}) := by
    rw [Set.image_image]
    rfl
  rw [himg, ← Submodule.map_span, colVec_gramMat] at hc
  obtain ⟨s, hs, hse⟩ := hc
  have hsub : h k - s = 0 := by
    refine eq_zero_of_formMap laws h _ ?_ (by rw [map_sub, hse, sub_self])
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩) ?_
    refine (Submodule.span_mono ?_) hs
    rintro _ ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩
  rw [sub_eq_zero.mp hsub]
  exact hs

include laws in
/-- **The span of the flagged members is the span of the family.** -/
theorem span_flagged_gram (h : Fin n → Matrix m (R.Reg × Unit) L.K) :
    Submodule.span L.K (h '' {j | Flagged (gramMat R h) j}) = Submodule.span L.K (Set.range h) := by
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact mem_span_flagged_gram laws h k

/-- **The flagged members are linearly independent.** -/
theorem linearIndependent_flagged_gram (h : Fin n → Matrix m (R.Reg × Unit) L.K) :
    LinearIndependent L.K (fun k : {k // Flagged (gramMat R h) k} => h k.1) :=
  LinearIndependent.of_comp (formMap h) (linearIndependent_flagged (gramMat R h))

end Gram

end SymPlGH.Evaluation.Odd.Record.JoinAlg
