module

public import SymPlGH.Core.UnitObservationRatios
public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite rays from unit-valued Hermitian observations

A finite set of actual tests spans the state space. If an actual
state is not on a ray of one of these tests, its observation puts
every state in finitely many proper subspaces. Induction on the
dimension bounds the rays in each subspace.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

section UnitGram

variable {K V : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A conjugate-linear pairing that is anisotropic on the diagonal
has only finitely many state rays if all actual pairings lie in a
single finitely generated multiplicative group or are zero. -/
theorem finite_projectiveRays_of_unitGram
    (conjugate : K →+* K) (involutive : Function.Involutive conjugate)
    (gram : V →ₛₗ[conjugate] (V →ₗ[K] K))
    (anisotropic : ∀ v, gram v v = 0 → v = 0)
    (group : Subgroup Kˣ) (fg : group.FG) (states : Set V)
    (observes : ∀ a ∈ states, ∀ b ∈ states, gram a b ∈ unitValuesWithZero group) :
    (projectiveRay K '' states).Finite := by
  classical
  suffices all : ∀ d : ℕ, ∀ W : Submodule K V, Module.finrank K W = d →
      (projectiveRay K '' (states ∩ (W : Set V))).Finite by
    simpa using all _ ⊤ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d lower =>
    intro W dim
    let points : Set V := states ∩ (W : Set V)
    let U := Submodule.span K points
    have span_le : U ≤ W := Submodule.span_le.mpr (fun _ h => by exact h.2)
    rcases lt_or_eq_of_le span_le with smaller | spans
    · have drop : Module.finrank K U < d :=
        dim ▸ Submodule.finrank_lt_finrank_of_lt smaller
      apply (lower _ drop U rfl).subset
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,⟨hx.1, Submodule.subset_span (s := points) hx⟩,rfl⟩
    obtain ⟨B,basis_in,span_eq⟩ :=
      (Submodule.fg_span_iff_fg_span_finset_subset points).mp
        (IsNoetherian.noetherian U)
    let g (i : B) : V := i.val
    have g_mem (i : B) : g i ∈ points := basis_in i.property
    have g_span : Submodule.span K (Set.range g) = W := by
      have range : Set.range g = (B : Set V) := Subtype.range_coe
      rw [range,← span_eq]
      exact spans
    let frame : Set (Submodule K V) := insert ⊥ (projectiveRay K '' (B : Set V))
    have frame_finite : frame.Finite := (B.finite_toSet.image _).insert _
    by_cases complete : (projectiveRay K '' points) ⊆ frame
    · exact frame_finite.subset complete
    obtain ⟨_,⟨t,ht,rfl⟩,t_out⟩ := Set.not_subset.mp complete
    obtain ⟨coeff,expansion⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (show t ∈ Submodule.span K (Set.range g) from g_span.symm ▸ ht.2)
    have compare (u : V) : gram t u =
        ∑ i : B, conjugate (coeff i) * gram (g i) u := by
      rw [← expansion,map_sum]
      simp only [map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    obtain ⟨ratios,finite_ratios,read⟩ :=
      exists_finite_unit_observation_ratios group fg (fun i : B => conjugate (coeff i))
    let tests : Set V := insert 0 ((fun p : B × K => conjugate p.2 • g p.1) '' ratios)
    have tests_finite : tests.Finite := (finite_ratios.image _).insert _
    have test_mem (v : V) (hv : v ∈ tests) : v ∈ W := by
      rcases hv with hv | ⟨p,_,rfl⟩
      · rw [Set.mem_singleton_iff.mp hv]
        exact W.zero_mem
      · exact W.smul_mem _ (g_mem p.1).2
    have test_ray (v : V) (hv : v ∈ tests) : projectiveRay K v ∈ frame := by
      rcases hv with hv | ⟨p,_,rfl⟩
      · rw [Set.mem_singleton_iff.mp hv,projectiveRay_zero]
        exact Set.mem_insert _ _
      · by_cases zero : conjugate p.2 = 0
        · simp only [zero,zero_smul,projectiveRay_zero,frame,Set.mem_insert_iff,true_or]
        · rw [projectiveRay_smul_nonzero K _ zero]
          exact Set.mem_insert_of_mem _ ⟨g p.1,p.1.property,rfl⟩
    let kernel (v : V) : Submodule K V := W ⊓ LinearMap.ker (gram (t-v))
    have proper (v : V) (hv : v ∈ tests) : kernel v < W := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro equal
      have diff : t-v ∈ W := W.sub_mem ht.2 (test_mem v hv)
      have mk : t-v ∈ kernel v := equal.symm ▸ diff
      have same : t-v = 0 := anisotropic _ (LinearMap.mem_ker.mp mk.2)
      exact t_out (sub_eq_zero.mp same ▸ test_ray v hv)
    have cover (u : V) (hu : u ∈ points) : ∃ v ∈ tests, u ∈ kernel v := by
      rcases read (fun i => gram (g i) u) (fun i => observes _ (g_mem i).1 _ hu.1)
        (gram t u) (observes _ ht.1 _ hu.1) (compare u) with zero | ⟨p,hp,eq⟩
      · refine ⟨0,Set.mem_insert _ _,hu.2,LinearMap.mem_ker.mpr ?_⟩
        rwa [sub_zero]
      · refine ⟨conjugate p.2 • g p.1,Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩,
          hu.2,LinearMap.mem_ker.mpr ?_⟩
        rw [map_sub,map_smulₛₗ,involutive,LinearMap.sub_apply,LinearMap.smul_apply,
          smul_eq_mul,eq,sub_self]
    have finite (v : V) (hv : v ∈ tests) :
        (projectiveRay K '' (states ∩ (kernel v : Set V))).Finite := by
      have drop : Module.finrank K (kernel v) < d :=
        dim ▸ Submodule.finrank_lt_finrank_of_lt (proper v hv)
      exact lower _ drop _ rfl
    apply (tests_finite.biUnion finite).subset
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,huv⟩ := cover u hu
    exact Set.mem_biUnion hv ⟨u,⟨hu.1,huv⟩,rfl⟩

end UnitGram

section Coordinates

variable {I K : Type*} [Field K] [Fintype I]

/-- The ordinary coordinate pairing with field conjugation on
the tester. -/
def coordinateGram (conjugate : K →+* K) : (I → K) →ₛₗ[conjugate] ((I → K) →ₗ[K] K) where
  toFun test :=
    { toFun := fun value => ∑ i, conjugate (test i) * value i
      map_add' := by
        intro x y
        simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        change (∑ i, conjugate (test i) * (c * x i)) = c * ∑ i, conjugate (test i) * x i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro value
    simp [map_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro value
    change (∑ i, conjugate (c * x i) * value i) =
      conjugate c * ∑ i, conjugate (x i) * value i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,mul_assoc]

/-- The coordinate Gram pairing is the sum of conjugate products. -/
theorem coordinateGram_apply (conjugate : K →+* K) (x y : I → K) :
    coordinateGram conjugate x y = ∑ i, conjugate (x i) * y i := rfl

/-- The standard pairing over an embedded conjugation-stable field
is anisotropic. A group bound on its actual observations therefore
gives finite raw type at the given boundary. -/
theorem finite_projectiveRays_of_coordinateUnitGram [NumberField K]
    (embed : K →+* ℂ) (conjugate : K →+* K)
    (conjugates : ∀ a, embed (conjugate a) = star (embed a))
    (group : Subgroup Kˣ) (fg : group.FG) (states : Set (I → K))
    (closed : ∀ a ∈ states, ∀ b ∈ states,
      (∑ i, conjugate (a i) * b i) ∈ unitValuesWithZero group) :
    (projectiveRay K '' states).Finite := by
  have twice : Function.Involutive conjugate := by
    intro a
    apply embed.injective
    rw [conjugates,conjugates,star_star]
  have definite : ∀ x : I → K, coordinateGram conjugate x x = 0 → x = 0 := by
    intro x zero
    have mapped := congrArg embed zero
    simp only [coordinateGram_apply,map_sum,map_mul,conjugates,map_zero] at mapped
    have normZero : (∑ i, Complex.normSq (embed (x i))) = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zero,Complex.ofReal_sum]
      simpa only [Complex.star_def,← Complex.normSq_eq_conj_mul_self] using mapped
    have all := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (embed (x i)))).mp
      normZero
    funext i
    apply embed.injective
    rw [Pi.zero_apply,map_zero]
    exact Complex.normSq_eq_zero.mp (all i (Finset.mem_univ i))
  exact finite_projectiveRays_of_unitGram conjugate twice (coordinateGram conjugate)
    definite group fg states closed

end Coordinates

end SymPlGH
