module

public import SymPlGH.Literature.CompactOpeningOrthogonalSum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal splitting of a sum of two scalar-simple objects

Let `A` and `B` be scalar-simple objects of a complex dagger category with no arrows between them, and let the adjoint
squares out of `A` and out of `B` be nonnegative scalars that vanish only on the zero arrow (the C⋆-positivity at `A`
and `B`). The scalar of an endomorphism is then a faithful state at `A` (`ScalarSimple.scalarRowState`), so
`Hom(A, N)` is a Hilbert space for `⟨g, g'⟩ = scalar of g' ≫ g†`, finite dimensional when `N` is resolved by copies of
`A` and `B` (`ScalarSimple.finiteDimensional_of_resolution`). An orthonormal basis `u_i` of `Hom(A, N)` and one `v_j`
of `Hom(B, N)` give `u_i' u_i† = δ`, `v_j' v_j† = δ`, and `Σ u_i† u_i + Σ v_j† v_j = 1_N`: the sum of the two range
projections fixes every inclusion of the resolution, hence is the identity
(`FiniteResolution.exists_orthonormal_split`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory ComplexDagger
open scoped InnerProductSpace

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

namespace ScalarSimple

variable {A : C} (h : ScalarSimple A)

/-- The scalars of a scalar-simple object: `c ↦ c • 𝟙`, a linear equivalence onto the endomorphisms. -/
def scalarCoeffEquiv : ℂ ≃ₗ[ℂ] (A ⟶ A) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (A ⟶ A) (𝟙 A))
    ⟨fun _ _ hab => smul_left_injective ℂ h.id_ne_zero hab, fun a => (h.scalar a).imp fun _ hc => hc.symm⟩

/-- **The scalar of an endomorphism** of a scalar-simple object. -/
def scalarCoeff : (A ⟶ A) →ₗ[ℂ] ℂ := h.scalarCoeffEquiv.symm.toLinearMap

/-- A scalar endomorphism is its coefficient times the identity. -/
theorem scalarCoeff_smul (a : A ⟶ A) : h.scalarCoeff a • 𝟙 A = a := h.scalarCoeffEquiv.apply_symm_apply a

/-- The scalar coefficient of `c` times the identity is `c`. -/
theorem scalarCoeff_eq {a : A ⟶ A} {c : ℂ} (ha : a = c • 𝟙 A) : h.scalarCoeff a = c := by
  rw [ha]
  exact h.scalarCoeffEquiv.symm_apply_apply c

/-- **The scalar state of a scalar-simple object**: under C⋆-positivity at `A` (adjoint squares out of `A` are
nonnegative scalars, zero only on the zero arrow) the scalar of an endomorphism is a faithful state at `A`. -/
def scalarRowState (pos : ∀ (Y : C) (g : A ⟶ Y) (c : ℂ), g ≫ d.adjoint g = c • 𝟙 A → 0 ≤ c.re)
    (faithful : ∀ (Y : C) (g : A ⟶ Y), g ≫ d.adjoint g = 0 → g = 0) : d.RowState A where
  functional := h.scalarCoeff
  hermitian a := by
    apply h.scalarCoeff_eq
    conv_lhs => rw [← h.scalarCoeff_smul a]
    rw [map_smulₛₗ, d.adjoint_id, starRingEnd_apply]
  positive Y g := pos Y g _ (h.scalarCoeff_smul _).symm
  faithful Y g hg := faithful Y g (by rw [← h.scalarCoeff_smul (g ≫ d.adjoint g), hg, zero_smul])

variable (pos : ∀ (Y : C) (g : A ⟶ Y) (c : ℂ), g ≫ d.adjoint g = c • 𝟙 A → 0 ≤ c.re)
  (faithful : ∀ (Y : C) (g : A ⟶ Y), g ≫ d.adjoint g = 0 → g = 0)

include h pos faithful in
/-- **An orthonormal basis of the arrows from a scalar-simple object**: under C⋆-positivity at `A`, when `Hom(A, N)`
is finite dimensional there are points `u_i : A → N` with `u_i' u_i† = δ` whose range projection `Σ u_i† u_i` fixes
every arrow `A → N`. -/
theorem exists_orthonormal_points {N : C} [FiniteDimensional ℂ (A ⟶ N)] :
    ∃ (m : ℕ) (u : Fin m → (A ⟶ N)),
      (∀ i i', u i' ≫ d.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 A) ∧
        ∀ g : A ⟶ N, g ≫ ∑ i, d.adjoint (u i) ≫ u i = g := by
  let τ := h.scalarRowState pos faithful
  have : FiniteDimensional ℂ (τ.Vectors N) := inferInstanceAs (FiniteDimensional ℂ (A ⟶ N))
  let b := stdOrthonormalBasis ℂ (τ.Vectors N)
  have hcomp : ∀ (x y : τ.Vectors N), (τ.vector N).symm y ≫ d.adjoint ((τ.vector N).symm x) = ⟪x, y⟫_ℂ • 𝟙 A :=
    fun x y => (h.scalarCoeff_smul _).symm
  refine ⟨_, fun i => (τ.vector N).symm (b i), fun i i' => ?_, fun g => ?_⟩
  · rw [hcomp, orthonormal_iff_ite.mp b.orthonormal i i']
  · have hg : ∑ i, ⟪b i, τ.vector N g⟫_ℂ • b i = τ.vector N g := b.sum_repr' _
    rw [Preadditive.comp_sum]
    have e : ∀ i, g ≫ d.adjoint ((τ.vector N).symm (b i)) ≫ (τ.vector N).symm (b i) =
        ⟪b i, τ.vector N g⟫_ℂ • (τ.vector N).symm (b i) := fun i => by
      rw [← Category.assoc, show g = (τ.vector N).symm (τ.vector N g) from rfl, hcomp, Linear.smul_comp,
        Category.id_comp, LinearEquiv.apply_symm_apply]
    rw [Finset.sum_congr rfl fun i _ => e i]
    have := congrArg (τ.vector N).symm hg
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.trans ((τ.vector N).symm_apply_apply g)

end ScalarSimple

section Split

variable {A B : C}

/-- The `A`-part of an arrow out of a label of the two-object family: itself on `A`, zero on `B`. -/
private def partA {N : C} : ∀ b : Bool, ((if b then B else A) ⟶ N) → (A ⟶ N)
  | true, _ => 0
  | false, y => y

/-- The `B`-part of an arrow out of a label of the two-object family: itself on `B`, zero on `A`. -/
private def partB {N : C} : ∀ b : Bool, ((if b then B else A) ⟶ N) → (B ⟶ N)
  | true, y => y
  | false, _ => 0

private theorem comp_mem_spanA (hA : ScalarSimple A) (hAB : ∀ g : A ⟶ B, g = 0) {N : C} :
    ∀ (b : Bool) (x : A ⟶ (if b then B else A)) (y : (if b then B else A) ⟶ N),
      x ≫ y ∈ Submodule.span ℂ {partA b y}
  | true, x, y => by
    rw [show x = 0 from hAB x, Limits.zero_comp]
    exact Submodule.zero_mem _
  | false, x, y => by
    obtain ⟨c, hc⟩ := hA.scalar x
    change x ≫ y ∈ Submodule.span ℂ {y}
    rw [hc, Linear.smul_comp, Category.id_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private theorem comp_mem_spanB (hB : ScalarSimple B) (hBA : ∀ g : B ⟶ A, g = 0) {N : C} :
    ∀ (b : Bool) (x : B ⟶ (if b then B else A)) (y : (if b then B else A) ⟶ N),
      x ≫ y ∈ Submodule.span ℂ {partB b y}
  | true, x, y => by
    obtain ⟨c, hc⟩ := hB.scalar x
    change x ≫ y ∈ Submodule.span ℂ {y}
    rw [hc, Linear.smul_comp, Category.id_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | false, x, y => by
    rw [show x = 0 from hBA x, Limits.zero_comp]
    exact Submodule.zero_mem _

private theorem finite_of_span {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ} (t : Fin n → M)
    (ht : ∀ g : M, g ∈ Submodule.span ℂ (Set.range t)) : FiniteDimensional ℂ M := by
  have htop : Submodule.span ℂ (Set.range t) = ⊤ := eq_top_iff.mpr fun g _ => ht g
  exact ⟨htop ▸ Submodule.fg_span (Set.finite_range t)⟩

private theorem mem_span_range {N X : C} {n : ℕ} {j : Fin n → Bool} (p : ∀ k, N ⟶ (if j k then B else A))
    (e : ∀ k, (if j k then B else A) ⟶ N) (total : ∑ k, p k ≫ e k = 𝟙 N) (part : ∀ b : Bool,
      ((if b then B else A) ⟶ N) → (X ⟶ N))
    (mem : ∀ (b : Bool) (x : X ⟶ (if b then B else A)) (y : (if b then B else A) ⟶ N),
      x ≫ y ∈ Submodule.span ℂ {part b y}) (g : X ⟶ N) :
    g ∈ Submodule.span ℂ (Set.range fun k => part (j k) (e k)) := by
  rw [← Category.comp_id g, ← total, Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← Category.assoc]
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self k)) (mem (j k) _ _)

/-- **The arrows from `A` into an object resolved by copies of `A` and `B` are finite dimensional**, for a
scalar-simple `A` with no arrows to `B`. -/
theorem ScalarSimple.finiteDimensional_of_resolution (hA : ScalarSimple A) (hAB : ∀ g : A ⟶ B, g = 0) {N : C}
    (r : FiniteResolution (fun b : Bool => if b then B else A) N) : FiniteDimensional ℂ (A ⟶ N) := by
  obtain ⟨n, j, p, e, total⟩ := r
  exact finite_of_span _ (mem_span_range p e total partA (comp_mem_spanA hA hAB))

/-- The arrows from `B` into an object resolved by copies of `A` and `B` are finite dimensional. -/
theorem ScalarSimple.finiteDimensional_of_resolution' (hB : ScalarSimple B) (hBA : ∀ g : B ⟶ A, g = 0) {N : C}
    (r : FiniteResolution (fun b : Bool => if b then B else A) N) : FiniteDimensional ℂ (B ⟶ N) := by
  obtain ⟨n, j, p, e, total⟩ := r
  exact finite_of_span _ (mem_span_range p e total partB (comp_mem_spanB hB hBA))

/-- **Orthonormal splitting** (Lemma 17.16, `N⁺ = 1^m`, `N⁻ = f^{m'}`): for scalar-simple `A` and `B` with no
arrows between them and C⋆-positivity at both, an object `N` resolved by copies of `A` and `B` has orthonormal points
`u_i : A → N` and `v_j : B → N` with `Σ u_i† u_i + Σ v_j† v_j = 1_N`. -/
theorem FiniteResolution.exists_orthonormal_split (hA : ScalarSimple A) (hB : ScalarSimple B)
    (hAB : ∀ g : A ⟶ B, g = 0) (hBA : ∀ g : B ⟶ A, g = 0)
    (posA : ∀ (Y : C) (g : A ⟶ Y) (c : ℂ), g ≫ d.adjoint g = c • 𝟙 A → 0 ≤ c.re)
    (faithfulA : ∀ (Y : C) (g : A ⟶ Y), g ≫ d.adjoint g = 0 → g = 0)
    (posB : ∀ (Y : C) (g : B ⟶ Y) (c : ℂ), g ≫ d.adjoint g = c • 𝟙 B → 0 ≤ c.re)
    (faithfulB : ∀ (Y : C) (g : B ⟶ Y), g ≫ d.adjoint g = 0 → g = 0) {N : C}
    (r : FiniteResolution (fun b : Bool => if b then B else A) N) :
    ∃ (m m' : ℕ) (u : Fin m → (A ⟶ N)) (v : Fin m' → (B ⟶ N)),
      (∀ i i', u i' ≫ d.adjoint (u i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 A) ∧
      (∀ j j', v j' ≫ d.adjoint (v j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 B) ∧
      ∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (v j) ≫ v j = 𝟙 N := by
  have := hA.finiteDimensional_of_resolution hAB r
  have := hB.finiteDimensional_of_resolution' hBA r
  obtain ⟨m, u, hu, hPu⟩ := hA.exists_orthonormal_points posA faithfulA (N := N)
  obtain ⟨m', v, hv, hPv⟩ := hB.exists_orthonormal_points posB faithfulB (N := N)
  refine ⟨m, m', u, v, hu, hv, ?_⟩
  set Pr := ∑ i, d.adjoint (u i) ≫ u i + ∑ j, d.adjoint (v j) ≫ v j
  have offA : ∀ g : A ⟶ N, g ≫ ∑ j, d.adjoint (v j) ≫ v j = 0 := fun g => by
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hAB (g ≫ _), Limits.zero_comp]
  have offB : ∀ g : B ⟶ N, g ≫ ∑ i, d.adjoint (u i) ≫ u i = 0 := fun g => by
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hBA (g ≫ _), Limits.zero_comp]
  have fix : ∀ (b : Bool) (y : (if b then B else A) ⟶ N), y ≫ Pr = y
    | true, y => by
      rw [Preadditive.comp_add, offB, zero_add, hPv]
    | false, y => by
      rw [Preadditive.comp_add, offA, add_zero, hPu]
  obtain ⟨n, j, p, e, total⟩ := r
  calc Pr = 𝟙 N ≫ Pr := (Category.id_comp _).symm
    _ = 𝟙 N := by
      rw [← total, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun k _ => by rw [Category.assoc, fix]

end Split

end SymPlGH.CompactOpening
