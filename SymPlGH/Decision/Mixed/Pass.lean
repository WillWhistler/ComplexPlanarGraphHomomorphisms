module

public import SymPlGH.Decision.Mixed.Flat
public import SymPlGH.Decision.ReplicaPass

/-!
# Native diagrams pass the mixed tests

Theorem 41.3 (at finite type some candidate passes all identities and these linear tests, and each
completeness proof constructs data whose tested spaces are spanned by diagrams on which the tests vanish; if
two nonzero `K`-tables are proportional, their multiplier belongs to `K`, as one nonzero coordinate shows;
only the generator tables undergo the cyclotomic embeddings, and the test on the guessed complex spaces is an
ordinary difference of two coordinates).

A generator of a tested span is read, at the positions of the replica tuples, as a nonzero complex multiple of the
mixed replica of a **field representative**: a table with values in `ℚ(ζ_N)` whose complex reading is, up to a
nonzero complex scale, a member of a given family of complex tables (the native tables, which allow arbitrary
nonzero complex scalings), or the zero table (`fieldReps`). Field representatives of a family with torsion ratios
have torsion ratios (`hasTorsionRatios_of_mem_fieldReps`), so their mixed replicas pass the tests, and the tests are
linear, so they pass on the complex span (`pass_of_mixedRead`, `pass_of_mixedSpan`).

* `posReadAt pos`: the reading of a flat matrix at the positions `pos` of an index type.
* `fieldReps N S`, `mixedReads N λ pos S`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Replica

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Compile SymPlGH

variable {N : ℕ} {Col : Type*}

/-- **The reading of a flat matrix at the positions `pos`** of an index type. -/
def posReadAt {W : Type*} (pos : W → ℕ × ℕ) : FM →ₗ[ℂ] (W → ℂ) where
  toFun v w := v (pos w).1 (pos w).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reading a flat vector at the positions of `w` gives its entry there. -/
theorem posReadAt_apply {W : Type*} (pos : W → ℕ × ℕ) (v : FM) (w : W) : posReadAt pos v w = v (pos w).1 (pos w).2 :=
  rfl

/-- **The field representatives** of a family of complex tables (Theorem 41.3: external scalars outside `K` are
removed before taking images): tables with values in `ℚ(ζ_N)` whose complex reading is a nonzero multiple of a
member of the family, and the zero table. -/
def fieldReps (N : ℕ) (S : Set (Col → ℂ)) : Set (Col → cycField N) :=
  {f | f = 0 ∨ ∃ τ ∈ S, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x, (f x : ℂ) = κ * τ x}

/-- The zero vector is a field representative of every set. -/
theorem zero_mem_fieldReps (S : Set (Col → ℂ)) : (0 : Col → cycField N) ∈ fieldReps N S := Or.inl rfl

/-- A field table whose reading is a member of the family is a field representative. -/
theorem mem_fieldReps_of_read {S : Set (Col → ℂ)} {f : Col → cycField N} {τ : Col → ℂ} (hτ : τ ∈ S)
    (h : ∀ x, (f x : ℂ) = τ x) : f ∈ fieldReps N S :=
  Or.inr ⟨τ, hτ, 1, one_ne_zero, fun x => by rw [h x, one_mul]⟩

/-- **Field representatives of a family with torsion ratios have torsion ratios.** -/
theorem hasTorsionRatios_of_mem_fieldReps {S : Set (Col → ℂ)} (hS : ∀ τ ∈ S, HasTorsionRatios τ)
    {f : Col → cycField N} (hf : f ∈ fieldReps N S) : HasTorsionRatios f := by
  rcases hf with rfl | ⟨τ, hτ, κ, hκ, h⟩
  · intro a _ ha _
    exact absurd rfl ha
  · exact hasTorsionRatios_fieldRep_of hκ h (hS τ hτ)

/-- **A flat family has torsion ratios.** -/
theorem FlatFamily.hasTorsionRatios {M : ℕ} (hM : 0 < M) {S : Set (Col → ℂ)} (hS : FlatFamily M S) :
    ∀ τ ∈ S, HasTorsionRatios τ := by
  intro τ hτ a b ha hb
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, ?_⟩
  rw [div_pow, hS τ hτ a b ha hb, div_self (pow_ne_zero _ hb)]

/-- **The mixed tests pass on every vector read in the span of the scaled mixed replicas of field
representatives** of a family with torsion ratios, at coordinates read by a linear map. -/
theorem pass_of_mixedRead {V : Type*} [AddCommGroup V] [Module ℂ V] {p : ℕ} {lam : Fin (p + 1) → ℕ}
    (hlam : DetectsTorsion N lam) {S : Set (Col → ℂ)} (hS : ∀ τ ∈ S, HasTorsionRatios τ)
    (rd : V →ₗ[ℂ] ((Fin (p + 1) → Col) → ℂ)) {v : V}
    (hv : v ∈ Submodule.span ℂ {u | ∃ f ∈ fieldReps N S, ∃ c : ℂ, c ≠ 0 ∧ rd u = c • mixedReplica N lam f})
    (x y : Col) : rd v (replicaHead p x y) = rd v (replicaTail p x y) := by
  refine headTail_of_span p rd (fun u hu x y => ?_) hv x y
  obtain ⟨f, hf, c, -, hu⟩ := hu
  rw [hu, Pi.smul_apply, Pi.smul_apply, mixedReplica_pass hlam (hasTorsionRatios_of_mem_fieldReps hS hf) x y]

/-- **The mixed replica readings** of a family of complex tables at the positions `pos`: the flat matrices whose
entries at the positions of the tuples are a nonzero multiple of the mixed replica of a field representative. -/
def mixedReads (N : ℕ) {d : ℕ} (lam : Fin d → ℕ) (pos : (Fin d → Col) → ℕ × ℕ) (S : Set (Col → ℂ)) : Set FM :=
  {v | ∃ f ∈ fieldReps N S, ∃ c : ℂ, c ≠ 0 ∧ posReadAt pos v = c • mixedReplica N lam f}

/-- **Native mixed replica diagrams pass the mixed tests** (Theorem 41.3): every flat matrix in the span of
the mixed replica readings of a family with torsion ratios takes equal values at the positions of the head and the
tail tuples. -/
theorem pass_of_mixedSpan {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (pos : (Fin (p + 1) → Col) → ℕ × ℕ) {S : Set (Col → ℂ)} (hS : ∀ τ ∈ S, HasTorsionRatios τ) {v : FM}
    (hv : v ∈ Submodule.span ℂ (mixedReads N lam pos S)) (x y : Col) :
    v (pos (replicaHead p x y)).1 (pos (replicaHead p x y)).2 =
      v (pos (replicaTail p x y)).1 (pos (replicaTail p x y)).2 :=
  pass_of_mixedRead hlam hS (posReadAt pos) hv x y

/-- A vector reading a nonzero multiple of the mixed replica of a field representative is in the span of the mixed
replica readings. -/
theorem mem_span_mixedReads_of_smul {d : ℕ} {lam : Fin d → ℕ} {pos : (Fin d → Col) → ℕ × ℕ}
    {S : Set (Col → ℂ)} {f : Col → cycField N} (hf : f ∈ fieldReps N S) {c : ℂ} (hc : c ≠ 0) {v : FM}
    (hv : posReadAt pos v = c • mixedReplica N lam f) : v ∈ Submodule.span ℂ (mixedReads N lam pos S) :=
  Submodule.subset_span ⟨f, hf, c, hc, hv⟩

end SymPlGH.Decision.Replica
