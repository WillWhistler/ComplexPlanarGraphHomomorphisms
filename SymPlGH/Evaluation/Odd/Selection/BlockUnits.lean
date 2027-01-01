module

public import SymPlGH.Evaluation.Odd.Selection.VacuumChart
public import SymPlGH.Evaluation.Odd.Selection.GradeFrames

/-!
# The block units of the vacuum (Lemma 15.17)

Lemma 15.17: the blocks `B_a ≅ M_{d_a}` of the vacuum `B = C_0`, their
units `p_a`, orthogonal central projections summing to `1` and spanning the centre of `B`.

* `MatchingCutAlgebra.blockMap a : M_{d_a} → B`, injective, multiplicative, star preserving,
  onto the corner `p_a B p_a` (`blockMap_mul`, `blockMap_star`, `mem_block_iff`);
* `MatchingCutAlgebra.blockUnit a = p_a` with `blockUnit_idem`, `blockUnit_herm`,
  `blockUnit_orth`, `sum_blockUnit`, `blockUnit_central`, `central_eq_sum` (the centre of `B`
  is spanned by the `p_a`), `trace_blockUnit` (`Tr p_a = d_a m_a`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators

section SplitProduct

variable {r : ℕ} {d : Fin r → ℕ}

/-- Multiplying a split matrix product by a single block acts on that block. -/
theorem splitProduct_mul_single (X : SplitMatrixProduct d) (a : Fin r)
    (Y : Matrix (Fin (d a)) (Fin (d a)) ℂ) :
    X * Pi.single a Y = Pi.single a (X a * Y) := by
  funext c
  rcases eq_or_ne c a with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- Multiplying a single block by a split matrix product acts on that block. -/
theorem splitProduct_single_mul (X : SplitMatrixProduct d) (a : Fin r)
    (Y : Matrix (Fin (d a)) (Fin (d a)) ℂ) :
    Pi.single a Y * X = Pi.single a (Y * X a) := by
  funext c
  rcases eq_or_ne c a with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- Single blocks at different places multiply to zero. -/
theorem splitProduct_single_mul_single_ne {a b : Fin r} (h : a ≠ b)
    (Y : Matrix (Fin (d a)) (Fin (d a)) ℂ) (Z : Matrix (Fin (d b)) (Fin (d b)) ℂ) :
    (Pi.single a Y : SplitMatrixProduct d) * Pi.single b Z = 0 := by
  rw [splitProduct_mul_single, Pi.single_eq_of_ne h.symm, zero_mul, Pi.single_zero]

/-- The adjoint of a single block is the single block of the adjoint. -/
theorem splitProduct_star_single (a : Fin r) (Y : Matrix (Fin (d a)) (Fin (d a)) ℂ) :
    (fun c => ((Pi.single a Y : SplitMatrixProduct d) c)ᴴ) = Pi.single a Yᴴ := by
  funext c
  rcases eq_or_ne c a with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

end SplitProduct

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- The embedding of the block `M_{d_a}` into the vacuum. -/
def blockMap (a : Fin A.vacuumChart.r) :
    Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ →ₗ[ℂ] Matrix A.ι A.ι ℂ :=
  A.vacuumChart.rho.toLinearMap ∘ₗ
    LinearMap.single ℂ (fun a => Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ) a

/-- The block map is the representation of the vacuum chart applied to a single block. -/
theorem blockMap_apply (a : Fin A.vacuumChart.r)
    (Y : Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ) :
    A.blockMap a Y = A.vacuumChart.rho (Pi.single a Y) := rfl

/-- The vacuum chart is the sum of its block maps. -/
theorem rho_eq_sum (X : SplitMatrixProduct A.vacuumChart.d) :
    A.vacuumChart.rho X = ∑ a, A.blockMap a (X a) := by
  simp only [blockMap_apply, ← map_sum, Finset.univ_sum_single]

/-- The block maps land in the grade zero part. -/
theorem blockMap_mem (a : Fin A.vacuumChart.r) (Y) : A.blockMap a Y ∈ A.part 0 :=
  A.vacuumChart.mem _

/-- Each block map is multiplicative. -/
theorem blockMap_mul (a : Fin A.vacuumChart.r) (Y Z) :
    A.blockMap a (Y * Z) = A.blockMap a Y * A.blockMap a Z := by
  simp only [blockMap_apply, ← map_mul, Pi.single_mul]

/-- Block maps of distinct blocks multiply to zero. -/
theorem blockMap_mul_ne {a b : Fin A.vacuumChart.r} (h : a ≠ b) (Y Z) :
    A.blockMap a Y * A.blockMap b Z = 0 := by
  rw [blockMap_apply, blockMap_apply, ← map_mul, splitProduct_single_mul_single_ne h, map_zero]

/-- The representation of `X` times a block map is the block map of the product with the block of
    `X`. -/
theorem rho_mul_blockMap (X : SplitMatrixProduct A.vacuumChart.d) (a : Fin A.vacuumChart.r) (Y) :
    A.vacuumChart.rho X * A.blockMap a Y = A.blockMap a (X a * Y) := by
  rw [blockMap_apply, ← map_mul, splitProduct_mul_single, blockMap_apply]

/-- A block map times the vacuum chart is the block map of the product with the block. -/
theorem blockMap_mul_rho (X : SplitMatrixProduct A.vacuumChart.d) (a : Fin A.vacuumChart.r) (Y) :
    A.blockMap a Y * A.vacuumChart.rho X = A.blockMap a (Y * X a) := by
  rw [blockMap_apply, ← map_mul, splitProduct_single_mul, blockMap_apply]

/-- The block maps commute with adjoints. -/
theorem blockMap_star (a : Fin A.vacuumChart.r) (Y) :
    (A.blockMap a Y)ᴴ = A.blockMap a Yᴴ := by
  rw [blockMap_apply, ← A.vacuumChart.star, splitProduct_star_single, blockMap_apply]

/-- The block maps are injective. -/
theorem blockMap_injective (a : Fin A.vacuumChart.r) : Function.Injective (A.blockMap a) :=
  fun _ _ h => Pi.single_injective (M := fun a => Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ) a
    (A.vacuumChart.injective h)

/-- The trace of a block map is the multiplicity times the trace. -/
theorem trace_blockMap (a : Fin A.vacuumChart.r) (Y) :
    (A.blockMap a Y).trace = (A.vacuumChart.m a : ℂ) * Y.trace := by
  rw [blockMap_apply, A.vacuumChart.trace, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- The block unit `p_a`. -/
def blockUnit (a : Fin A.vacuumChart.r) : Matrix A.ι A.ι ℂ := A.blockMap a 1

/-- The block units are idempotent. -/
theorem blockUnit_idem (a : Fin A.vacuumChart.r) : A.blockUnit a * A.blockUnit a = A.blockUnit a := by
  rw [blockUnit, ← blockMap_mul, one_mul]

/-- The block units are self-adjoint. -/
theorem blockUnit_herm (a : Fin A.vacuumChart.r) : (A.blockUnit a)ᴴ = A.blockUnit a := by
  rw [blockUnit, blockMap_star, conjTranspose_one]

/-- Distinct block units are orthogonal. -/
theorem blockUnit_orth {a b : Fin A.vacuumChart.r} (h : a ≠ b) : A.blockUnit a * A.blockUnit b = 0 :=
  A.blockMap_mul_ne h 1 1

/-- The block units sum to one. -/
theorem sum_blockUnit : ∑ a, A.blockUnit a = 1 := by
  have h := A.rho_eq_sum 1
  rw [map_one] at h
  exact h.symm

/-- The block units lie in the grade zero part. -/
theorem blockUnit_mem (a : Fin A.vacuumChart.r) : A.blockUnit a ∈ A.part 0 := A.blockMap_mem a 1

/-- The block units are nonzero. -/
theorem blockUnit_ne_zero (a : Fin A.vacuumChart.r) : A.blockUnit a ≠ 0 := by
  intro h
  have hd : 0 < A.vacuumChart.d a := A.vacuumChart.d_pos a
  have h1 : (1 : Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ) = 0 :=
    A.blockMap_injective a (by rw [map_zero]; exact h)
  have := congrFun (congrFun h1 ⟨0, hd⟩) ⟨0, hd⟩
  simp at this

/-- A block unit times a block map picks out its own block. -/
theorem blockUnit_mul_blockMap (a b : Fin A.vacuumChart.r) (Y) :
    A.blockUnit a * A.blockMap b Y = if a = b then A.blockMap b Y else 0 := by
  split_ifs with h
  · subst h; rw [blockUnit, ← blockMap_mul, one_mul]
  · exact A.blockMap_mul_ne h 1 Y

/-- A block map times a block unit picks out its own block. -/
theorem blockMap_mul_blockUnit (a b : Fin A.vacuumChart.r) (Y) :
    A.blockMap b Y * A.blockUnit a = if a = b then A.blockMap b Y else 0 := by
  split_ifs with h
  · subst h; rw [blockUnit, ← blockMap_mul, mul_one]
  · exact A.blockMap_mul_ne (Ne.symm h) Y 1

/-- The trace of a block unit is the multiplicity times the block dimension. -/
theorem trace_blockUnit (a : Fin A.vacuumChart.r) :
    (A.blockUnit a).trace = (A.vacuumChart.m a : ℂ) * (A.vacuumChart.d a : ℂ) := by
  rw [blockUnit, trace_blockMap, trace_one, Fintype.card_fin]

/-- The block units are central in the vacuum. -/
theorem blockUnit_central (a : Fin A.vacuumChart.r) : A.grading.Central (A.blockUnit a) := by
  refine ⟨A.blockUnit_mem a, fun c hc => ?_⟩
  obtain ⟨X, rfl⟩ := A.vacuumChart.surj c hc
  rw [blockUnit, rho_mul_blockMap, blockMap_mul_rho, one_mul, mul_one]

/-- **(Lemma 15.17).** The centre of the vacuum is spanned by the block units. -/
theorem central_eq_sum {x : Matrix A.ι A.ι ℂ} (hx : A.grading.Central x) :
    ∃ t : Fin A.vacuumChart.r → ℂ, x = ∑ a, t a • A.blockUnit a := by
  obtain ⟨X, rfl⟩ := A.vacuumChart.surj x hx.1
  have comm (a : Fin A.vacuumChart.r) (Y : Matrix (Fin (A.vacuumChart.d a)) (Fin (A.vacuumChart.d a)) ℂ) :
      X a * Y = Y * X a := by
    apply A.blockMap_injective a
    rw [← rho_mul_blockMap, ← blockMap_mul_rho]
    exact hx.2 _ (A.blockMap_mem a Y)
  have scalar (a : Fin A.vacuumChart.r) : ∃ t : ℂ, X a = t • 1 := by
    obtain ⟨t, ht⟩ := mem_range_scalar_of_commute_single (M := X a) fun i j _ => (comm a _).symm
    exact ⟨t, by rw [← ht, scalar_apply, smul_one_eq_diagonal]⟩
  choose t ht using scalar
  refine ⟨t, ?_⟩
  rw [rho_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ht a, map_smul, blockUnit]

/-- **(Lemma 15.17).** The corner `p_a B p_a` is the image of the block `M_{d_a}`. -/
theorem mem_block_iff (a : Fin A.vacuumChart.r) (x : Matrix A.ι A.ι ℂ) :
    (x ∈ A.part 0 ∧ A.blockUnit a * x * A.blockUnit a = x) ↔ ∃ Y, A.blockMap a Y = x := by
  constructor
  · rintro ⟨hx, hcorner⟩
    obtain ⟨X, rfl⟩ := A.vacuumChart.surj x hx
    refine ⟨X a, ?_⟩
    rw [← hcorner, blockUnit, mul_assoc, rho_mul_blockMap, ← blockMap_mul, one_mul, mul_one]
  · rintro ⟨Y, rfl⟩
    refine ⟨A.blockMap_mem a Y, ?_⟩
    rw [blockUnit_mul_blockMap, ite_eq_left rfl, blockMap_mul_blockUnit, ite_eq_left rfl]

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
