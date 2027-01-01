module

public import SymPlGH.Evaluation.Odd.Selection.BlockPartTransport

/-!
# The dimension of a central part of the vacuum is its scaled trace (Lemma 15.17)

Lemma 15.17, with the weights `s^{-1} m_a = d_a` of the blocks (`gramScalar_mul_m`).

For a central projection `e` of the vacuum `C_0 = ⊕_b M_(d_b)` (multiplicities `m_b`):

* `underMap e`: the sum of the matrix blocks under `e`, injective (`underMap_injective`) with range the part
  `e C_0` (`range_underMap`);
* `finrank_centralPart`: **`dim e C_0` is the sum of the squares of the sizes of the blocks under `e`**;
* `finrank_centralPart_eq_trace`: **`dim e C_0 = s · Tr e`**, `s` the Gram scalar of the matching cut;
* `SuperCutAlgebra.finrank_superBlock_eq_trace`: a graded block has dimension `s · Tr p_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

/-- The blocks `M_d` of the vacuum under `e`. -/
abbrev BlocksUnder (e : Matrix A.ι A.ι ℂ) := {b : Fin A.vacuumChart.r // e * A.blockUnit b = A.blockUnit b}

/-- **The sum of the matrix blocks under `e`.** -/
def underMap (e : Matrix A.ι A.ι ℂ) :
    ((b : BlocksUnder e) → Matrix (Fin (A.vacuumChart.d b.1)) (Fin (A.vacuumChart.d b.1)) ℂ) →ₗ[ℂ]
      Matrix A.ι A.ι ℂ :=
  ∑ b : BlocksUnder e, (A.blockMap b.1).comp (LinearMap.proj b)

/-- The map from block matrices under `e` is the sum of the block maps. -/
theorem underMap_apply (e : Matrix A.ι A.ι ℂ)
    (X : (b : BlocksUnder e) → Matrix (Fin (A.vacuumChart.d b.1)) (Fin (A.vacuumChart.d b.1)) ℂ) :
    underMap e X = ∑ b : BlocksUnder e, A.blockMap b.1 (X b) := by
  simp [underMap, LinearMap.sum_apply]

/-- The block unit of `b` cuts the map from block matrices to its `b` component. -/
theorem blockUnit_mul_underMap (e : Matrix A.ι A.ι ℂ)
    (X : (b : BlocksUnder e) → Matrix (Fin (A.vacuumChart.d b.1)) (Fin (A.vacuumChart.d b.1)) ℂ)
    (b : BlocksUnder e) : A.blockUnit b.1 * underMap e X = A.blockMap b.1 (X b) := by
  rw [underMap_apply, Finset.mul_sum, Finset.sum_eq_single b]
  · rw [A.blockUnit_mul_blockMap, ite_eq_left rfl]
  · intro c _ hc
    rw [A.blockUnit_mul_blockMap, ite_eq_right fun h => hc (Subtype.ext h.symm)]
  · simp

/-- The map from block matrices under `e` is injective. -/
theorem underMap_injective (e : Matrix A.ι A.ι ℂ) : Function.Injective (underMap e) := by
  intro X X' h
  funext b
  apply A.blockMap_injective b.1
  rw [← blockUnit_mul_underMap, ← blockUnit_mul_underMap, h]

/-- A block not under a central projection `e` is cut away by `e`. -/
theorem mul_blockUnit_of_not {e : Matrix A.ι A.ι ℂ} (he : A.grading.Central e) (idem : e * e = e)
    {b : Fin A.vacuumChart.r} (hb : e * A.blockUnit b ≠ A.blockUnit b) : e * A.blockUnit b = 0 :=
  (A.central_idem_mul_blockUnit he idem b).resolve_right hb

/-- **The range of the sum of the blocks under `e` is the part `e C_0`.** -/
theorem range_underMap {e : Matrix A.ι A.ι ℂ} (he : A.grading.Central e) (idem : e * e = e) :
    LinearMap.range (underMap e) = A.centralPart e := by
  ext x
  rw [LinearMap.mem_range, mem_centralPart]
  constructor
  · rintro ⟨X, rfl⟩
    rw [underMap_apply]
    refine ⟨Submodule.sum_mem _ fun b _ => A.blockMap_mem b.1 _, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : A.blockUnit b.1 * A.blockMap b.1 (X b) = A.blockMap b.1 (X b) := by
      rw [A.blockUnit_mul_blockMap, ite_eq_left rfl]
    calc e * A.blockMap b.1 (X b) = e * (A.blockUnit b.1 * A.blockMap b.1 (X b)) := by rw [hb]
      _ = A.blockMap b.1 (X b) := by rw [← mul_assoc, b.2, hb]
  · rintro ⟨hx, hex⟩
    have hcorner : ∀ b, A.blockUnit b * x ∈ A.part 0 ∧
        A.blockUnit b * (A.blockUnit b * x) * A.blockUnit b = A.blockUnit b * x := fun b => by
      have hb := A.blockUnit_central b
      refine ⟨by simpa using A.mul_mem hb.1 hx, ?_⟩
      rw [← mul_assoc, A.blockUnit_idem, mul_assoc, ← hb.2 x hx, ← mul_assoc, A.blockUnit_idem]
    refine ⟨fun b => ((A.mem_block_iff b.1 _).mp (hcorner b.1)).choose, ?_⟩
    have hY : ∀ b : BlocksUnder e, A.blockMap b.1 ((A.mem_block_iff b.1 _).mp (hcorner b.1)).choose =
        A.blockUnit b.1 * x := fun b => ((A.mem_block_iff b.1 _).mp (hcorner b.1)).choose_spec
    rw [underMap_apply]
    simp only [hY]
    have hsum : x = ∑ b, A.blockUnit b * x := by rw [← Finset.sum_mul, A.sum_blockUnit, one_mul]
    have hzero : ∀ b : {b : Fin A.vacuumChart.r // ¬ (e * A.blockUnit b = A.blockUnit b)},
        A.blockUnit b.1 * x = 0 := fun b => by
      rw [← hex, ← mul_assoc, ← he.2 _ (A.blockUnit_mem b.1), mul_blockUnit_of_not he idem b.2, zero_mul]
    have h2 : ∑ b : {b : Fin A.vacuumChart.r // ¬ (e * A.blockUnit b = A.blockUnit b)}, A.blockUnit b.1 * x = 0 :=
      Finset.sum_eq_zero fun b _ => hzero b
    conv_rhs => rw [hsum, ← Fintype.sum_subtype_add_sum_subtype (fun b => e * A.blockUnit b = A.blockUnit b), h2,
      add_zero]

/-- **The dimension of `e C_0` is the sum of the squares of the sizes of the blocks under `e`.** -/
theorem finrank_centralPart {e : Matrix A.ι A.ι ℂ} (he : A.grading.Central e) (idem : e * e = e) :
    Module.finrank ℂ (A.centralPart e) = ∑ b : BlocksUnder e, A.vacuumChart.d b.1 ^ 2 := by
  rw [← range_underMap he idem, LinearMap.finrank_range_of_inj (underMap_injective e), Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, sq]

/-- **The dimension of `e C_0` is `s · Tr e`** (Lemma 15.17, `s^{-1} m_b = d_b`). -/
theorem finrank_centralPart_eq_trace {e : Matrix A.ι A.ι ℂ} (he : A.grading.Central e) (idem : e * e = e) :
    (Module.finrank ℂ (A.centralPart e) : ℂ) = (A.gramScalar : ℂ) * e.trace := by
  have he' : e = ∑ b : BlocksUnder e, A.blockUnit b.1 := by
    have h2 : ∑ b : {b : Fin A.vacuumChart.r // ¬ (e * A.blockUnit b = A.blockUnit b)}, e * A.blockUnit b.1 = 0 :=
      Finset.sum_eq_zero fun b _ => mul_blockUnit_of_not he idem b.2
    conv_lhs => rw [A.eq_sum_mul_blockUnit e, ← Fintype.sum_subtype_add_sum_subtype
      (fun b => e * A.blockUnit b = A.blockUnit b), h2, add_zero]
    exact Finset.sum_congr rfl fun b _ => b.2
  rw [finrank_centralPart he idem]
  conv_rhs => rw [he']
  rw [Matrix.trace_sum, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [A.trace_blockUnit, ← mul_assoc, A.gramScalar_mul_m]
  push_cast
  ring

end MatchingCutAlgebra

namespace SuperCutAlgebra

variable (A : SuperCutAlgebra)

/-- **A graded block of the vacuum has dimension `s · Tr p_a`** (Lemma 15.17). -/
theorem finrank_superBlock_eq_trace (a : Fin A.superBlocks.r) :
    (Module.finrank ℂ (A.centralPart (A.superBlocks.p a)) : ℂ) =
      (A.gramScalar : ℂ) * (A.superBlocks.p a).trace :=
  A.toMatchingCutAlgebra.finrank_centralPart_eq_trace (A.superBlocks.central a) (A.superBlocks.idem a)

end SuperCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
