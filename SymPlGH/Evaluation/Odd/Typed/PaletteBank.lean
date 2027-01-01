module

public import SymPlGH.Evaluation.Odd.Typed.ChargeCoupons
public import SymPlGH.Evaluation.Odd.BankRealization

/-!
# Palette maps as members of the code-map bank

Lemma 15.6 and Theorem 15.22.

The converse of `bank_eq_compression` for charts that read the typed coordinates of a word identically
(`typedChart X A = 1`) and vanish off the typed colour tuples: the matrix of a marked operator read at the typed
colours is a member of the bank at these charts (`mem_bank_of_readTable`), and so is a nonzero multiple of every
nonzero palette map (`mem_bank_of_isPaletteMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The matrix of a marked operator is a bank member** at charts reading the typed coordinates identically and
vanishing off the typed colour tuples. -/
theorem mem_bank_of_readTable {X Y : Word (Letter R)} (G : Op X Y)
    {A : Matrix (Fin (len X) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) X) ℂ}
    {B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) Y) ℂ}
    (hA : typedChart X A = 1) (hB : typedChart Y B = 1)
    (hAt : ∀ z, ¬ (∀ j, shoreSide (z j) = shores X j) → ∀ i, A z i = 0)
    (hBt : ∀ z, ¬ (∀ j, shoreSide (z j) = shores Y j) → ∀ i, B z i = 0)
    {N : Mat (fun _ : Letter R => q) X Y} (h : readTable P.field.complexEmbedding G = N) :
    N ∈ R.currentCodeMapBank (shores X) (shores Y) (currents X) (currents Y) A B := by
  classical
  refine ⟨G, 1, one_ne_zero, ?_⟩
  rw [map_one, one_smul]
  ext y x
  by_cases hy : ∀ j, shoreSide (y j) = shores Y j
  · by_cases hx : ∀ j, shoreSide (x j) = shores X j
    · obtain ⟨j, rfl⟩ := exists_colours Y y hy
      obtain ⟨i, rfl⟩ := exists_colours X x hx
      have eB : ∀ j', B (colours Y j) j' = (1 : Matrix _ _ ℂ) j j' := fun j' => congrFun (congrFun hB j) j'
      have eA : ∀ i', A (colours X i) i' = (1 : Matrix _ _ ℂ) i i' := fun i' => congrFun (congrFun hA i) i'
      rw [Matrix.map_apply]
      change readTable P.field.complexEmbedding G j i = _
      rw [h, Matrix.mul_apply]
      simp only [Matrix.mul_apply, conjTranspose_apply, eA, eB, Matrix.one_apply]
      simp
    · rw [Matrix.map_apply, table_eq_zero_of_untyped R G x y (fun hh => hx hh.1), map_zero, Matrix.mul_apply]
      symm
      exact Finset.sum_eq_zero fun i' _ => by rw [conjTranspose_apply, hAt x hx i', star_zero, mul_zero]
  · rw [Matrix.map_apply, table_eq_zero_of_untyped R G x y (fun hh => hy hh.2), map_zero, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun j' _ => by rw [hBt y hy j', zero_mul]), zero_mul]

/-- **A palette map is a bank member up to a nonzero scalar**, or zero, at such charts. -/
theorem mem_bank_of_isPaletteMap (T : ThetaData R P.field.complexEmbedding)
    (Mi : ComplexMirror R P.field.complexEmbedding) {X Y : Word (Letter R)}
    {A : Matrix (Fin (len X) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) X) ℂ}
    {B : Matrix (Fin (len Y) → Fin q ⊕ Fin q) (Index (fun _ : Letter R => q) Y) ℂ}
    (hA : typedChart X A = 1) (hB : typedChart Y B = 1)
    (hAt : ∀ z, ¬ (∀ j, shoreSide (z j) = shores X j) → ∀ i, A z i = 0)
    (hBt : ∀ z, ¬ (∀ j, shoreSide (z j) = shores Y j) → ∀ i, B z i = 0)
    {M : Mat (fun _ : Letter R => q) X Y} (hM : IsPaletteMap P.field.complexEmbedding M) :
    M = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ R.currentCodeMapBank (shores X) (shores Y) (currents X) (currents Y) A B := by
  obtain ⟨F, κ, hκ, hF⟩ := hM
  obtain ⟨G, c', hG⟩ := exists_read_eq_smul_readTable P.field.complexEmbedding T Mi F
  by_cases hc : c' = 0
  · left
    rw [hc, zero_smul] at hG
    rw [hG] at hF
    exact (smul_eq_zero.mp hF.symm).resolve_left hκ
  · right
    refine ⟨κ / c', div_ne_zero hκ hc, mem_bank_of_readTable G hA hB hAt hBt ?_⟩
    have e := hG.symm.trans hF
    calc readTable P.field.complexEmbedding G
        = c'⁻¹ • (c' • readTable P.field.complexEmbedding G) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = (κ / c') • M := by rw [e, smul_smul, div_eq_inv_mul]

end SymPlGH.Evaluation.Odd.Typed
