module

public import SymPlGH.Algebra.Super.CoreCommon
public import SymPlGH.Algebra.Super.BlockColumns

/-!
# (S2) The matrix-type case of the classification

Data: an even projection `f ∈ A` with `f A f = ℂ f`; a homogeneous family `g_i ∈ A f`,
`i ∈ Fin p ⊕ Fin q` (even, resp. odd), with `g_iᴴ g_j = δ_{ij} f`, spanning `A f`; an isometry `V`
with `V Vᴴ = f` and homogeneous columns of parities `parM`. Then `W = [g_i V]_i` is an even unitary
carrying `A` onto `End(ℂ^{p|q}) ⊗ 1_m` (`matrix_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators Kronecker

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-- **The matrix-type case.** -/
theorem matrix_core {A : GradedStarSub par} (hA : GradedSimple A) {f : Matrix n n ℂ}
    (hfA : f ∈ A.carrier) (hff : f * f = f) (hfh : fᴴ = f) (hf0 : f ≠ 0)
    (corner : ∀ x ∈ A.carrier, ∃ c : ℂ, f * x * f = c • f) {p q m : ℕ}
    (g : Fin p ⊕ Fin q → Matrix n n ℂ) (gA : ∀ i, g i ∈ A.carrier)
    (ghom : ∀ i, IsHom par (Sum.elim (fun _ => 0) (fun _ => 1) i) (g i)) (gf : ∀ i, g i * f = g i)
    (gorth : ∀ i j, (g i)ᴴ * g j = if i = j then f else 0)
    (gspan : ∀ u ∈ A.carrier, u * f = u → ∃ c : Fin p ⊕ Fin q → ℂ, u = ∑ i, c i • g i)
    (parM : Fin m → ZMod 2) (V : Matrix n (Fin m) ℂ) (Viso : Vᴴ * V = 1) (Vproj : V * Vᴴ = f)
    (Vhom : ∀ a μ, V a μ ≠ 0 → par a = parM μ) :
    let W := blockCols fun i => g i * V
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ a j, W a j ≠ 0 → par a = Sum.elim (fun _ => 0) (fun _ => 1) j.1 + parM j.2) ∧
      (fun x => Wᴴ * x * W) '' (A.carrier : Set (Matrix n n ℂ)) = matrixModel p q m := by
  intro W
  have fV : f * V = V := by rw [← Vproj, Matrix.mul_assoc, Viso, Matrix.mul_one]
  have key : ∀ i j, (g i * V)ᴴ * (g j * V) = if i = j then 1 else 0 := by
    intro i j
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (g i)ᴴ, gorth]
    split_ifs
    · rw [fV, Viso]
    · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, μ⟩ ⟨j, ν⟩
    rw [blockCols_gram, key, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [Matrix.one_apply]
    · simp [h, Prod.ext_iff]
  · rw [blockCols_range]
    have : ∀ i, g i * V * (g i * V)ᴴ = g i * (g i)ᴴ := by
      intro i
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, Vproj, ← Matrix.mul_assoc, gf]
    simp only [this]
    refine sum_g_eq_one hA hfA hff hf0 g gA (fun i => ⟨_, ghom i⟩) gf fun u hu huf => ?_
    obtain ⟨c, rfl⟩ := gspan u hu huf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [Matrix.mul_assoc, gorth, ite_eq_left rfl, gf]
    · intro i _ hi; rw [Matrix.mul_assoc, gorth, ite_eq_right hi, Matrix.mul_zero]
    · simp
  · intro a j hW
    change (g j.1 * V) a j.2 ≠ 0 at hW
    rw [Matrix.mul_apply] at hW
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
    have h1 := ghom j.1 a c (left_ne_zero_of_mul hc)
    have h2 := Vhom c j.2 (right_ne_zero_of_mul hc)
    have h22 : (2 : ZMod 2) = 0 := by decide
    linear_combination h1 + h2 - par c * h22
  · have gh : ∀ i, (g i)ᴴ = f * (g i)ᴴ := by
      intro i; conv_lhs => rw [← gf i]
      rw [conjTranspose_mul, hfh]
    have entry : ∀ (Y : Matrix n n ℂ) (c : ℂ) (i j : Fin p ⊕ Fin q), (g i)ᴴ * Y * g j = c • f →
        ∀ μ ν, ((g i * V)ᴴ * Y * (g j * V)) μ ν = c * (1 : Matrix (Fin m) (Fin m) ℂ) μ ν := by
      intro Y c i j h μ ν
      have : (g i * V)ᴴ * Y * (g j * V) = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (g i)ᴴ,
          ← Matrix.mul_assoc ((g i)ᴴ * Y), h, Matrix.smul_mul, Matrix.mul_smul, fV, Viso]
      rw [this, Matrix.smul_apply, smul_eq_mul]
    ext X
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hc : ∀ i j, ∃ c : ℂ, (g i)ᴴ * x * g j = c • f := by
        intro i j
        obtain ⟨c, hc⟩ := corner ((g i)ᴴ * x * g j)
          (A.carrier.mul_mem (A.carrier.mul_mem (A.star_mem _ (gA i)) hx) (gA j))
        refine ⟨c, ?_⟩
        have e : (g i)ᴴ * x * g j = f * ((g i)ᴴ * x * g j) * f := by
          conv_lhs => rw [gh i, ← gf j]
          simp only [Matrix.mul_assoc]
        rw [e, hc]
      choose C hC using hc
      refine ⟨Matrix.of C, ?_⟩
      ext ⟨i, μ⟩ ⟨j, ν⟩
      show ((blockCols fun i => g i * V)ᴴ * x * blockCols fun i => g i * V) (i, μ) (j, ν) = _
      rw [blockCols_conj, entry x (C i j) i j (hC i j), kroneckerMap_apply, of_apply]
    · rintro ⟨y, rfl⟩
      refine ⟨∑ i, ∑ j, y i j • (g i * (g j)ᴴ), ?_, ?_⟩
      · exact A.carrier.sum_mem fun i _ => A.carrier.sum_mem fun j _ =>
          A.carrier.smul_mem (A.carrier.mul_mem (gA i) (A.star_mem _ (gA j))) _
      · ext ⟨k, μ⟩ ⟨l, ν⟩
        have h : (g k)ᴴ * (∑ i, ∑ j, y i j • (g i * (g j)ᴴ)) * g l = y k l • f := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single k]
          · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single l]
            · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, gorth, ite_eq_left rfl,
                Matrix.mul_assoc, gorth, ite_eq_left rfl, hff]
            · intro j _ hj
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc _ _ (g l), Matrix.mul_assoc (g k),
                gorth, ite_eq_right hj, Matrix.mul_zero, Matrix.mul_zero, smul_zero]
            · simp
          · intro i _ hi
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, gorth, ite_eq_right (Ne.symm hi),
              Matrix.zero_mul, Matrix.zero_mul, smul_zero]
          · simp
        show ((blockCols fun i => g i * V)ᴴ * (∑ i, ∑ j, y i j • (g i * (g j)ᴴ)) *
          blockCols fun i => g i * V) (k, μ) (l, ν) = _
        rw [blockCols_conj, entry _ (y k l) k l h, kroneckerMap_apply]

end SymPlGH.Algebra.Super
