module

public import SymPlGH.Paper.Section32CrossingTestPrintedWalsh
public import SymPlGH.Paper.Section32CrossingTestPrintedComponent
public import SymPlGH.Paper.Section32CrossingTestPrintedNonPSD

/-!
# The algebra of one component in the crossing test (Lemma 32.5)

For a nonnegative matrix `Λ` with the form of a component (`ComponentForm`: on the component of
`c₀`, `Λ(a, a') = c T(s(a), s(a'))` with `T` an Ising product, each bit vector being that of `h`
indices, and `Λ` zero between the component and its complement):

* `isingTensor_eq_one_iff`: `T(s, s') = 1` exactly for `s = s'`;
* `sum_component`: a sum over the component is `h` times the sum over the bit vectors;
* `square_component`: on the component, `Λ² = c² h T²` (equation (32.pinned), second display);
* `lam_eq_zero_of_block`: `Λ` vanishes between the component and its complement;
* `lam`: the matrix `1_{ann X} Y 1_{ann X}` of sums over pairs of parts, read on indices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestPrinted

open PlanarHom.Boolean (W tensor)
local notation "Cube" => PlanarHom.Boolean.Cube
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Outer SymPlGH.TwoSorted
open SymPlGH.Paper.CrossingTestNonPSD
open scoped BigOperators Matrix

set_option backward.isDefEq.respectTransparency false

/-! ### Ising products -/

/-- An Ising product with couplings in `(0, 1)` is `1` exactly on the diagonal. -/
theorem isingTensor_eq_one_iff {e : ℕ} {ρ : Fin e → ℝ} (h0 : ∀ i, 0 < ρ i) (h1 : ∀ i, ρ i < 1)
    (x y : Cube e) : tensor ρ x y = 1 ↔ x = y := by
  constructor
  · intro h
    by_contra hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hle : tensor ρ x y ≤ W (ρ i) (x i) (y i) := by
      unfold tensor
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hW : 0 < W (ρ i) (x i) (y i) := PlanarHom.Boolean.W_pos (h0 i) _ _
      have hrest : ∏ j ∈ Finset.univ.erase i, W (ρ j) (x j) (y j) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun j _ => (PlanarHom.Boolean.W_pos (h0 j) _ _).le) fun j _ => ?_
        unfold W; split_ifs
        · exact le_rfl
        · exact (h1 j).le
      calc W (ρ i) (x i) (y i) * ∏ j ∈ Finset.univ.erase i, W (ρ j) (x j) (y j)
          ≤ W (ρ i) (x i) (y i) * 1 := mul_le_mul_of_nonneg_left hrest hW.le
        _ = W (ρ i) (x i) (y i) := mul_one _
    have hWi : W (ρ i) (x i) (y i) = ρ i := by unfold W; rw [if_neg hi]
    rw [hWi, h] at hle
    linarith [h1 i]
  · rintro rfl
    exact PlanarHom.Boolean.tensor_diag ρ x

/-! ### One component -/

section Component

variable {ι : Type} [Fintype ι] {Λ : Matrix ι ι ℝ} {c₀ : ι}

/-- **A sum over the component** is `h` times the sum over the bit vectors. -/
theorem sum_component (CF : ComponentForm Λ c₀) (G : Cube CF.e → ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y => Λ c₀ y ≠ 0), G (CF.φ y) = (CF.t : ℝ) * ∑ z, G z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := CF.φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfil : ∀ y ∈ (Finset.univ.filter (fun y => Λ c₀ y ≠ 0)).filter (fun y => CF.φ y = z),
      G (CF.φ y) = G z := by
    intro y hy
    rw [(Finset.mem_filter.mp hy).2]
  rw [Finset.sum_congr rfl hfil, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← CF.fibre z, Fintype.card_subtype, Finset.filter_filter]

/-- `Λ` vanishes between the component and its complement, in both orders. -/
theorem lam_eq_zero_of_block (CF : ComponentForm Λ c₀) (symm : ∀ a b, Λ a b = Λ b a) {u v : ι}
    (h : (Λ c₀ u ≠ 0) ≠ (Λ c₀ v ≠ 0)) : Λ u v = 0 := by
  by_cases hu : Λ c₀ u ≠ 0
  · have hv : Λ c₀ v = 0 := by
      by_contra hv; exact h (by simp [hu, hv])
    exact CF.out u v hu hv
  · have hv : Λ c₀ v ≠ 0 := by
      by_contra hv; exact h (by simp [hu, hv])
    have hu' : Λ c₀ u = 0 := not_not.mp hu
    rw [symm]
    exact CF.out v u hv hu'

/-- **The square on the component**: `Λ²(a, a') = c² h T²(s(a), s(a'))`. -/
theorem square_component (CF : ComponentForm Λ c₀) {u v : ι} (hu : Λ c₀ u ≠ 0)
    (hv : Λ c₀ v ≠ 0) (symm : ∀ a b, Λ a b = Λ b a) :
    ∑ y, Λ u y * Λ y v = CF.c ^ 2 * CF.t * T2 CF.ρ (CF.φ u) (CF.φ v) := by
  classical
  have split : ∑ y, Λ u y * Λ y v =
      ∑ y ∈ Finset.univ.filter (fun y => Λ c₀ y ≠ 0), Λ u y * Λ y v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · rw [CF.out u y hu (not_not.mp hy), zero_mul]
  rw [split]
  have hform : ∀ y ∈ Finset.univ.filter (fun y => Λ c₀ y ≠ 0), Λ u y * Λ y v =
      (fun z => CF.c ^ 2 * (tensor CF.ρ (CF.φ u) z * tensor CF.ρ z (CF.φ v))) (CF.φ y) := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    rw [CF.form u y hu hy', CF.form y v hy' hv]
    ring
  rw [Finset.sum_congr rfl hform,
    sum_component CF (fun z => CF.c ^ 2 * (tensor CF.ρ (CF.φ u) z * tensor CF.ρ z (CF.φ v))),
    ← Finset.mul_sum]
  unfold T2
  ring

end Component

/-! ### The matrix of sums on indices -/

section Lam

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The matrix `L` read on indices**: `Λ(a, a') = L(k, l)` for `a ∈ k`, `a' ∈ l`. -/
def lam (E : Setoid ι) (Y : Matrix ι ι ℝ) : Matrix ι ι ℝ := fun u v => outerSumR E Y u v

/-- `Λ` is the product in series `1_{ann X} Y 1_{ann X}`. -/
theorem lam_eq_mul (E : Setoid ι) (Y : Matrix ι ι ℝ) : lam E Y = annInd E * Y * annInd E := by
  ext u v
  simp only [lam, outerSumR, Matrix.mul_apply, annInd, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  refine Finset.sum_congr rfl fun u' _ => ?_
  have hs : (E.r v' v) ↔ (E.r v v') := ⟨fun h => E.symm h, fun h => E.symm h⟩
  by_cases h1 : E.r u u' <;> by_cases h2 : E.r v v' <;> simp [h1, h2, hs]

theorem lam_symm (E : Setoid ι) {Y : Matrix ι ι ℝ} (hY : Y.IsSymm) (u v : ι) :
    lam E Y u v = lam E Y v u := outerSumR_symm E hY u v

theorem lam_nonneg (E : Setoid ι) {Y : Matrix ι ι ℝ} (hY : ∀ u v, 0 ≤ Y u v) (u v : ι) :
    0 ≤ lam E Y u v := outerSumR_nonneg E hY u v

/-- `Λ` is constant on the parts of `ann X` in its second argument. -/
theorem lam_congr_right (E : Setoid ι) (Y : Matrix ι ι ℝ) {u v v' : ι} (h : E.r v v') :
    lam E Y u v = lam E Y u v' :=
  outerSumR_congr E Y (E.refl u) h

theorem lam_posSemidef (E : Setoid ι) {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) :
    (lam E Y).PosSemidef := by
  rw [lam_eq_mul]
  have hA : (annInd E)ᴴ = annInd E := by
    ext u v
    simp only [Matrix.conjTranspose_apply, annInd, star_trivial]
    by_cases h : E.r u v
    · simp [h, E.symm h]
    · have h' : ¬ E.r v u := fun h' => h (E.symm h')
      simp [h, h']
  have := hY.mul_mul_conjTranspose_same (annInd E)
  rwa [hA] at this

end Lam

end SymPlGH.Paper.CrossingTestPrinted
