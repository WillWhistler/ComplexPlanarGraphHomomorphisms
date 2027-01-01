module

public import SymPlGH.Paper.Section17StepsZeroNumber
public import SymPlGH.Paper.Section13StepsNumbering

/-!
# Lemma 17.11: the projections at the numbers

The colour wire is a carrier `Y` of the family of codes, and the grade map is a decomposition `D`
of `Y` by the label wire of the grades (`StepsNumbering.Decomposition`): the operators
`P_δ = D.Q δ` are projections with sum `1`. With a numbering adjoined, the projection at the number
`γ` is `P̂_γ (η ⊗ y) = ∑_δ η ι_γ(k_δ) ⊗ P_δ y` (`StepsNumbering.Theta`).

`projections_at_numbers`:

* (i) the `P̂_γ` are projections, pairwise orthogonal, with sum `1`, and they commute with both
  actions;
* (ii) on `z₀ 𝒩`, the projection at the number of the zero grade is `1 ⊗ P_0`, and
  `P̂_γ (η ⊗ 1) = [γ = 0] η ⊗ 1` for a vector `1` of `Y` fixed by `P_0`;
* (iv) when `P_δ(a, a) = 1/|Γ|` for every grade and index (Theorem 17.5(d)),
  `(1 ⊗ e_a^*) P̂_γ (η ⊗ e_a) = η / |Γ|`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem numProd_eq_prod (w w' : (Fin (n + 2) → F.X s) → ℂ) :
    numProd F s n w w' = prod F s n w w' := rfl

/-- The right multiplication by `ι_i(k_a)` applied to `η` is the product `η ι_i(k_a)`. -/
theorem rightImage_mulVec (a : F.X s) (i : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ) :
    SymPlGH.Paper.NumberedWires.rightImage F s n a i *ᵥ η = prod F s n η (iota F s n i a) := by
  funext k'
  simp only [SymPlGH.Paper.NumberedWires.rightImage, rightMulM, Matrix.mulVec, dotProduct,
    Matrix.of_apply, prod, iota, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `P̂_γ (η ⊗ v) = ∑_δ η ι_γ(k_δ) ⊗ P_δ v`. -/
theorem theta_mulVec_tensor {P : F.Carrier Y} (D : Decomposition F s P) (i : Fin (n + 2))
    (η : (Fin (n + 2) → F.X s) → ℂ) (v : Y → ℂ) :
    Theta F s n D i *ᵥ (fun q => η q.1 * v q.2) =
      fun q => ∑ a, prod F s n η (iota F s n i a) q.1 * (D.Q F s a *ᵥ v) q.2 := by
  funext q
  rw [Theta, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← rightImage_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The unit of the algebra of numberings: `η 1_𝒩 = η` on `𝒩`. -/
theorem prod_unit (η : (Fin (n + 2) → F.X s) → ℂ) (hη : InN F s n η) :
    prod F s n η (F.regularUnit s n) = η := by
  have h := congrArg (fun M => M *ᵥ η) (SymPlGH.Paper.NumberedWires.rightMulM_unit_eq F s n)
  have hη' : F.regularProjection s n *ᵥ η = η := hη
  rw [hη'] at h
  conv_rhs => rw [← h]
  funext k
  simp only [prod, rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, CodeFamily.regularUnit,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The images of the grades at one number sum to the unit: `∑_δ ι_i(k_δ) = 1_𝒩`. -/
theorem sum_iota (i : Fin (n + 2)) : ∑ δ, iota F s n i δ = F.regularUnit s n := by
  funext k
  have h := congrFun (congrFun (F.sum_slotImage s n i) k) ()
  simpa [iota, Finset.sum_apply, Matrix.sum_apply, CodeFamily.regularUnit] using h

theorem prod_sum_right (η : (Fin (n + 2) → F.X s) → ℂ) {ι : Type} (S : Finset ι)
    (w : ι → (Fin (n + 2) → F.X s) → ℂ) :
    prod F s n η (∑ j ∈ S, w j) = ∑ j ∈ S, prod F s n η (w j) := by
  funext k
  have e : ∀ b, (∑ j ∈ S, w j) b = ∑ j ∈ S, w j b := fun b => Finset.sum_apply b S w
  rw [Finset.sum_apply k S (fun j => prod F s n η (w j))]
  simp only [prod, e, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- **Lemma 17.11 (the projections at the numbers).** Let `D` be the decomposition of the colour wire
`Y` by the label wire of the grades, with the projections `P_δ = D.Q δ`, and `P̂_γ = Theta D γ` the
projection at the number `γ`.

* (i) The `P̂_γ` are projections, pairwise orthogonal, with sum `1`, and commute with both actions.
* (ii) For the zero grade `p₀`, crossed literally by every code, and the number `i₀` that it keeps
  (Lemma 17.10), `P̂_{i₀} = 1 ⊗ P_0` on `z₀ 𝒩`, and `P̂_γ (η ⊗ 1) = [γ = i₀] η ⊗ 1` for every vector
  `1` of `Y` fixed by `P_0`.
* (iv) If `P_δ(a, a) = 1/|Γ|` for all grades and indices, then
  `(1 ⊗ e_a^*) P̂_γ (η ⊗ e_a) = η / |Γ|` for every `η ∈ 𝒩`. -/
theorem projections_at_numbers (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y)
    (D : Decomposition F s P) :
    ((∀ i, CommutesBoth F s n (P.pass s) (P.pass s) (Theta F s n D i)) ∧
      (∀ i, (Theta F s n D i)ᴴ = Theta F s n D i) ∧
      (∀ i j, Theta F s n D i * Theta F s n D j = if i = j then Theta F s n D i else 0) ∧
      ∑ i, Theta F s n D i = F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ (p₀ : F.X s), F.PointFlips s p₀ → ∀ (i₀ : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ),
      InN F s n η → prod F s n (iota F s n i₀ p₀) η = η →
        (∀ v : Y → ℂ, Theta F s n D i₀ *ᵥ (fun q => η q.1 * v q.2) =
          fun q => η q.1 * (D.Q F s p₀ *ᵥ v) q.2) ∧
        ∀ u : Y → ℂ, D.Q F s p₀ *ᵥ u = u → ∀ γ, Theta F s n D γ *ᵥ (fun q => η q.1 * u q.2) =
          if γ = i₀ then (fun q => η q.1 * u q.2) else (0 : (Fin (n + 2) → F.X s) × Y → ℂ)) ∧
    ((∀ δ a, D.Q F s δ a a = 1 / ((n + 2 : ℕ) : ℂ)) →
      ∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ), InN F s n η → ∀ (a : Y) k,
        ∑ k', Theta F s n D γ (k, a) (k', a) * η k' = η k / ((n + 2 : ℕ) : ℂ)) := by
  have parts := theta_numberedParts F s n full P D
  refine ⟨parts, ?_, ?_⟩
  · intro p₀ flips i₀ η hηN hη
    have disp := (zero_grade_keeps_its_number F s n full p₀ flips i₀).2.2.2.2 η hη
    have first : ∀ v : Y → ℂ, Theta F s n D i₀ *ᵥ (fun q => η q.1 * v q.2) =
        fun q => η q.1 * (D.Q F s p₀ *ᵥ v) q.2 := by
      intro v
      rw [theta_mulVec_tensor]
      funext q
      simp only [← numProd_eq_prod, disp]
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    refine ⟨first, fun u hu γ => ?_⟩
    have h0 : Theta F s n D i₀ *ᵥ (fun q => η q.1 * u q.2) = fun q => η q.1 * u q.2 := by
      rw [first, hu]
    calc Theta F s n D γ *ᵥ (fun q => η q.1 * u q.2)
        = Theta F s n D γ *ᵥ (Theta F s n D i₀ *ᵥ (fun q => η q.1 * u q.2)) := by rw [h0]
      _ = (Theta F s n D γ * Theta F s n D i₀) *ᵥ (fun q => η q.1 * u q.2) := Matrix.mulVec_mulVec _ _ _
      _ = _ := by
        rw [parts.2.2.1]
        split_ifs with h
        · subst h; exact h0
        · simp
  · intro hdiag γ η hηN a k
    have h := congrFun (theta_mulVec_tensor F s n D γ η (Pi.single a 1)) (k, a)
    have lhs : (Theta F s n D γ *ᵥ fun q => η q.1 * (Pi.single a (1 : ℂ) : Y → ℂ) q.2) (k, a) =
        ∑ k', Theta F s n D γ (k, a) (k', a) * η k' := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← lhs, h]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [show ∀ δ, D.Q F s δ a a = 1 / ((n + 2 : ℕ) : ℂ) from fun δ => hdiag δ a]
    rw [← Finset.sum_mul, ← Finset.sum_apply, ← prod_sum_right, sum_iota, prod_unit F s n η hηN]
    ring

end SymPlGH.Paper.Section17Steps
