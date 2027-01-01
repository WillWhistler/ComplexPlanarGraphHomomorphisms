module

public import SymPlGH.Paper.Section17StepsAtNumbers
public import SymPlGH.Paper.Section14StepsNumbers

/-!
# Lemma 17.11: the projections at the numbers on strings and on the second wire

The colour wire is a carrier `Y` of the family of codes, and the grade map is a decomposition `D` of `Y` by the
label wire of the grades, with the projections `P_δ = D.Q δ`. The passage of the grades through the colour wire is
`c(k_γ ⊗ y) = ∑_{γ'} P^𝒢_{γ'γ} y ⊗ k_{γ'}`, with the blocks `P^𝒢_{γ'γ} = passageBlock (P.pass s) γ' γ`
(`gradePassage_apply`).

On a string of colour wires the projection at the number `γ` at the `r`th wire is
`P̂^{(r)}_γ = 1 ⊗_𝒩 P̂_γ ⊗_𝒩 1`, the passage of `𝒩` through the wires before it conjugating `1 ⊗ P̂_γ`
(`StepsNumbers.thetaStr`); on two wires the second one is `StepsNumbers.thetaAfter`.

* `numPass_adjoint_slotMat`, `rightAct_iota_vec`: the right action of `ι_γ(k_{δ'})` on `η ⊗ y` is
  `∑_δ η ι_γ(k_δ) ⊗ P^𝒢_{δ'δ} y`.
* `second_wire` (eq. (17.second-wire)): `P̂^{(2)}_γ (η ⊗ y ⊗ y') = ∑_{δ, δ'} η ι_γ(k_δ) ⊗ P^𝒢_{δ'δ} y ⊗ P_{δ'} y'`.
* `diagonals_two`: if `P_δ(a, a) = 1/|Γ|`, then
  `(1 ⊗ (e_a ⊗ e_a)^*) P̂^{(1)}_γ P̂^{(2)}_{γ'} (η ⊗ e_a ⊗ e_a) = η/|Γ|²`.
* `projections_at_numbers_printed`: Lemma 17.11 (i)–(iv) as printed, the strings clause of (i) included.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.NumberedWires
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

/-- **The passage of the grades through the colour wire** has the blocks `P^𝒢_{γ'γ}`:
`c(k_γ ⊗ y) = ∑_{γ'} P^𝒢_{γ'γ} y ⊗ k_{γ'}`. -/
theorem gradePassage_apply (P : F.Carrier Y) (γ : F.X s) (y : Y → ℂ) :
    P.pass s *ᵥ (fun q : F.X s × Y => (if q.1 = γ then 1 else 0) * y q.2) =
      ∑ γ', fun p : Y × F.X s => (passageBlock (P.pass s) γ' γ *ᵥ y) p.1 * (if p.2 = γ' then 1 else 0) := by
  funext ⟨y', γ''⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, passageBlock, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_ite_eq]
  simp

/-- `(A ⊗ B)(u ⊗ v) = A u ⊗ B v`. -/
theorem kron_mulVec_pairVec_atNumbers {A A' B B' : Type} [Fintype A] [Fintype B] (M : Matrix A' A ℂ) (N : Matrix B' B ℂ)
    (u : A → ℂ) (v : B → ℂ) :
    (M ⊗ₖ N) *ᵥ (fun q => u q.1 * v q.2) = fun q => (M *ᵥ u) q.1 * (N *ᵥ v) q.2 := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The inverse passage of `𝒩` at a numbered wire: `P_{𝒩Y}⁻¹ (1 ⊗ γ_i) = (γ_i ⊗ 1) c⁻¹`. -/
theorem numPass_adjoint_slotMat (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (i : Fin (n + 2)) :
    (slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ)) * (P.pass s)ᴴ =
      (numPass F s n (P.pass s))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ slotMat F s n i) := by
  have h1 := numPass_slotMat F s n full P i
  have h2 : (numPass F s n (P.pass s))ᴴ * numPass F s n (P.pass s) = O ⊗ₖ (1 : Matrix Y Y ℂ) :=
    (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P).2.1
  have h3 : P.pass s * (P.pass s)ᴴ = 1 := (P.unitary s).2
  calc (slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ)) * (P.pass s)ᴴ
      = ((O ⊗ₖ (1 : Matrix Y Y ℂ)) * (slotMat F s n i ⊗ₖ (1 : Matrix Y Y ℂ))) * (P.pass s)ᴴ := by
        rw [← Matrix.mul_kronecker_mul, regularProjection_slotMat, Matrix.one_mul]
    _ = (numPass F s n (P.pass s))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ slotMat F s n i) * (P.pass s * (P.pass s)ᴴ) := by
        rw [← h2, Matrix.mul_assoc (numPass F s n (P.pass s))ᴴ, h1]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3, Matrix.mul_one]

/-- `P_{𝒩Y}⁻¹ (y ⊗ ι_i(k_g)) = ∑_δ ι_i(k_δ) ⊗ P^𝒢_{gδ} y`. -/
theorem numPass_adjoint_iota (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (i : Fin (n + 2))
    (g : F.X s) (y : Y → ℂ) :
    (numPass F s n (P.pass s))ᴴ *ᵥ vecYN F s n y (iota F s n i g) =
      ∑ δ, vecNY F s n (iota F s n i δ) (passageBlock (P.pass s) g δ *ᵥ y) := by
  funext ⟨t, a⟩
  have e : ∀ y', ∑ h, star (numPass F s n (P.pass s) (y', h) (t, a)) * slotMat F s n i h g =
      ∑ δ, slotMat F s n i t δ * star (P.pass s (y', g) (δ, a)) := by
    intro y'
    have := congrFun (congrFun (numPass_adjoint_slotMat F s n full P i) (t, a)) (y', g)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply] at this
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one] at this
    rw [Finset.sum_comm] at this
    simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [this]
  have herm : ∀ δ y', star (P.pass s (y', g) (δ, a)) = P.pass s (a, g) (δ, y') := by
    intro δ y'
    have h := congrFun (congrFun ((P.magic s).hermitian g δ).eq a) y'
    simp only [Matrix.conjTranspose_apply, passageBlock] at h
    exact h
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecYN, vecNY, Finset.sum_apply, passageBlock,
    Matrix.conjTranspose_apply]
  have lhs : ∑ y', ∑ h, star (numPass F s n (P.pass s) (y', h) (t, a)) * (y y' * iota F s n i g h) =
      ∑ y', y y' * ∑ δ, slotMat F s n i t δ * star (P.pass s (y', g) (δ, a)) := by
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← e y', Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [slotMat, iota, Matrix.of_apply]
    ring
  rw [lhs]
  simp only [herm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun y' _ => ?_
  simp only [slotMat, iota, Matrix.of_apply]
  ring

/-- `(L ⊗ 1)(u ⊗ z) = L u ⊗ z`. -/
theorem kron_one_vecNY (M : Matrix H H ℂ) (u : H → ℂ) (z : Y → ℂ) :
    (M ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ vecNY F s n u z = vecNY F s n (M *ᵥ u) z := by
  funext ⟨k, y⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecNY, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_eq_single y]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem mulVec_single_self (M : Matrix Y Y ℂ) (a : Y) : (M *ᵥ Pi.single a 1) a = M a a := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The right action of a numbered grade**: `(η ⊗ y) · ι_i(k_g) = ∑_δ η ι_i(k_δ) ⊗ P^𝒢_{gδ} y` for
`η ∈ 𝒩`. -/
theorem rightAct_iota_vec (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (i : Fin (n + 2)) (g : F.X s)
    {η : H → ℂ} (hη : InN F s n η) (y : Y → ℂ) :
    rightAct F s n (P.pass s) (iota F s n i g) *ᵥ vecNY F s n η y =
      ∑ δ, vecNY F s n (prod F s n η (iota F s n i δ)) (passageBlock (P.pass s) g δ *ᵥ y) := by
  rw [← leftAct_vec F s n hη y, Matrix.mulVec_mulVec, ← leftAct_rightAct, ← Matrix.mulVec_mulVec,
    ← numPass_adjoint_vec, numPass_adjoint_iota F s n full P i g y, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [leftAct, kron_one_vecNY, leftMulM_mulVec_eq_prod]

/-- **Equation (17.second-wire)**: the projection at the number `γ` at the second of two colour wires reads the
grade of the second wire through the first,
`P̂^{(2)}_γ (η ⊗ y ⊗ y') = ∑_{δ, δ'} η ι_γ(k_δ) ⊗ P^𝒢_{δ'δ} y ⊗ P_{δ'} y'` for `η ∈ 𝒩`. -/
theorem second_wire (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (D : Decomposition F s P)
    (γ : Fin (n + 2)) {η : H → ℂ} (hη : InN F s n η) (y y' : Y → ℂ) :
    SymPlGH.Paper.StepsNumbers.thetaAfter F s n P D γ *ᵥ (fun q => η q.1.1 * y q.1.2 * y' q.2) =
      ∑ δ, ∑ δ', fun q : (H × Y) × Y => prod F s n η (iota F s n γ δ) q.1.1 *
        (passageBlock (P.pass s) δ' δ *ᵥ y) q.1.2 * (D.Q F s δ' *ᵥ y') q.2 := by
  rw [SymPlGH.Paper.StepsNumbers.thetaAfter_formula, Matrix.sum_mulVec]
  have hv : (fun q : (H × Y) × Y => η q.1.1 * y q.1.2 * y' q.2) = fun q => vecNY F s n η y q.1 * y' q.2 := rfl
  rw [hv]
  simp only [kron_mulVec_pairVec_atNumbers]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hr := rightAct_iota_vec F s n full P γ g hη y
  change (fun q : (H × Y) × Y => (rightAct F s n (P.pass s) (iota F s n γ g) *ᵥ vecNY F s n η y) q.1 *
      (D.Q F s g *ᵥ y') q.2) = _
  rw [hr]
  funext q
  simp only [Finset.sum_apply, Finset.sum_mul, vecNY]

/-- **The second equation of (17.diagonals)**: if `P_δ(a, a) = 1/|Γ|` for all grades and indices, then
`(1 ⊗ (e_a ⊗ e_a)^*) P̂^{(1)}_γ P̂^{(2)}_{γ'} (η ⊗ e_a ⊗ e_a) = η/|Γ|²` for `η ∈ 𝒩`. -/
theorem diagonals_two (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y) (D : Decomposition F s P)
    (hdiag : ∀ δ a, D.Q F s δ a a = 1 / ((n + 2 : ℕ) : ℂ)) (γ γ' : Fin (n + 2)) {η : H → ℂ} (hη : InN F s n η)
    (a : Y) (k : H) :
    ∑ k', ((Theta F s n D γ ⊗ₖ (1 : Matrix Y Y ℂ)) * SymPlGH.Paper.StepsNumbers.thetaAfter F s n P D γ')
        ((k, a), a) ((k', a), a) * η k' = η k / ((n + 2 : ℕ) : ℂ) ^ 2 := by
  set ea : Y → ℂ := Pi.single a 1
  have hvec : ∀ M : Matrix ((H × Y) × Y) ((H × Y) × Y) ℂ,
      ∑ k', M ((k, a), a) ((k', a), a) * η k' = (M *ᵥ fun q => η q.1.1 * ea q.1.2 * ea q.2) ((k, a), a) := by
    intro M
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ea, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have first := (projections_at_numbers F s n full P D).2.2 hdiag
  rw [hvec, ← Matrix.mulVec_mulVec, second_wire F s n full P D γ' hη ea ea, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_sum]
  have hterm : ∀ δ δ', ((Theta F s n D γ ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ fun q : (H × Y) × Y =>
      prod F s n η (iota F s n γ' δ) q.1.1 * (passageBlock (P.pass s) δ' δ *ᵥ ea) q.1.2 *
        (D.Q F s δ' *ᵥ ea) q.2) ((k, a), a) =
      (Theta F s n D γ *ᵥ vecNY F s n (prod F s n η (iota F s n γ' δ))
        (passageBlock (P.pass s) δ' δ *ᵥ ea)) (k, a) * (1 / ((n + 2 : ℕ) : ℂ)) := by
    intro δ δ'
    have hv : (fun q : (H × Y) × Y => prod F s n η (iota F s n γ' δ) q.1.1 *
        (passageBlock (P.pass s) δ' δ *ᵥ ea) q.1.2 * (D.Q F s δ' *ᵥ ea) q.2) =
        fun q => vecNY F s n (prod F s n η (iota F s n γ' δ)) (passageBlock (P.pass s) δ' δ *ᵥ ea) q.1 *
          (D.Q F s δ' *ᵥ ea) q.2 := rfl
    rw [hv, kron_mulVec_pairVec_atNumbers, Matrix.one_mulVec]
    show _ * (D.Q F s δ' *ᵥ ea) a = _
    rw [mulVec_single_self, hdiag δ' a]
  simp only [Finset.sum_apply, hterm]
  have hcol : ∀ δ x, ∑ δ', (Theta F s n D γ *ᵥ vecNY F s n x (passageBlock (P.pass s) δ' δ *ᵥ ea)) (k, a) =
      (Theta F s n D γ *ᵥ vecNY F s n x ea) (k, a) := by
    intro δ x
    rw [← Finset.sum_apply, ← Matrix.mulVec_sum, ← vecNY_sum, ← Matrix.sum_mulVec,
      (P.magic s).columnSum δ, Matrix.one_mulVec]
  have hone : ∀ x : H → ℂ, InN F s n x → (Theta F s n D γ *ᵥ vecNY F s n x ea) (k, a) =
      x k / ((n + 2 : ℕ) : ℂ) := by
    intro x hx
    rw [← first γ x hx a k]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecNY, ea, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hδ : ∀ δ, ∑ δ', (Theta F s n D γ *ᵥ vecNY F s n (prod F s n η (iota F s n γ' δ))
      (passageBlock (P.pass s) δ' δ *ᵥ ea)) (k, a) * (1 / ((n + 2 : ℕ) : ℂ)) =
      prod F s n η (iota F s n γ' δ) k / ((n + 2 : ℕ) : ℂ) * (1 / ((n + 2 : ℕ) : ℂ)) := by
    intro δ
    rw [← Finset.sum_mul, hcol δ, hone _ (SymPlGH.Paper.StepsNumbers.inN_prod F s n _ _)]
  rw [Finset.sum_congr rfl fun δ _ => hδ δ]
  have hsum : ∑ δ, prod F s n η (iota F s n γ' δ) k = η k := by
    rw [← Finset.sum_apply, ← prod_sum_right, sum_iota, prod_unit F s n η hη]
  rw [← Finset.sum_mul, ← Finset.sum_div, hsum]
  ring

/-- **Lemma 17.11 (the projections at the numbers), as printed.** Let `D` be the decomposition of the colour wire
`Y` by the label wire of the grades, `P_δ = D.Q δ`, `P̂_γ = Theta D γ`, and on a string of `k` colour wires
`P̂^{(r)}_γ = thetaStr k r γ`.

* (i) The `P̂_γ` are projections, pairwise orthogonal, with sum `1`, and commute with both actions; on a string of
  colour wires the `P̂^{(r)}_γ` are projections, pairwise orthogonal with sum `1` at every wire, commute with one
  another and with both actions.
* (ii) For the zero grade `p₀`, crossed literally by every code, and the number `i₀` that it keeps (Lemma 17.10),
  `P̂_{i₀} = 1 ⊗ P_0` on `z₀ 𝒩`, and `P̂_γ (η ⊗ 1) = [γ = i₀] η ⊗ 1` for every vector `1` fixed by `P_0`.
* (iii) eq. (17.second-wire): `P̂^{(2)}_γ (η ⊗ y ⊗ y') = ∑_{δ, δ'} η ι_γ(k_δ) ⊗ P^𝒢_{δ'δ} y ⊗ P_{δ'} y'`, with the
  entries `P^𝒢_{δ'δ}` of the passage of the grades.
* (iv) eq. (17.diagonals): if `P_δ(a, a) = 1/|Γ|`, then `(1 ⊗ e_a^*) P̂_γ (η ⊗ e_a) = η/|Γ|` and
  `(1 ⊗ (e_a ⊗ e_a)^*) P̂^{(1)}_γ P̂^{(2)}_{γ'} (η ⊗ e_a ⊗ e_a) = η/|Γ|²`. -/
theorem projections_at_numbers_printed (full : Fintype.card (F.X s) = n + 2) (P : F.Carrier Y)
    (D : Decomposition F s P) :
    (((∀ i, CommutesBoth F s n (P.pass s) (P.pass s) (Theta F s n D i)) ∧
      (∀ i, (Theta F s n D i)ᴴ = Theta F s n D i) ∧
      (∀ i j, Theta F s n D i * Theta F s n D j = if i = j then Theta F s n D i else 0) ∧
      ∑ i, Theta F s n D i = F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
     (∀ k r, r < k → ∀ i, CommutesBoth F s n
        ((SymPlGH.Paper.StepsNumbers.strCarrier F (fun _ => P) k).pass s)
        ((SymPlGH.Paper.StepsNumbers.strCarrier F (fun _ => P) k).pass s)
        (SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i)) ∧
     (∀ k r, r < k →
        (∀ i, (SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i)ᴴ =
          SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i) ∧
        (∀ i i', SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i *
            SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i' =
          if i = i' then SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i else 0) ∧
        ∑ i, SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i =
          F.regularProjection s n ⊗ₖ (1 : Matrix (SymPlGH.Paper.StepsNumbers.Str Y k)
            (SymPlGH.Paper.StepsNumbers.Str Y k) ℂ)) ∧
     (∀ k r r', r < r' → r' < k → ∀ i i',
        SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i *
            SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r' i' =
          SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r' i' *
            SymPlGH.Paper.StepsNumbers.thetaStr F s n (fun _ => P) (fun _ => D) k r i)) ∧
    (∀ (p₀ : F.X s), F.PointFlips s p₀ → ∀ (i₀ : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ),
      InN F s n η → prod F s n (iota F s n i₀ p₀) η = η →
        (∀ v : Y → ℂ, Theta F s n D i₀ *ᵥ (fun q => η q.1 * v q.2) =
          fun q => η q.1 * (D.Q F s p₀ *ᵥ v) q.2) ∧
        ∀ u : Y → ℂ, D.Q F s p₀ *ᵥ u = u → ∀ γ, Theta F s n D γ *ᵥ (fun q => η q.1 * u q.2) =
          if γ = i₀ then (fun q => η q.1 * u q.2) else (0 : (Fin (n + 2) → F.X s) × Y → ℂ)) ∧
    (∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ), InN F s n η → ∀ y y' : Y → ℂ,
      SymPlGH.Paper.StepsNumbers.thetaAfter F s n P D γ *ᵥ (fun q => η q.1.1 * y q.1.2 * y' q.2) =
        ∑ δ, ∑ δ', fun q : ((Fin (n + 2) → F.X s) × Y) × Y => prod F s n η (iota F s n γ δ) q.1.1 *
          (passageBlock (P.pass s) δ' δ *ᵥ y) q.1.2 * (D.Q F s δ' *ᵥ y') q.2) ∧
    ((∀ δ a, D.Q F s δ a a = 1 / ((n + 2 : ℕ) : ℂ)) →
      (∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ), InN F s n η → ∀ (a : Y) k,
        ∑ k', Theta F s n D γ (k, a) (k', a) * η k' = η k / ((n + 2 : ℕ) : ℂ)) ∧
      (∀ (γ γ' : Fin (n + 2)) (η : (Fin (n + 2) → F.X s) → ℂ), InN F s n η → ∀ (a : Y) k,
        ∑ k', ((Theta F s n D γ ⊗ₖ (1 : Matrix Y Y ℂ)) * SymPlGH.Paper.StepsNumbers.thetaAfter F s n P D γ')
          ((k, a), a) ((k', a), a) * η k' = η k / ((n + 2 : ℕ) : ℂ) ^ 2)) := by
  obtain ⟨h1, h2, h4⟩ := projections_at_numbers F s n full P D
  refine ⟨⟨h1, SymPlGH.Paper.StepsNumbers.thetaStr_commutesBoth F s n _ _ full,
    SymPlGH.Paper.StepsNumbers.thetaStr_projections F s n _ _ full,
    SymPlGH.Paper.StepsNumbers.thetaStr_comm F s n _ _ full⟩, h2,
    fun γ η hη y y' => second_wire F s n full P D γ hη y y', fun hdiag => ⟨h4 hdiag, ?_⟩⟩
  intro γ γ' η hη a k
  exact diagonals_two F s n full P D hdiag γ γ' hη a k

end SymPlGH.Paper.Section17Steps
