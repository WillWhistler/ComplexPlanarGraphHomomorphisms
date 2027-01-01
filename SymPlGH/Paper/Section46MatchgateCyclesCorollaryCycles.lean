module

public import SymPlGH.Paper.Section46MatchgateCyclesStep2Products
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Corollary 46.8: the contractions around a cycle

The contractions of Section 46 before Lemma 46.7 (`lemm:46.matchgate-cycles`), as used in
Corollary 46.8 (`coro:46.no-matchgates`).

* A function `Γ` of `2l` bits, read as `Γ(ξ, η)` with the first block `ξ` (bits `1, …, l`) and the
  second block `η` (bits `l+1, …, 2l`), is `twoBlockValue l Γ ξ η`; then
  `A_Γ(α, β) = Γ(α, rev β)` (`gammaMatrix_apply_blockValue`), and `Θ°(ξ, η) = Θ(η, ξ)`
  (`blockValue_blockSwap`).
* `cycleContraction l direct Γ`: the contraction around the cycle of `Γ_1, …, Γ_p`,
  `Σ_{ξ_1, …, ξ_p} ∏_g Γ_g(ξ_g, rev ξ_{g+1})` (plane joining, `direct = false`) or
  `Σ ∏_g Γ_g(ξ_g, ξ_{g+1})` (direct joining, `direct = true`), `ξ_{p+1} = ξ_1`; it is
  `tr (A_{Γ_1} ⋯ A_{Γ_p})`, resp. `tr (A_{Γ_1} Rev ⋯ A_{Γ_p} Rev)`
  (`cycleContraction_eq_trace`).
* `zCycle l direct Φ Θ k` (`Z_k`, the `2k` functions `Φ, Θ, Φ, Θ, …`) and
  `zCycleSided l direct Φ Θ Φ' k` (`Z'_k`, the `4k` functions `Φ, Θ, Φ', Θ°, …`):
  `Z_k = tr ((A_Φ A_Θ)^k)` or `tr ((A_Φ Rev A_Θ Rev)^k)` (`zCycle_eq_trace`), and
  `Z'_k = tr ((A_Φ A_Θ A_Φ' A_{Θ°})^k)` or `tr ((A_Φ Rev A_Θ Rev A_Φ' A_Θᵀ)^k)`
  (`zCycleSided_eq_trace`); these matrices lie in the class `𝒢` (`zMatrix_mem`,
  `zMatrixSided_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Matrix SymPlGH.Bridge

/-! ## Products along a path and around a cycle -/

section Cycle

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product `M_0 M_1 ⋯ M_{p-1}`. -/
def cyclePathProd (M : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | p + 1 => cyclePathProd M p * M p

theorem cyclePathProd_apply (M : ℕ → Matrix ι ι ℂ) (p : ℕ) (i j : ι) :
    cyclePathProd M p i j = ∑ ξ : Fin (p + 1) → ι,
      if ξ 0 = i ∧ ξ (Fin.last p) = j then ∏ g : Fin p, M g (ξ g.castSucc) (ξ g.succ)
      else 0 := by
  induction p generalizing j with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp only [cyclePathProd, Equiv.funUnique_symm_apply, Fin.last_zero, Finset.univ_eq_empty,
      Finset.prod_empty, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun h => absurd h.1 hb
    · simp
  | succ p ih =>
    rw [cyclePathProd, Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    have h0 : (0 : Fin (p + 2)) = Fin.castSucc 0 := rfl
    simp only [Fin.snocEquiv_apply, h0, Fin.snoc_castSucc, Fin.prod_univ_castSucc,
      Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [ite_and]
    split_ifs with h1
    · rw [Finset.sum_ite_eq', Finset.sum_ite_eq]
      simp
    · simp

theorem finRotate_castSucc (q : ℕ) (g : Fin q) : finRotate (q + 1) g.castSucc = g.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last g).ne]
  simp

/-- **The contraction around a cycle is a trace**: for `p ≥ 1`,
`Σ_ζ ∏_g M_g(ζ_g, ζ_{g+1}) = tr (M_0 ⋯ M_{p-1})`, `ζ_p = ζ_0`. -/
theorem cycleSum_eq_trace (M : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp : p ≠ 0) :
    ∑ ζ : Fin p → ι, ∏ g : Fin p, M g (ζ g) (ζ (finRotate p g)) = (cyclePathProd M p).trace := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, cyclePathProd_apply]
  rw [Finset.sum_comm]
  have h1 : ∀ ξ : Fin (q + 1 + 1) → ι, (∑ i : ι, if ξ 0 = i ∧ ξ (Fin.last (q + 1)) = i then
      ∏ g : Fin (q + 1), M g (ξ g.castSucc) (ξ g.succ) else 0) =
      if ξ (Fin.last (q + 1)) = ξ 0 then
        ∏ g : Fin (q + 1), M g (ξ g.castSucc) (ξ g.succ) else 0 := by
    intro ξ
    simp only [ite_and]
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun ξ (_ : ξ ∈ Finset.univ) => h1 ξ)]
  conv_rhs => rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have h0 : (0 : Fin (q + 1 + 1)) = Fin.castSucc 0 := rfl
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, h0, Fin.snoc_castSucc]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  refine Finset.prod_congr rfl fun g _ => ?_
  congr 1
  induction g using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, finRotate_last]
  | cast g => rw [Fin.succ_castSucc, Fin.snoc_castSucc, finRotate_castSucc]

theorem cyclePathProd_two_periodic (X Y : Matrix ι ι ℂ) (k : ℕ) :
    cyclePathProd (fun g => if g % 2 = 0 then X else Y) (2 * k) = (X * Y) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, cyclePathProd, cyclePathProd, ih, pow_succ,
      Matrix.mul_assoc]
    have e0 : (2 * k) % 2 = 0 := by omega
    have e1 : (2 * k + 1) % 2 = 1 := by omega
    simp only [e0, e1, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false]

theorem cyclePathProd_four_periodic (W X Y Z : Matrix ι ι ℂ) (k : ℕ) :
    cyclePathProd (fun g => if g % 4 = 0 then W else if g % 4 = 1 then X else if g % 4 = 2 then Y
      else Z) (4 * k) = (W * X * Y * Z) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 from rfl, cyclePathProd, cyclePathProd, cyclePathProd,
      cyclePathProd, ih, pow_succ]
    have e0 : (4 * k) % 4 = 0 := by omega
    have e1 : (4 * k + 1) % 4 = 1 := by omega
    have e2 : (4 * k + 1 + 1) % 4 = 2 := by omega
    have e3 : (4 * k + 1 + 1 + 1) % 4 = 3 := by omega
    simp only [e0, e1, e2, e3, ite_true, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ite_false]
    simp only [Matrix.mul_assoc]

end Cycle

/-! ## Functions of two blocks and the two joinings -/

variable {l : ℕ}

/-- `Γ(ξ, η)`: the function `Γ` of `2l` bits on the first block `ξ` and the second block `η`
(bit `l + j` of `Γ` is bit `j` of `η`). -/
def twoBlockValue (l : ℕ) (Γ : Finset (Fin (2 * l)) → ℂ) (ξ η : Finset (Fin l)) : ℂ :=
  Γ (joinSet l ξ (revSet l η))

/-- `A_Γ(α, β) = Γ(α, rev β)`. -/
theorem gammaMatrix_apply_blockValue (Γ : Finset (Fin (2 * l)) → ℂ) (α β : Finset (Fin l)) :
    gammaMatrix l Γ α β = twoBlockValue l Γ α (revSet l β) := by
  rw [gammaMatrix_apply, twoBlockValue, revSet_revSet]

theorem revOp_apply' (S T : Finset (Fin l)) :
    revOp l S T = if S = revSet l T then 1 else 0 := rfl

theorem mul_revOp_apply (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (S T : Finset (Fin l)) : (A * revOp l) S T = A S (revSet l T) := by
  simp [Matrix.mul_apply, revOp_apply']

theorem revOp_mul_apply (A : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)
    (S T : Finset (Fin l)) : (revOp l * A) S T = A (revSet l S) T := by
  simp only [Matrix.mul_apply, revOp_apply', ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (revSet l S)]
  · rw [revSet_revSet, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  · intro b _ hb
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hb
    rw [h, revSet_revSet]
  · simp

/-- **`Θ°(ξ, η) = Θ(η, ξ)`**: `blockSwap` exchanges the two blocks. -/
theorem blockValue_blockSwap (Θ : Finset (Fin (2 * l)) → ℂ) (ξ η : Finset (Fin l)) :
    twoBlockValue l (blockSwap l Θ) ξ η = twoBlockValue l Θ η ξ := by
  rw [← revSet_revSet η, ← gammaMatrix_apply_blockValue, gammaMatrix_blockSwap,
    mul_revOp_apply, revOp_mul_apply, Matrix.transpose_apply, revSet_revSet,
    gammaMatrix_apply_blockValue, revSet_revSet]

/-- The contraction around the cycle of the functions `Γ_1, …, Γ_p` of `2l` bits:
`Σ ∏_g Γ_g(ξ_g, rev ξ_{g+1})` for the plane joining (`direct = false`),
`Σ ∏_g Γ_g(ξ_g, ξ_{g+1})` for the direct joining, `ξ_{p+1} = ξ_1`. -/
def cycleContraction (l : ℕ) (direct : Bool) {p : ℕ} (Γ : Fin p → Finset (Fin (2 * l)) → ℂ) :
    ℂ :=
  ∑ ξ : Fin p → Finset (Fin l), ∏ g : Fin p,
    twoBlockValue l (Γ g) (ξ g) (if direct then ξ (finRotate p g) else revSet l (ξ (finRotate p g)))

/-- The matrix of one function for a joining: `A_Γ` (plane) or `A_Γ Rev` (direct). -/
def joinMat (l : ℕ) (direct : Bool) (Γ : Finset (Fin (2 * l)) → ℂ) :
    Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  if direct then gammaMatrix l Γ * revOp l else gammaMatrix l Γ

theorem joinMat_apply (direct : Bool) (Γ : Finset (Fin (2 * l)) → ℂ) (ξ η : Finset (Fin l)) :
    joinMat l direct Γ ξ η = twoBlockValue l Γ ξ (if direct then η else revSet l η) := by
  cases direct
  · simp [joinMat, gammaMatrix_apply_blockValue]
  · simp [joinMat, mul_revOp_apply, gammaMatrix_apply_blockValue, revSet_revSet]

/-- **The contraction around a cycle is a trace**: `tr (A_{Γ_1} ⋯ A_{Γ_p})` for the plane joining,
`tr (A_{Γ_1} Rev ⋯ A_{Γ_p} Rev)` for the direct joining (`p ≥ 1`). -/
theorem cycleContraction_eq_trace (direct : Bool) {p : ℕ} (hp : p ≠ 0)
    (Γ : ℕ → Finset (Fin (2 * l)) → ℂ) :
    cycleContraction l direct (fun g : Fin p => Γ g) =
      (cyclePathProd (fun g => joinMat l direct (Γ g)) p).trace := by
  rw [← cycleSum_eq_trace _ hp, cycleContraction]
  simp only [joinMat_apply]

/-! ## The contractions `Z_k` and `Z'_k` of Corollary 46.8 -/

/-- `Z_k`: the contraction around the cycle of the `2k` functions `Φ, Θ, Φ, Θ, …`. -/
def zCycle (l : ℕ) (direct : Bool) (Φ Θ : Finset (Fin (2 * l)) → ℂ) (k : ℕ) : ℂ :=
  cycleContraction l direct fun g : Fin (2 * k) => if g.val % 2 = 0 then Φ else Θ

/-- `Z'_k`: the contraction around the cycle of the `4k` functions `Φ, Θ, Φ', Θ°, Φ, Θ, …`. -/
def zCycleSided (l : ℕ) (direct : Bool) (Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ) (k : ℕ) : ℂ :=
  cycleContraction l direct fun g : Fin (4 * k) =>
    if g.val % 4 = 0 then Φ else if g.val % 4 = 1 then Θ
    else if g.val % 4 = 2 then Φ' else blockSwap l Θ

/-- The matrix of a period of `Z_k`: `A_Φ A_Θ` (plane) or `A_Φ Rev A_Θ Rev` (direct). -/
def zMatrix (l : ℕ) (direct : Bool) (Φ Θ : Finset (Fin (2 * l)) → ℂ) :
    Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  joinMat l direct Φ * joinMat l direct Θ

/-- The matrix of a period of `Z'_k`: `A_Φ A_Θ A_Φ' A_{Θ°}` (plane) or
`A_Φ Rev A_Θ Rev A_Φ' Rev A_{Θ°} Rev` (direct). -/
def zMatrixSided (l : ℕ) (direct : Bool) (Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ) :
    Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  joinMat l direct Φ * joinMat l direct Θ * joinMat l direct Φ' * joinMat l direct (blockSwap l Θ)

/-- **`Z_k` is a trace**: `Z_k = tr ((A_Φ A_Θ)^k)` for the plane joining and
`tr ((A_Φ Rev A_Θ Rev)^k)` for the direct joining, `k ≥ 1`. -/
theorem zCycle_eq_trace (direct : Bool) (Φ Θ : Finset (Fin (2 * l)) → ℂ) {k : ℕ}
    (hk : k ≠ 0) : zCycle l direct Φ Θ k = (zMatrix l direct Φ Θ ^ k).trace := by
  have h := cycleContraction_eq_trace direct (p := 2 * k) (by omega)
    (fun g => if g % 2 = 0 then Φ else Θ)
  have e : (fun g : ℕ => joinMat l direct (if g % 2 = 0 then Φ else Θ)) =
      fun g => if g % 2 = 0 then joinMat l direct Φ else joinMat l direct Θ := by
    funext g
    split_ifs <;> rfl
  rw [e, cyclePathProd_two_periodic] at h
  exact h

/-- **`Z'_k` is a trace**: `Z'_k = tr ((A_Φ A_Θ A_Φ' A_{Θ°})^k)` for the plane joining, and
`tr ((A_Φ Rev A_Θ Rev A_Φ' Rev A_{Θ°} Rev)^k)` for the direct joining, `k ≥ 1`. -/
theorem zCycleSided_eq_trace (direct : Bool) (Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ) {k : ℕ}
    (hk : k ≠ 0) : zCycleSided l direct Φ Θ Φ' k = (zMatrixSided l direct Φ Θ Φ' ^ k).trace := by
  have h := cycleContraction_eq_trace direct (p := 4 * k) (by omega)
    (fun g => if g % 4 = 0 then Φ else if g % 4 = 1 then Θ
      else if g % 4 = 2 then Φ' else blockSwap l Θ)
  have e : (fun g : ℕ => joinMat l direct (if g % 4 = 0 then Φ else if g % 4 = 1 then Θ
      else if g % 4 = 2 then Φ' else blockSwap l Θ)) =
      fun g => if g % 4 = 0 then joinMat l direct Φ
        else if g % 4 = 1 then joinMat l direct Θ
        else if g % 4 = 2 then joinMat l direct Φ'
        else joinMat l direct (blockSwap l Θ) := by
    funext g
    split_ifs <;> rfl
  rw [e, cyclePathProd_four_periodic] at h
  exact h

/-- The matrix of a period of `Z_k` lies in `𝒢`. -/
theorem zMatrix_mem (direct : Bool) {Φ Θ : Finset (Fin (2 * l)) → ℂ}
    (hΦ : CaiFuMatchgateIdentities Φ) (hΘ : CaiFuMatchgateIdentities Θ) :
    zMatrix l direct Φ Θ ∈ matchgateClass l := by
  cases direct
  · have := list_prod_mem_matchgateClass [gammaMatrix l Φ, gammaMatrix l Θ] (by
      intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨Φ, hΦ, Or.inl rfl⟩
      · exact ⟨Θ, hΘ, Or.inl rfl⟩)
    simpa [zMatrix, joinMat] using this
  · have := list_prod_mem_matchgateClass [gammaMatrix l Φ, revOp l * gammaMatrix l Θ * revOp l]
      (by
        intro M hM
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl
        · exact ⟨Φ, hΦ, Or.inl rfl⟩
        · exact ⟨Θ, hΘ, Or.inr (Or.inl rfl)⟩)
    simpa [zMatrix, joinMat, Matrix.mul_assoc] using this

/-- The matrix of a period of `Z'_k` lies in `𝒢`. -/
theorem zMatrixSided_mem (direct : Bool) {Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ}
    (hΦ : CaiFuMatchgateIdentities Φ) (hΘ : CaiFuMatchgateIdentities Θ)
    (hΦ' : CaiFuMatchgateIdentities Φ') :
    zMatrixSided l direct Φ Θ Φ' ∈ matchgateClass l := by
  obtain ⟨h1, h2⟩ := blockSwap_cycle_mem (l := l) hΦ hΘ hΦ'
  cases direct
  · simpa [zMatrixSided, joinMat] using h1
  · have e := direct_blockSwap_eq (l := l) Φ Θ Φ'
    simp only [zMatrixSided, joinMat, ite_true, ← Matrix.mul_assoc]
    rw [e]
    exact h2

end SymPlGH.Paper.MatchgateCycles
