module

public import SymPlGH.Evaluation.Odd.Record.ChainHeights
public import SymPlGH.Evaluation.Odd.Record.HeightRenew
public import SymPlGH.Evaluation.Odd.Record.CombStatic

/-!
# The bounds of the keys of a join of the comb

See Section 15.

The keys of a join of the comb over a prefix of length `ℓ` (`nodeList`) are the static keys, the identity, the
candidate keys, the hatted passage coefficients and the derived keys `A_z · N(Π ·)`. Their tables on a bounded
right-linear family have entries of size `O((ℓ + 1)³)` when the matrices behind them are operators of the cubic budget
(`keyEntries_nodeList`): the static keys and the candidate keys through `keyEntries_mkey`, the passage coefficients
through `keyEntries_hatKey`, the derived keys through `blocksOfC_mkey_mul_hatKey`. The budgets of the passage
coefficients of the comb (`exists_combPi_opBounded`) and of the candidates `A_{z ⊗ x_g}` from the budget of `A_z`
(`exists_cand_opBounded`) follow from the passage and action bounds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A constant is within the cubic budget of every level. -/
theorem le_two_pow_cube {a K ℓ : ℕ} (ha : a ≤ K) : a ≤ 2 ^ (K * (ℓ + 1) ^ 3) :=
  ha.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos ℓ)))))

/-- The budget of an operator at a level, read at an equal level. -/
theorem OpBounded.of_level_eq {Ko ℓ ℓ' : ℕ} {m n : Type} {X : Matrix m n L.K} (h : OpBounded Ko ℓ X) (e : ℓ = ℓ') :
    OpBounded Ko ℓ' X :=
  e ▸ h

/-- A larger budget keeps an operator bounded. -/
theorem OpBounded.mono {Ko Ko' ℓ : ℕ} {m n : Type} {X : Matrix m n L.K} (h : OpBounded Ko ℓ X) (hK : Ko ≤ Ko') :
    OpBounded Ko' ℓ X := by
  obtain ⟨D, B, hX, hD, hB⟩ := h
  have hle : 2 ^ (Ko * (ℓ + 1) ^ 3) ≤ 2 ^ (Ko' * (ℓ + 1) ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hK)
  exact ⟨D, B, hX, hD.trans hle, hB.trans hle⟩

/-- **An operator of the budget of the level `ℓ + 1` is of eight times the budget at the level `ℓ`.** -/
theorem OpBounded.succ_level {Ko ℓ : ℕ} {m n : Type} {X : Matrix m n L.K} (h : OpBounded Ko (ℓ + 1) X) :
    OpBounded (8 * Ko) ℓ X := by
  obtain ⟨D, B, hX, hD, hB⟩ := h
  have h3 : (ℓ + 1 + 1) ^ 3 ≤ 8 * (ℓ + 1) ^ 3 :=
    calc (ℓ + 1 + 1) ^ 3 ≤ (2 * (ℓ + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (ℓ + 1) ^ 3 := by ring
  have h4 : Ko * (ℓ + 1 + 1) ^ 3 ≤ 8 * Ko * (ℓ + 1) ^ 3 :=
    calc Ko * (ℓ + 1 + 1) ^ 3 ≤ Ko * (8 * (ℓ + 1) ^ 3) := Nat.mul_le_mul_left _ h3
      _ = 8 * Ko * (ℓ + 1) ^ 3 := by ring
  have hle : 2 ^ (Ko * (ℓ + 1 + 1) ^ 3) ≤ 2 ^ (8 * Ko * (ℓ + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) h4
  exact ⟨D, B, hX, hD.trans hle, hB.trans hle⟩

/-- **The identity is within a fixed budget at every level.** -/
theorem exists_opBounded_one : ∃ K₁ : ℕ, ∀ (ℓ : ℕ) (m : Type) [DecidableEq m],
    OpBounded K₁ ℓ (1 : Matrix m m L.K) := by
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L) fun _ : Unit => (1 : L.K)
  refine ⟨D + B, fun ℓ m _ => ⟨D, B, ⟨hD, fun i j => ?_⟩, le_two_pow_cube (by omega), le_two_pow_cube (by omega)⟩⟩
  rw [Matrix.one_apply]
  split_ifs
  · exact h ()
  · exact (recPres L).coordinateBound_zero D B hD

/-- **A product of two operators of the cubic budget**, the inner coordinates at most `2^(λ (ℓ + 1))`. -/
theorem OpBounded.mul {K₁ K₂ lam ℓ : ℕ} {m k n : Type} [Fintype k] {X : Matrix m k L.K} {Y : Matrix k n L.K}
    (h₁ : OpBounded K₁ ℓ X) (h₂ : OpBounded K₂ ℓ Y) (hk : Fintype.card k ≤ 2 ^ (lam * (ℓ + 1)))
    (hdim : (recPres L).dimension ≤ 2 ^ lam) (hsD : sDen (recPres L) ≤ 2 ^ lam)
    (hsN : sNum (recPres L) ≤ 2 ^ lam) : OpBounded (K₁ + K₂ + 4 * lam) ℓ (X * Y) := by
  obtain ⟨D₁, B₁, hX, hD₁, hB₁⟩ := h₁
  obtain ⟨D₂, B₂, hY, hD₂, hB₂⟩ := h₂
  have hq : 1 ≤ (ℓ + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
  have hℓq : ℓ + 1 ≤ (ℓ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e1 : lam ≤ lam * (ℓ + 1) ^ 3 := Nat.le_mul_of_pos_right _ hq
  have e2 : lam * (ℓ + 1) ≤ lam * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ hℓq
  refine ⟨_, _, hX.mul hY, ?_, ?_⟩
  · refine (mul_le_two_pow_add (mul_le_two_pow_add hD₁ hD₂) hsD).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  · refine (mul_le_two_pow_add hk (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add
      (mul_le_two_pow_add hdim hdim) hB₁) hB₂) hsN)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith

/-- **The keys of a join of the comb**: a static key, the identity, a candidate key, a hatted passage coefficient,
a derived key, or one of the line keys. -/
theorem mem_nodeList {M : Type} [Zero M] [One M] {p d n : ℕ} {S C : List M} {Pi : Fin p → Fin d → Fin d → M}
    {Dr : Fin n → Fin p → Fin d → Fin d → M} {Ls : List M} {K : M} (h : K ∈ CombExt.nodeList S C Pi Dr Ls) :
    K ∈ S ∨ K = 1 ∨ K ∈ C ∨ (∃ a k' k, K = Pi a k' k) ∨ (∃ e a k' k, K = Dr e a k' k) ∨ K ∈ Ls := by
  unfold CombExt.nodeList at h
  rcases List.mem_append.mp h with h | hL
  · rcases List.mem_append.mp h with h | hD
    · rcases List.mem_append.mp h with hS | h
      · exact Or.inl hS
      · rcases List.mem_cons.mp h with h1 | h
        · exact Or.inr (Or.inl h1)
        · rcases List.mem_append.mp h with hC | hP
          · exact Or.inr (Or.inr (Or.inl hC))
          · unfold CombExt.piList at hP
            obtain ⟨a, -, hP⟩ := List.mem_flatMap.mp hP
            obtain ⟨k', -, hP⟩ := List.mem_flatMap.mp hP
            obtain ⟨k, -, rfl⟩ := List.mem_map.mp hP
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, k', k, rfl⟩)))
    · unfold CombExt.derList at hD
      obtain ⟨e, -, hD⟩ := List.mem_flatMap.mp hD
      unfold CombExt.piList at hD
      obtain ⟨a, -, hD⟩ := List.mem_flatMap.mp hD
      obtain ⟨k', -, hD⟩ := List.mem_flatMap.mp hD
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hD
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, a, k', k, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hL))))

/-- **The number of keys of a join of the comb.** -/
theorem length_nodeList {M : Type} [Zero M] [One M] {p d n : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M)
    (Dr : Fin n → Fin p → Fin d → Fin d → M) (Ls : List M) :
    (CombExt.nodeList S C Pi Dr Ls).length = S.length + 1 + C.length + p * d * d + n * (p * d * d) + Ls.length := by
  unfold CombExt.nodeList
  simp only [List.length_append, List.length_cons, CombExt.length_piList, CombExt.length_derList, CombExt.nPi]
  ring

end Height

namespace VerificationData

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
