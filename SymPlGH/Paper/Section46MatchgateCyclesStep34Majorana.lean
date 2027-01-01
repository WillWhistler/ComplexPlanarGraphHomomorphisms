module

public import SymPlGH.Paper.Section46MatchgateCyclesDefs
public import SymPlGH.Paper.Section46MatchgateCyclesStep34Clifford

/-!
# The canonical anticommutation relations and the Majorana relations

For the Jordan–Wigner operators of Lemma 46.7:

* `a_i a_j + a_j a_i = 0`, `a_i† a_j† + a_j† a_i† = 0`, `a_i a_j† + a_j† a_i = δ_{ij}`
  (`annihilation_anticomm`, `creation_anticomm`, `annihilation_creation_anticomm`);
* `γ_k γ_m + γ_m γ_k = 2 δ_{km}` (`majorana_anticomm`, `isClifford_majorana`).
-/

@[expose] public section

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Finset

/-! ## Signs -/

theorem jwSign_erase {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) :
    jwSign (U.erase j) i = if j ∈ U ∧ j < i then -jwSign U i else jwSign U i := by
  unfold jwSign
  rw [Finset.filter_erase]
  split_ifs with h
  · have hm : j ∈ U.filter (· < i) := Finset.mem_filter.2 h
    have hc := Finset.card_erase_add_one hm
    rw [← hc, pow_succ]
    ring
  · rw [Finset.erase_eq_of_notMem]
    simpa [Finset.mem_filter] using h

theorem jwSign_insert {n : ℕ} (U : Finset (Fin n)) (i j : Fin n) (hj : j ∉ U) :
    jwSign (insert j U) i = if j < i then -jwSign U i else jwSign U i := by
  unfold jwSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring
  · rfl

theorem jwSign_insert_self {n : ℕ} (U : Finset (Fin n)) (j : Fin n) (hj : j ∉ U) :
    jwSign (insert j U) j = jwSign U j := by
  rw [jwSign_insert U j j hj, if_neg (lt_irrefl j)]

theorem jwSign_erase_self {n : ℕ} (U : Finset (Fin n)) (j : Fin n) :
    jwSign (U.erase j) j = jwSign U j := by
  rw [jwSign_erase, if_neg (fun h => lt_irrefl j h.2)]

theorem jwSign_sq {n : ℕ} (U : Finset (Fin n)) (j : Fin n) : jwSign U j * jwSign U j = 1 := by
  rw [jwSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ## Entries -/

theorem creation_apply' (n : ℕ) (j : Fin n) (S T : Finset (Fin n)) :
    creation n j S T = if j ∉ T ∧ S = insert j T then jwSign T j else 0 := by
  rw [creation_apply]
  by_cases h1 : j ∈ S ∧ T = S.erase j
  · obtain ⟨hjS, rfl⟩ := h1
    rw [if_pos ⟨hjS, rfl⟩, if_pos ⟨Finset.notMem_erase j S, (Finset.insert_erase hjS).symm⟩,
      jwSign_erase_self]
  · rw [if_neg h1, if_neg]
    rintro ⟨hjT, rfl⟩
    exact h1 ⟨Finset.mem_insert_self j T, (Finset.erase_insert hjT).symm⟩

theorem mul_annihilation_apply' {n : ℕ} (j : Fin n) (X : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (S U : Finset (Fin n)) :
    (X * annihilation n j) S U = if j ∈ U then jwSign U j * X S (U.erase j) else 0 := by
  rw [Matrix.mul_apply]
  simp only [annihilation_apply, mul_ite, mul_zero]
  by_cases h : j ∈ U
  · simp [h, mul_comm]
  · simp [h]

theorem mul_creation_apply' {n : ℕ} (j : Fin n) (X : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ)
    (S U : Finset (Fin n)) :
    (X * creation n j) S U = if j ∈ U then 0 else jwSign U j * X S (insert j U) := by
  rw [Matrix.mul_apply]
  simp only [creation_apply', mul_ite, mul_zero]
  by_cases h : j ∈ U
  · simp [h]
  · simp only [h, not_false_eq_true, true_and, if_false]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]

/-! ## The canonical anticommutation relations -/

theorem annihilation_anticomm (n : ℕ) (i j : Fin n) :
    annihilation n i * annihilation n j + annihilation n j * annihilation n i = 0 := by
  ext S U
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_annihilation_apply', annihilation_apply]
  by_cases hij : i = j
  · subst hij
    simp
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;>
    simp only [hi, hj, Finset.mem_erase, ne_eq, hij, Ne.symm hij, not_false_eq_true, true_and,
      and_true, false_and, if_false, if_true, mul_zero, add_zero, zero_add]
  rw [Finset.erase_right_comm]
  split_ifs with hS
  · rw [jwSign_erase, jwSign_erase]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [hi, hj, h, not_lt_of_gt h]; ring
    · simp [hi, hj, h, not_lt_of_gt h]; ring
  · simp

theorem creation_anticomm (n : ℕ) (i j : Fin n) :
    creation n i * creation n j + creation n j * creation n i = 0 := by
  have h := congrArg transpose (annihilation_anticomm n j i)
  rw [transpose_add, transpose_mul, transpose_mul, transpose_zero] at h
  simpa [creation, add_comm] using h

theorem annihilation_creation_anticomm (n : ℕ) (i j : Fin n) :
    annihilation n i * creation n j + creation n j * annihilation n i =
      if i = j then 1 else 0 := by
  ext S U
  simp only [Matrix.add_apply, mul_annihilation_apply', mul_creation_apply', annihilation_apply,
    creation_apply']
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Matrix.one_apply]
    by_cases hi : i ∈ U
    · simp only [hi, if_true, Finset.notMem_erase, not_false_eq_true, true_and,
        Finset.insert_erase hi, jwSign_erase_self, mul_zero, zero_add]
      split_ifs <;> simp [jwSign_sq]
    · simp only [hi, if_false, Finset.mem_insert_self, true_and, Finset.erase_insert hi,
        jwSign_insert_self U i hi, add_zero]
      split_ifs <;> simp [jwSign_sq]
  · rw [if_neg hij, Matrix.zero_apply]
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · simp [hi, hj, Ne.symm hij]
    · simp only [hi, hj, if_true, if_false, Finset.mem_insert, hij, false_or, true_and,
        Finset.mem_erase, ne_eq, Ne.symm hij, not_false_eq_true, and_true]
      rw [Finset.erase_insert_of_ne (Ne.symm hij)]
      split_ifs with hS
      · rw [jwSign_insert U i j hj, jwSign_erase U j i]
        rcases lt_or_gt_of_ne hij with h | h
        · simp [hi, h, not_lt_of_gt h]; ring
        · simp [hi, h, not_lt_of_gt h]; ring
      · simp
    · simp [hi, hij]
    · simp [hi, hj, hij]

/-! ## The Majorana relations -/

theorem creation_annihilation_anticomm (n : ℕ) (i j : Fin n) :
    creation n i * annihilation n j + annihilation n j * creation n i =
      if i = j then 1 else 0 := by
  rw [add_comm, annihilation_creation_anticomm]
  simp only [eq_comm]

theorem majorana_anticomm (l : ℕ) (k m : MajoranaIndex l) :
    majorana l k * majorana l m + majorana l m * majorana l k =
      if k = m then (2 : ℂ) • (1 : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) else 0 := by
  obtain ⟨i, p⟩ := k
  obtain ⟨j, q⟩ := m
  set a := annihilation l
  set c := creation l
  have hAA := annihilation_anticomm l i j
  have hCC := creation_anticomm l i j
  have hAC := annihilation_creation_anticomm l i j
  have hCA := creation_annihilation_anticomm l i j
  have hδ : ∀ M : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ,
      (if i = j then (1 : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ) else 0) +
        (if i = j then 1 else 0) = if i = j then (2 : ℂ) • 1 else 0 := by
    intro _
    split_ifs <;> simp [two_smul]
  fin_cases p <;> fin_cases q <;> simp only [majorana, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    ite_true, one_ne_zero, zero_ne_one, ite_false, Prod.mk.injEq, and_true, and_false]
  · rw [show (a i + c i) * (a j + c j) + (a j + c j) * (a i + c i) =
        (a i * a j + a j * a i) + (c i * c j + c j * c i) + (a i * c j + c j * a i) +
          (c i * a j + a j * c i) by noncomm_ring, hAA, hCC, hAC, hCA, zero_add, zero_add,
      hδ 0]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add,
      show (a i + c i) * (a j - c j) + (a j - c j) * (a i + c i) =
        (a i * a j + a j * a i) - (c i * c j + c j * c i) - (a i * c j + c j * a i) +
          (c i * a j + a j * c i) by noncomm_ring, hAA, hCC, hAC, hCA]
    simp
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_add,
      show (a i - c i) * (a j + c j) + (a j + c j) * (a i - c i) =
        (a i * a j + a j * a i) - (c i * c j + c j * c i) + (a i * c j + c j * a i) -
          (c i * a j + a j * c i) by noncomm_ring, hAA, hCC, hAC, hCA]
    simp
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, Complex.I_mul_I,
      show (a i - c i) * (a j - c j) + (a j - c j) * (a i - c i) =
        (a i * a j + a j * a i) + (c i * c j + c j * c i) - (a i * c j + c j * a i) -
          (c i * a j + a j * c i) by noncomm_ring, hAA, hCC, hAC, hCA, zero_add, zero_sub,
      sub_eq_add_neg, ← neg_add, neg_smul, one_smul, neg_neg, hδ 0]

theorem isClifford_majorana (l : ℕ) : Clifford.IsClifford (majorana l) :=
  majorana_anticomm l

theorem majoranaOf_eq_cliffordSum (l : ℕ) (v : MajoranaIndex l → ℂ) :
    majoranaOf l v = Clifford.cliffordSum (majorana l) v := rfl

end SymPlGH.Paper.MatchgateCycles
