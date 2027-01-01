module

public import SymPlGH.Paper.PrintedForms.AllGraphsPrinted

/-!
# Entries that are roots of unity (Section 8.6, the step after Theorem 8.8)

Let `H` be a Hadamard matrix of order `m` whose entries are roots of unity of order dividing
`N`, so that `H^{N-1}` is the conjugate of `H`. The two forms of the hypothesis agree:

* if `H` is equivalent to a matrix that satisfies the group condition, every product
  `H_a ∘ conj H_{a'} ∘ H_c` of three rows is a multiple of a row
  (`rowProducts_of_rootEquivalent_groupCondition`): in the equivalent matrix the rows contain
  the vector of ones and are closed under the entrywise product, so they form a group;
* conversely (`rowFailure_of_not_rootEquivalent_groupCondition`);
* together: `rowFailure_iff_not_rootEquivalent_groupCondition`.

`rootsOfUnity_step` is the step as printed: with three such rows, the problem of `bip(H)` is
hard on all graphs and already on the bipartite graphs, and if `H` is symmetric the problem of
`H` is hard on all graphs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix
open scoped BigOperators

section Group

variable {K : Type*} [Field K] {m : ℕ}

/-- In a matrix with the group condition, every power of a row is a row. -/
theorem groupCondition_pow_row [NeZero m] {M : Matrix (Fin m) (Fin m) K}
    (hM : SatisfiesGroupCondition M) (i : Fin m) :
    ∀ k : ℕ, ∃ r, ∀ c, M i c ^ k = M r c := by
  intro k
  induction k with
  | zero => exact ⟨0, fun c => by rw [pow_zero, hM.1 c]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨r', hr'⟩ := hM.2.2 r i
    exact ⟨r', fun c => by rw [pow_succ, hr c, hr' c]⟩

/-- **The two forms of the hypothesis, one direction.** Let the entries of `H` be roots of
unity of order dividing `N`. If `H` is equivalent to a matrix that satisfies the group
condition, then for all rows `a`, `a'`, `c` the vector `H_a ∘ H_{a'}^{N-1} ∘ H_c` (with
`H^{N-1}` the conjugate of `H`) is a multiple of a row. -/
theorem rowProducts_of_rootEquivalent_groupCondition [NeZero m] {N : ℕ}
    (H : Matrix (Fin m) (Fin m) K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (h : ∃ M, RootEquivalent H M ∧ SatisfiesGroupCondition M) :
    ∀ a b x : Fin m, ∃ (y : Fin m) (l : K), ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c := by
  classical
  obtain ⟨M, ⟨σ, τ, s, t, hs, ht, hMH⟩, hM⟩ := h
  choose ks ks_pos hks using hs
  choose kt kt_pos hkt using ht
  set Q : ℕ := N * (∏ r, ks r) * ∏ c, kt c with hQ
  have Qpos : 0 < Q := by
    rw [hQ]
    refine Nat.mul_pos (Nat.mul_pos hN ?_) ?_
    · exact Finset.prod_pos fun r _ => ks_pos r
    · exact Finset.prod_pos fun c _ => kt_pos c
  have sQ : ∀ r, s r ^ Q = 1 := fun r => by
    obtain ⟨u, hu⟩ : ks r ∣ Q := (Finset.dvd_prod_of_mem ks (Finset.mem_univ r)).trans
      ((Dvd.intro_left _ rfl).trans (Dvd.intro _ rfl))
    rw [hu, pow_mul, hks, one_pow]
  have tQ : ∀ c, t c ^ Q = 1 := fun c => by
    obtain ⟨u, hu⟩ : kt c ∣ Q := (Finset.dvd_prod_of_mem kt (Finset.mem_univ c)).trans
      (Dvd.intro_left _ rfl)
    rw [hu, pow_mul, hkt, one_pow]
  have HQ : ∀ u v, H u v ^ Q = 1 := fun u v => by
    obtain ⟨w, hw⟩ : N ∣ Q := (Dvd.intro _ rfl).trans (Dvd.intro _ rfl)
    rw [hw, pow_mul, hroot, one_pow]
  have ne_of_pow : ∀ {z : K}, z ^ Q = 1 → z ≠ 0 := fun hz h0 => by
    rw [h0, zero_pow Qpos.ne'] at hz
    exact zero_ne_one hz
  have MQ : ∀ r c, M r c ^ Q = 1 := fun r c => by
    rw [hMH, mul_pow, mul_pow, sQ, tQ, HQ, one_mul, one_mul]
  -- the inverse of a row is a row
  have inv : ∀ i, ∃ j, ∀ c, M i c * M j c = 1 := fun i => by
    obtain ⟨j, hj⟩ := groupCondition_pow_row hM i (Q - 1)
    refine ⟨j, fun c => ?_⟩
    rw [← hj c, ← pow_succ', Nat.sub_add_cancel Qpos, MQ]
  have hH : ∀ r c, H (σ r) (τ c) = M r c * (s r)⁻¹ * (t c)⁻¹ := fun r c => by
    rw [hMH]
    field_simp [ne_of_pow (sQ r), ne_of_pow (tQ c)]
  have Hinv : ∀ u v, H u v ^ (N - 1) = (H u v)⁻¹ := fun u v => by
    have h1 : H u v ^ (N - 1) * H u v = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hN, hroot]
    exact eq_inv_of_mul_eq_one_left h1
  intro a b x
  set r1 := σ.symm a
  set r2 := σ.symm b
  set r3 := σ.symm x
  obtain ⟨j, hj⟩ := inv r2
  obtain ⟨k1, hk1⟩ := hM.2.2 r1 j
  obtain ⟨k, hk⟩ := hM.2.2 k1 r3
  refine ⟨σ k, s r2 * s k * (s r1)⁻¹ * (s r3)⁻¹, fun c => ?_⟩
  obtain ⟨c', rfl⟩ : ∃ c', τ c' = c := ⟨τ.symm c, by simp⟩
  have ea : a = σ r1 := by simp [r1]
  have eb : b = σ r2 := by simp [r2]
  have ex : x = σ r3 := by simp [r3]
  rw [Hinv, ea, eb, ex, hH, hH, hH, hH]
  have hMj : M j c' = (M r2 c')⁻¹ := (eq_inv_of_mul_eq_one_right (hj c'))
  have hprod : M r1 c' * (M r2 c')⁻¹ * M r3 c' = M k c' := by
    rw [← hk c', ← hk1 c', hMj]
  have h1 := ne_of_pow (sQ r1)
  have h2 := ne_of_pow (sQ r2)
  have h3 := ne_of_pow (sQ r3)
  have hk' := ne_of_pow (sQ k)
  have htc := ne_of_pow (tQ c')
  have hm2 := ne_of_pow (MQ r2 c')
  rw [← hprod]
  field_simp

/-- **The two forms of the hypothesis agree.** Let the entries of `H` be roots of unity of
order dividing `N`. There are rows `a`, `a'`, `c` for which `H_a ∘ H_{a'}^{N-1} ∘ H_c` is not a
multiple of a row if and only if `H` is not equivalent to a matrix that satisfies the group
condition. -/
theorem rowFailure_iff_not_rootEquivalent_groupCondition [NeZero m] {N : ℕ}
    (H : Matrix (Fin m) (Fin m) K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1) :
    (∃ a b x : Fin m, ∀ (y : Fin m) (l : K), ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ↔
      ¬ ∃ M, RootEquivalent H M ∧ SatisfiesGroupCondition M := by
  constructor
  · rintro ⟨a, b, x, hf⟩ hM
    obtain ⟨y, l, hyl⟩ := rowProducts_of_rootEquivalent_groupCondition H hN hroot hM a b x
    exact hf y l hyl
  · exact rowFailure_of_not_rootEquivalent_groupCondition H hN hroot

end Group

/-- **Entries that are roots of unity** (Section 8.6, displayed statement). Let `H` be a
Hadamard matrix of order `m ≥ 1` over an exact presented field whose entries are roots of unity
of order dividing `N` (so `H^{N-1}` is the conjugate of `H`), and suppose that for some rows
`a`, `a'`, `c` the vector `H_a ∘ conj H_{a'} ∘ H_c` is not a multiple of a row; there are such
rows if and only if `H` is not equivalent to a matrix that satisfies the group condition. Then,
in any numbering of its colours, the problem of `bip(H)` is hard on all graphs and already on
the bipartite graphs; and if `H` is symmetric, the problem of `H` is hard on all graphs. -/
theorem rootsOfUnity_step {m N n : ℕ} [NeZero m] (P : Presentation m)
    (H : Matrix (Fin m) (Fin m) P.K) (hN : 0 < N) (hroot : ∀ a b, H a b ^ N = 1)
    (hhad : ∀ a b, ∑ c, H a c * H b c ^ (N - 1) = if a = b then (m : P.K) else 0)
    (hfail : ∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
      ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c)
    (e : Fin n ≃ Bool × Fin m) :
    ((∃ a b x : Fin m, ∀ (y : Fin m) (l : P.K),
        ¬ ∀ c, H a c * H b c ^ (N - 1) * H x c = l * H y c) ↔
      ¬ ∃ M, RootEquivalent H M ∧ SatisfiesGroupCondition M) ∧
    GraphMatrixStructuredTuringHard (P.graphDomain n) (fun i i' => bipMatrix H (e i) (e i')) ∧
    BipartiteGraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i i' => bipMatrix H (e i) (e i')) ∧
    ((∀ a b, H a b = H b a) → GraphMatrixStructuredTuringHard P H) :=
  ⟨rowFailure_iff_not_rootEquivalent_groupCondition H hN hroot,
    rootHadamard_bipMatrix_graphMatrixHard P H hN hroot hhad (Or.inl hfail) e,
    rootHadamard_bipMatrix_bipartiteGraphMatrixHard P H hN hroot hhad (Or.inl hfail) e,
    fun _ => rootHadamard_graphMatrixHard P H hN hroot hhad hfail⟩

end SymPlGH.Paper.AllGraphs
