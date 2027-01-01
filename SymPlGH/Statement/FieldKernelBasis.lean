module

public import SymPlGH.Statement.FieldColumnBasis

/-!
# The kernel vectors of the unflagged columns

See Section 15.

Every column lies in the span of the flagged columns up to it (`colVec_mem_span_flagged_le`). So an
unflagged column `k` is a combination of the flagged columns before it (`exists_kerCoeffs`). The
coefficients are unique (`kerCoeffs_unique`, by independence of the flagged columns). The kernel vector
`kerVec B k = kerCoeffs B k − e_k` lies in the kernel of `B` (`mulVec_kerVec`). The kernel vectors of the
unflagged columns form a basis of the kernel (`kerVec_linearIndependent`, `mem_span_kerVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open scoped BigOperators Classical

variable {K : Type} [Field K] {m c : ℕ} (B : Matrix (Fin m) (Fin c) K)

/-- Each column lies in the span of the flagged columns up to it. -/
theorem colVec_mem_span_flagged_le (k : Fin c) :
    colVec B k ∈ Submodule.span K (colVec B '' {j | Flagged B j ∧ j ≤ k}) := by
  induction' h : k.val using Nat.strong_induction_on with n ih generalizing k
  by_cases hf : Flagged B k
  · exact Submodule.subset_span ⟨k, ⟨hf, le_rfl⟩, rfl⟩
  · have hmem : colVec B k ∈ Submodule.span K (earlierCols B k) := not_not.mp hf
    refine (Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨j, hj, rfl⟩
    have := ih j.val (h ▸ hj) j rfl
    refine (Submodule.span_mono ?_) this
    rintro _ ⟨j', ⟨hf', hle⟩, rfl⟩
    exact ⟨j', ⟨hf', hle.trans (le_of_lt hj)⟩, rfl⟩

/-- The admissible coefficient vectors of column `k`: supported on the flagged columns before `k`. -/
def KerSupport (k : Fin c) (z : Fin c → K) : Prop := ∀ j, (¬ Flagged B j ∨ k ≤ j) → z j = 0

/-- Each unflagged column is a combination of earlier flagged columns. -/
theorem exists_kerCoeffs (k : Fin c) (hk : ¬ Flagged B k) :
    ∃ z : Fin c → K, KerSupport B k z ∧ ∑ j, z j • colVec B j = colVec B k := by
  have hmem := colVec_mem_span_flagged_le B k
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨g, hg⟩ := hmem
  let z : Fin c → K := fun j => if h : Flagged B j ∧ j ≤ k then g ⟨j, h⟩ else 0
  refine ⟨z, ?_, ?_⟩
  · intro j hj
    show (if h : Flagged B j ∧ j ≤ k then g ⟨j, h⟩ else 0) = 0
    split_ifs with h
    · exfalso
      rcases hj with hj | hj
      · exact hj h.1
      · have : j = k := le_antisymm h.2 hj
        exact hk (this ▸ h.1)
    · rfl
  · calc ∑ j, z j • colVec B j
        = ∑ j ∈ Finset.univ.filter (fun j => Flagged B j ∧ j ≤ k), z j • colVec B j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · rfl
          · show (if h : Flagged B j ∧ j ≤ k then g ⟨j, h⟩ else 0) • colVec B j = 0
            rw [dite_eq_right_iff.mpr (fun h' => absurd h' h), zero_smul]
      _ = ∑ j : {j // Flagged B j ∧ j ≤ k}, z j.1 • colVec B j.1 :=
          Finset.sum_subtype _ (fun j => by simp) _
      _ = ∑ j : {j // Flagged B j ∧ j ≤ k}, g j • colVec B j.1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          show (if h : Flagged B j.1 ∧ j.1 ≤ k then g ⟨j.1, h⟩ else 0) • colVec B j.1 = _
          split_ifs with h
          · rfl
          · exact absurd j.2 h
      _ = colVec B k := hg

/-- The coefficients of an unflagged column through the flagged columns before it. -/
def kerCoeffs (k : Fin c) : Fin c → K := by
  classical
  exact if hk : Flagged B k then 0 else (exists_kerCoeffs B k hk).choose

/-- The kernel vector of column `k`. -/
def kerVec (k : Fin c) : Fin c → K := kerCoeffs B k - Pi.single k 1

/-- For an unflagged column, the kernel coefficients are supported on the flagged columns before it
    and express the column as their combination. -/
theorem kerCoeffs_spec (k : Fin c) (hk : ¬ Flagged B k) :
    KerSupport B k (kerCoeffs B k) ∧ ∑ j, kerCoeffs B k j • colVec B j = colVec B k := by
  classical
  unfold kerCoeffs
  simp only [hk, dite_false]
  exact (exists_kerCoeffs B k hk).choose_spec

/-- Matrix-vector multiplication is the combination of the columns. -/
theorem mulVec_eq_sum_colVec (x : Fin c → K) : B.mulVec x = ∑ j, x j • colVec B j := by
  funext i
  simp [Matrix.mulVec, dotProduct, colVec, Finset.sum_apply, mul_comm]

/-- **The kernel vector lies in the kernel.** -/
theorem mulVec_kerVec (k : Fin c) (hk : ¬ Flagged B k) : B.mulVec (kerVec B k) = 0 := by
  rw [kerVec, Matrix.mulVec_sub, mulVec_eq_sum_colVec, (kerCoeffs_spec B k hk).2,
    mulVec_eq_sum_colVec]
  simp [Pi.single_apply]

/-- A combination of flagged columns vanishes only trivially. -/
theorem eq_zero_of_flagged_support (x : Fin c → K) (hx : ∀ j, ¬ Flagged B j → x j = 0)
    (h0 : ∑ j, x j • colVec B j = 0) : x = 0 := by
  classical
  have hli := linearIndependent_flagged B
  rw [Fintype.linearIndependent_iff] at hli
  have : ∑ j : {k // Flagged B k}, x j.1 • colVec B j.1 = 0 := by
    calc ∑ j : {k // Flagged B k}, x j.1 • colVec B j.1
        = ∑ j ∈ Finset.univ.filter (fun j => Flagged B j), x j • colVec B j :=
          (Finset.sum_subtype _ (fun j => by simp) (fun j => x j • colVec B j)).symm
      _ = ∑ j, x j • colVec B j := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hx j hj]
      _ = 0 := h0
  funext j
  by_cases hj : Flagged B j
  · exact hli (fun j => x j.1) this ⟨j, hj⟩
  · exact hx j hj

/-- **Every kernel vector is the combination of the kernel vectors of the unflagged columns with its
own unflagged coordinates (negated).** -/
theorem mem_span_kerVec (x : Fin c → K) (hx : B.mulVec x = 0) :
    x = ∑ k : {k // ¬ Flagged B k}, (-x k.1) • kerVec B k.1 := by
  classical
  have key : x - ∑ k : {k // ¬ Flagged B k}, (-x k.1) • kerVec B k.1 = 0 := by
    apply eq_zero_of_flagged_support B
    · intro j hj
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kerVec]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · have : kerCoeffs B j j = 0 := (kerCoeffs_spec B j hj).1 j (Or.inr le_rfl)
        simp [this]
      · intro k _ hkj
        have hne : k.1 ≠ j := fun h => hkj (Subtype.ext h)
        have : kerCoeffs B k.1 j = 0 := (kerCoeffs_spec B k.1 k.2).1 j (Or.inl hj)
        simp [this, Ne.symm hne]
      · simp
    · rw [← mulVec_eq_sum_colVec, Matrix.mulVec_sub, hx, Matrix.mulVec_sum, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mulVec_smul, mulVec_kerVec B k.1 k.2, smul_zero]
  exact sub_eq_zero.mp key

/-- **The kernel vectors of the unflagged columns are linearly independent.** -/
theorem kerVec_linearIndependent :
    LinearIndependent K (fun k : {k // ¬ Flagged B k} => kerVec B k.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have := congrFun hg k.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, kerVec] at this
  rw [Finset.sum_eq_single k] at this
  · have hz : kerCoeffs B k.1 k.1 = 0 := (kerCoeffs_spec B k.1 k.2).1 k.1 (Or.inr le_rfl)
    simpa [hz] using this
  · intro k' _ hk'
    have hne : k'.1 ≠ k.1 := fun h => hk' (Subtype.ext h)
    have : kerCoeffs B k'.1 k.1 = 0 := (kerCoeffs_spec B k'.1 k'.2).1 k.1 (Or.inl k.2)
    simp [this, Ne.symm hne]
  · simp

end SymPlGH.Statement.FieldSolve
