module

public import SymPlGH.Statement.FieldColumnSelectProgram

/-!
# The flagged columns are a basis of the column span

See Section 15.

A column of a matrix over a field is *flagged* when it is not in the span of the columns before it
(the test of `columnFlagsProgram`, `prefixMat_solvable_iff`). The flagged columns are linearly
independent (`linearIndependent_flagged`) and span the column span (`span_flagged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Statement.FieldSolve

open scoped BigOperators

variable {K : Type} [Field K] {m c : ℕ} (B : Matrix (Fin m) (Fin c) K)

/-- The column `k`. -/
def colVec (k : Fin c) : Fin m → K := fun i => B i k

/-- The columns before `k`. -/
def earlierCols (k : Fin c) : Set (Fin m → K) := colVec B '' {j | j < k}

/-- A column is flagged when it is not in the span of the columns before it. -/
def Flagged (k : Fin c) : Prop := colVec B k ∉ Submodule.span K (earlierCols B k)

/-- Every column lies in the span of the flagged columns. -/
theorem colVec_mem_span_flagged (k : Fin c) :
    colVec B k ∈ Submodule.span K (colVec B '' {j | Flagged B j}) := by
  induction' h : k.val using Nat.strong_induction_on with n ih generalizing k
  by_cases hf : Flagged B k
  · exact Submodule.subset_span ⟨k, hf, rfl⟩
  · have hmem : colVec B k ∈ Submodule.span K (earlierCols B k) := not_not.mp hf
    refine (Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨j, hj, rfl⟩
    exact ih j.val (h ▸ hj) j rfl

/-- **The flagged columns are linearly independent.** -/
theorem linearIndependent_flagged :
    LinearIndependent K (fun k : {k // Flagged B k} => colVec B k.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hne
  let s' := s.filter fun k => g k ≠ 0
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  let k := s'.max' hs'
  have hk : k ∈ s' := Finset.max'_mem s' hs'
  have hks : k ∈ s := (Finset.mem_filter.mp hk).1
  have hgk : g k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hlt : ∀ j ∈ s, j ≠ k → g j ≠ 0 → j.1 < k.1 := by
    intro j hj hjk hgj
    have hle : j ≤ k := Finset.le_max' s' j (Finset.mem_filter.mpr ⟨hj, hgj⟩)
    exact (lt_of_le_of_ne hle hjk : j < k)
  have hsplit := Finset.add_sum_erase s (fun j => g j • colVec B j.1) hks
  rw [hsum] at hsplit
  have hvk : colVec B k.1 = (g k)⁻¹ • -(∑ j ∈ s.erase k, g j • colVec B j.1) := by
    rw [eq_inv_smul_iff₀ hgk]
    linear_combination (norm := module) hsplit
  apply k.2
  rw [hvk]
  refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_))
  have hjs := Finset.mem_of_mem_erase hj
  have hjk := Finset.ne_of_mem_erase hj
  by_cases hgj : g j = 0
  · rw [hgj, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, hlt j hjs hjk hgj, rfl⟩)

/-- The test of `columnFlagsProgram` is the span test. -/
theorem prefixMat_solvable_iff {d : ℕ} (P : Presentation d) (B : Matrix (Fin m) (Fin c) P.K)
    (k : Fin c) :
    (∃ z : Fin (k.val + 1) → P.K, (prefixMat P B k.val k.isLt.le).mulVec z = colVec B k) ↔
      ¬ Flagged B k := by
  have hmv : ∀ z : Fin (k.val + 1) → P.K, (prefixMat P B k.val k.isLt.le).mulVec z =
      ∑ j : Fin k.val, z j.succ • colVec B (Fin.castLE k.isLt.le j) := by
    intro z
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, prefixMat, colVec, Finset.sum_apply, mul_comm]
  let e : Fin k.val ≃ {j : Fin c // j ∈ {j : Fin c | j < k}} :=
    { toFun := fun j => ⟨Fin.castLE k.isLt.le j, Fin.lt_def.mpr j.isLt⟩
      invFun := fun j => ⟨j.1.val, Fin.lt_def.mp j.2⟩
      left_inv := fun j => by ext; simp
      right_inv := fun j => by ext; simp }
  unfold Flagged earlierCols
  rw [not_not, Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun j => z (e.symm j).succ, ?_⟩
    rw [← hz, hmv, ← e.sum_comp]
    simp [e]
  · rintro ⟨g, hg⟩
    refine ⟨Fin.cases 0 fun j => g (e j), ?_⟩
    rw [hmv, ← hg, ← e.sum_comp]
    simp [e]

end SymPlGH.Statement.FieldSolve
