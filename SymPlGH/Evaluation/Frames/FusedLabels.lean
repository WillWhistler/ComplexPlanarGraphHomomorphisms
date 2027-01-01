module

public import SymPlGH.Evaluation.Frames.FusedFrame
public import SymPlGH.Evaluation.Frames.CodeLibrary
public import SymPlGH.Evaluation.Frames.RegularProjection
public import SymPlGH.Core.Physical.PhysicalCopyPartitionComparison
public import SymPlGH.Core.Physical.PhysicalCopyPairRelations

/-!
# Sorts on a cable of the fused code (Lemma 13.19)

See Lemma 13.19. On a cable of the fused code (`CodeFamily.fused`) every point carries its
sort. The crossing of the fused code moves sorts with the points, so the coherent exchange
representation `ρ` of a permutation moves the sort pattern of a cable by that permutation
(`CodeFamily.fusedExchange_sorts`), and conjugates the sort projections accordingly
(`CodeFamily.fusedExchange_sortProjection`). The physical pair tests commute with every sort
projection and vanish between slots of different prescribed sorts; hence the regular projection
of the fused code commutes with every sort projection (`CodeFamily.fusedRegular_sortProjection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv
open scoped Matrix

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The self-passage of the fused code on two ports. -/
def fR : Matrix (Fin 2 → F.Pt) (Fin 2 → F.Pt) ℂ := F.fused.selfPorts ()

/-- The fused two-port exchange squares to the identity. -/
theorem fR_square : F.fR * F.fR = 1 := F.fused.selfPorts_square ()
/-- The fused two-port exchange satisfies the adjacent braid relation. -/
theorem fR_braid : SatisfiesAdjacentBraid F.fR := F.fused.selfPorts_braid ()
/-- The fused two-port exchange is self-adjoint. -/
theorem fR_adjoint : (F.fR)ᴴ = F.fR := F.fused.selfPorts_adjoint ()
/-- The fused two-port exchange fixes every constant pair. -/
theorem fR_fix (c : F.Pt) (x : Fin 2 → F.Pt) :
    F.fR x (fun _ => c) = if x = (fun _ => c) then 1 else 0 := F.fused.selfPorts_fix () c x
/-- The fused two-port exchange is natural for copying. -/
theorem fR_natural : SatisfiesCopyNaturality F.fR := F.fused.selfPorts_natural ()
/-- The fused two-port exchange satisfies the copy-unit flip relation. -/
theorem fR_flip : SatisfiesCopyUnitFlip F.fR := F.fused.selfPorts_flip ()

/-- The entries of the fused two-port exchange are those of the fused crossing. -/
theorem fR_apply (u v : Fin 2 → F.Pt) : F.fR u v = F.fusedCross (u 0, u 1) (v 0, v 1) := rfl

/-- A nonzero entry of the fused two-port exchange swaps the sorts of its two ports. -/
theorem fR_ne_zero {u v : Fin 2 → F.Pt} (h : F.fR u v ≠ 0) :
    (v 0).1 = (u 1).1 ∧ (v 1).1 = (u 0).1 := by
  rw [fR_apply] at h
  by_contra hc
  exact h (F.fusedCross_eq_zero _ _ (not_and_or.mp hc))

/-- The coherent exchange representation of the fused code on `m + 2` wires. -/
abbrev fρ (m : ℕ) : Perm (Fin (m + 2)) →* Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ :=
  physicalExchangeRepresentation (n := m + 1) F.fR F.fR_square F.fR_braid

/-- The physical pair test of the fused code on `m + 2` wires. -/
abbrev fTest (m : ℕ) (i j : Fin (m + 2)) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ :=
  physicalCopyPairTest F.fR F.fR_square F.fR_braid i j

/-- The projection onto the cables of the fused code whose points have the sorts `w`. -/
def sortProjection {L : ℕ} (w : Fin L → σ) : Matrix (Fin L → F.Pt) (Fin L → F.Pt) ℂ :=
  diagonal fun v => if ∀ i, (v i).1 = w i then 1 else 0

/-- The sort projection of a sort word is idempotent. -/
theorem sortProjection_idem {L : ℕ} (w : Fin L → σ) :
    F.sortProjection w * F.sortProjection w = F.sortProjection w := by
  rw [sortProjection, diagonal_mul_diagonal]
  congr 1; funext v; by_cases h : ∀ i, (v i).1 = w i <;> simp [h]

/-- The sort projection of a sort word is self-adjoint. -/
theorem sortProjection_adjoint {L : ℕ} (w : Fin L → σ) :
    (F.sortProjection w)ᴴ = F.sortProjection w := by
  rw [sortProjection, diagonal_conjTranspose]
  congr 1; funext v; by_cases h : ∀ i, (v i).1 = w i <;> simp [h]

/-- **The exchange moves the sorts with the points**: a nonzero entry `ρ(π)(u, v)` has
`sort (v i) = sort (u (π i))`. -/
theorem fusedExchange_sorts (m : ℕ) (π : Perm (Fin (m + 2))) (u v : Fin (m + 2) → F.Pt)
    (h : F.fρ m π u v ≠ 0) : ∀ i, (v i).1 = (u (π i)).1 := by
  let S : Submonoid (Perm (Fin (m + 2))) :=
    { carrier := {π | ∀ u v, F.fρ m π u v ≠ 0 → ∀ i, (v i).1 = (u (π i)).1}
      one_mem' := by
        intro u v h i
        simp only [map_one, Matrix.one_apply] at h
        by_cases e : u = v
        · subst e; rfl
        · exact absurd (ite_eq_right e) h
      mul_mem' := by
        intro a b ha hb u v h i
        rw [map_mul, Matrix.mul_apply] at h
        obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        rw [hb w v (right_ne_zero_of_mul hw) i, ha u w (left_ne_zero_of_mul hw) (b i)]
        rfl }
  have gen : ∀ k : Fin (m + 1), adjacentSwap k ∈ S := by
    intro k u v h i
    change F.fρ m (adjacentSwap k) u v ≠ 0 at h
    rw [physicalExchangeRepresentation_swap, placedExchange, localizeMatrix_apply] at h
    split_ifs at h with off
    · have hr := F.fR_ne_zero h
      simp only [Function.comp_apply] at hr
      have p0 : (adjacentWirePorts k 0) = k.castSucc := Fin.ext (Nat.add_zero _)
      have p1 : (adjacentWirePorts k 1) = k.succ := Fin.ext rfl
      rw [p0, p1] at hr
      by_cases i0 : i = k.castSucc
      · subst i0
        rw [hr.1]; simp [adjacentSwap, Equiv.swap_apply_left]
      · by_cases i1 : i = k.succ
        · subst i1
          rw [hr.2]; simp [adjacentSwap, Equiv.swap_apply_right]
        · have hi : i ∉ Set.range (adjacentWirePorts k) := by
            rintro ⟨p, rfl⟩
            fin_cases p
            · exact i0 p0
            · exact i1 p1
          rw [← off i hi]
          simp [adjacentSwap, Equiv.swap_apply_of_ne_of_ne i0 i1]
    · exact absurd rfl h
  have top : S = ⊤ := by
    rw [eq_top_iff, ← adjacentSwap_closure (m + 1), Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    exact gen k
  have : π ∈ S := by rw [top]; trivial
  exact this u v h

/-- **The exchange conjugates the sort projections**: `ρ(π) Λ_w = Λ_{w ∘ π⁻¹} ρ(π)`. -/
theorem fusedExchange_sortProjection (m : ℕ) (π : Perm (Fin (m + 2))) (w : Fin (m + 2) → σ) :
    F.fρ m π * F.sortProjection w = F.sortProjection (fun i => w (π⁻¹ i)) * F.fρ m π := by
  ext u v
  simp only [sortProjection, mul_diagonal, diagonal_mul]
  by_cases h : F.fρ m π u v = 0
  · rw [h, zero_mul, mul_zero]
  · have hs := F.fusedExchange_sorts m π u v h
    have e : (∀ i, (v i).1 = w i) ↔ ∀ i, (u i).1 = w (π⁻¹ i) := by
      constructor
      · intro hv i
        have := hv (π⁻¹ i)
        rw [hs] at this
        simpa using this
      · intro hu i
        rw [hs, hu]
        simp
    simp only [e]
    ring

/-- A permutation placing the first two wires at two given distinct wires. -/
theorem exists_perm_zero_one {m : ℕ} {i j : Fin (m + 2)} (h : i ≠ j) :
    ∃ τ : Perm (Fin (m + 2)), τ 0 = i ∧ τ 1 = j := by
  let a := Equiv.swap (0 : Fin (m + 2)) i
  let j' := a j
  have hj' : j' ≠ 0 := by
    intro e
    apply h
    have := congrArg a e
    simp only [j', a, Equiv.swap_apply_self] at this
    rw [this, Equiv.swap_apply_left]
  refine ⟨a * Equiv.swap 1 j', ?_, ?_⟩
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm hj')]
    exact Equiv.swap_apply_left _ _
  · rw [Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_self _ _ _

/-- Each slot-equality test of the fused frame is conjugate by a slot permutation to a
    coordinate-equality projection. -/
theorem fTest_eq_conj (m : ℕ) {i j : Fin (m + 2)} (h : i ≠ j) :
    ∃ τ : Perm (Fin (m + 2)), F.fTest m i j =
      F.fρ m τ * coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 *
        F.fρ m τ⁻¹ := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one h
  refine ⟨τ, ?_⟩
  change physicalCopyPairTest F.fR F.fR_square F.fR_braid i j = _
  have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix τ 0 1
  rw [h0, h1] at cov
  rw [← cov, conjugateByPermutation,
    physicalCopyPairTest_consecutive F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
      (i := 0) (j := 1) (by simp)]

/-- Coordinate-equality projections commute with sort projections. -/
theorem coordinateEquality_sortProjection {L : ℕ} (a b : Fin L) (w : Fin L → σ) :
    coordinateEqualityProjection (C := F.Pt) (K := ℂ) a b * F.sortProjection w =
      F.sortProjection w * coordinateEqualityProjection (C := F.Pt) (K := ℂ) a b := by
  simp only [coordinateEqualityProjection, sortProjection, diagonal_mul_diagonal, mul_comm]

/-- **The pair tests commute with the sort projections.** -/
theorem fTest_sortProjection (m : ℕ) (i j : Fin (m + 2)) (w : Fin (m + 2) → σ) :
    F.fTest m i j * F.sortProjection w = F.sortProjection w * F.fTest m i j := by
  by_cases h : i = j
  · subst h
    rw [fTest, physicalCopyPairTest_same, one_mul, mul_one]
  · obtain ⟨τ, hτ⟩ := F.fTest_eq_conj m h
    rw [hτ]
    have c1 := F.fusedExchange_sortProjection m τ⁻¹ w
    have c2 := F.fusedExchange_sortProjection m τ (fun i => w (τ⁻¹⁻¹ i))
    simp only [inv_inv] at c1 c2
    have c2' : F.fρ m τ * F.sortProjection (fun i => w (τ i)) =
        F.sortProjection w * F.fρ m τ := by
      rw [c2]; congr 2; funext i; simp
    rw [mul_assoc, mul_assoc, c1, ← mul_assoc (coordinateEqualityProjection _ _),
      coordinateEquality_sortProjection, ← mul_assoc, ← mul_assoc, c2', mul_assoc, mul_assoc]
    simp only [mul_assoc]

/-- **A pair test between slots of different prescribed sorts vanishes on the sector.** -/
theorem fTest_sortProjection_eq_zero (m : ℕ) {i j : Fin (m + 2)} (w : Fin (m + 2) → σ)
    (hw : w i ≠ w j) : F.fTest m i j * F.sortProjection w = 0 := by
  have h : i ≠ j := fun e => hw (congrArg w e)
  obtain ⟨τ, h0, h1⟩ := exists_perm_zero_one h
  have cov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix τ 0 1
  rw [h0, h1] at cov
  change physicalCopyPairTest F.fR F.fR_square F.fR_braid i j * _ = _
  rw [← cov, conjugateByPermutation,
    physicalCopyPairTest_consecutive F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural
      (i := 0) (j := 1) (by simp)]
  have c1 := F.fusedExchange_sortProjection m τ⁻¹ w
  simp only [inv_inv] at c1
  rw [mul_assoc, c1]
  have zero : coordinateEqualityProjection (C := F.Pt) (K := ℂ) (0 : Fin (m + 2)) 1 *
      F.sortProjection (fun i => w (τ i)) = 0 := by
    ext u v
    simp only [coordinateEqualityProjection, sortProjection, diagonal_mul_diagonal,
      Matrix.zero_apply, diagonal_apply]
    by_cases huv : u = v
    · subst huv
      by_cases e : u 0 = u 1
      · by_cases hs : ∀ i, (u i).1 = w (τ i)
        · exfalso
          apply hw
          rw [← h0, ← h1, ← hs 0, ← hs 1, e]
        · simp [e, hs]
      · simp [e]
    · simp [huv]
  rw [mul_assoc, ← mul_assoc (coordinateEqualityProjection _ _), zero, zero_mul, mul_zero]

/-- The regular projection of the fused code on `m + 2` slots. -/
abbrev fQ (m : ℕ) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ :=
  F.fused.regularProjection () m

/-- **The regular projection commutes with every sort projection.** -/
theorem fusedRegular_sortProjection (m : ℕ) (w : Fin (m + 2) → σ) :
    F.fQ m * F.sortProjection w = F.sortProjection w * F.fQ m := by
  let A := physicalEqualityAlgebra (n := m) F.fR F.fR_square F.fR_braid
  have le : A ≤ Subalgebra.centralizer ℂ {F.sortProjection w} := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact (F.fTest_sortProjection m i j w).symm
  have mem := le (physicalDistinctTupleProjection (n := m) F.fR F.fR_square F.fR_braid
    F.fR_adjoint F.fR_fix F.fR_natural).property
  rw [Subalgebra.mem_centralizer_iff] at mem
  exact (mem _ rfl).symm

end CodeFamily

end SymPlGH.Evaluation.Frames
