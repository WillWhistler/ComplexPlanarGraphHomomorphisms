module

public import SymPlGH.Algebra.SuperStar.StarBlocks

/-!
# The two types of a graded block (Section 17)

Lemma 15.17 (the graded-simple blocks of the vacuum in `ω`), Lemma 15.21 (graded-simple blocks are
of matrix type or queer type).

A block `z` (an even central projection, minimal among even central projections) is either
* of **matrix type**: `z` is minimal among all central projections, one ungraded block; or
* of **queer type**: `z = p + γ p` with `p`, `γ p` orthogonal minimal central projections, two
  ungraded blocks exchanged by the parity (`block_type`).

The ungraded centre has minimal projections `q_k` (`exists_centralProjections`); a central projection
below a minimal one is `0` or that one (`le_minimal`). For `p = q_k` below `z`, the join
`p + γ p - p γ p` is even, central, below `z` and nonzero, so it is `z`; `p γ p` is a central
projection below `p`, and it is `p` only if `p = γ p`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

variable (A) in
/-- An element is central. -/
def Central (t : Fin A.N → ℂ) : Prop := ∀ y, A.mul y t = A.mul t y

/-- The product of two central elements is central. -/
theorem central_mul {s t : Fin A.N → ℂ} (hs : A.Central s) (ht : A.Central t) :
    A.Central (A.mul s t) := fun y => by
  rw [← mul_assoc', hs y, mul_assoc', ht y, ← mul_assoc']

/-- The grading of a central element is central. -/
theorem central_γ {t : Fin A.N → ℂ} (ht : A.Central t) : A.Central (A.γ *ᵥ t) := fun y => by
  have := congrArg (A.γ *ᵥ ·) (ht (A.γ *ᵥ y))
  simp only [γ_mul, γ_γ] at this
  exact this

variable (A) in
/-- The left multiplications by the central elements, a commutative star subalgebra. -/
def centreMat : StarSubalgebra ℂ (Matrix (Fin A.N) (Fin A.N) ℂ) where
  carrier := {M | ∃ t, A.Central t ∧ M = A.leftMat t}
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨A.mul s t, central_mul hs ht, (leftMat_mul s t).symm⟩
  one_mem' := ⟨A.u, fun y => by rw [one_mul', mul_one'], leftMat_u.symm⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, fun y => by rw [mul_add, add_mul, hs, ht], (map_add A.leftMat s t).symm⟩
  zero_mem' := ⟨0, fun y => by rw [mul_zero, zero_mul], (map_zero _).symm⟩
  algebraMap_mem' c := ⟨c • A.u, fun y => by rw [mul_smul, smul_mul, one_mul', mul_one'], by
    rw [map_smul, leftMat_u, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨A.sstar t, fun y => ?_, by rw [leftMat_star]; rfl⟩
    rw [← sstar_sstar (A := A) y, ← sstar_mul, ← sstar_mul, ← ht]

/-- **The minimal central projections.** -/
theorem exists_centralProjections (A : FinSuperStarAlgebra) :
    ∃ (s : ℕ) (q : Fin s → Fin A.N → ℂ), (∀ k, A.Central (q k)) ∧
      (∀ k k', A.mul (q k) (q k') = if k = k' then q k else 0) ∧ (∀ k, q k ≠ 0) ∧
      ∀ t, A.Central t → ∃ c : Fin s → ℂ, t = ∑ k, c k • q k := by
  have comm : ∀ x ∈ A.centreMat, ∀ y ∈ A.centreMat, x * y = y * x := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← leftMat_mul, ← leftMat_mul, ht]
  obtain ⟨r, P, Pmem, -, Pmul, Pne, -, Pspan⟩ :=
    SymPlGH.Algebra.Super.exists_minimalProjections _ comm
  choose q hq hPq using Pmem
  refine ⟨r, q, hq, fun k k' => leftMat_injective ?_, fun k h => Pne k ?_, fun t ht => ?_⟩
  · rw [leftMat_mul, ← hPq, ← hPq, Pmul]
    split_ifs
    · exact hPq k
    · exact (map_zero _).symm
  · rw [hPq, h, map_zero]
  · obtain ⟨c, hc⟩ := Pspan (A.leftMat t) ⟨t, ht, rfl⟩
    refine ⟨c, leftMat_injective ?_⟩
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, hPq]

/-- **A central projection below a minimal central projection is `0` or that projection.** -/
theorem le_minimal {s : ℕ} {q : Fin s → Fin A.N → ℂ}
    (hmul : ∀ k k', A.mul (q k) (q k') = if k = k' then q k else 0) (hne : ∀ k, q k ≠ 0)
    (hspan : ∀ t, A.Central t → ∃ c : Fin s → ℂ, t = ∑ k, c k • q k) (k : Fin s)
    {e : Fin A.N → ℂ} (he : A.Central e) (hee : A.mul e e = e) (hle : A.mul e (q k) = e) :
    e = 0 ∨ e = q k := by
  obtain ⟨c, rfl⟩ := hspan e he
  have pq : A.mul (∑ j, c j • q j) (q k) = c k • q k := by
    rw [sum_mul, Finset.sum_eq_single k]
    · rw [smul_mul, hmul]; simp
    · intro j _ hj; rw [smul_mul, hmul]; simp [hj]
    · simp
  rw [pq] at hle
  rw [← hle] at hee ⊢
  rw [smul_mul, mul_smul, hmul] at hee
  simp only [↓reduceIte, smul_smul] at hee
  have h2 : (c k * c k - c k) • q k = 0 := by rw [sub_smul, hee, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have : c k * (c k - 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h4 | h4
    · left; rw [h4, zero_smul]
    · right; rw [sub_eq_zero.mp h4, one_smul]
  · exact absurd h3 (hne k)

/-- A central projection is minimal among central projections. -/
def MinimalCentral (A : FinSuperStarAlgebra) (p : Fin A.N → ℂ) : Prop :=
  ∀ e, A.Central e → A.mul e e = e → A.mul e p = e → e = 0 ∨ e = p

/-- The grading of an idempotent is idempotent. -/
theorem γ_idem {p : Fin A.N → ℂ} (h : A.mul p p = p) : A.mul (A.γ *ᵥ p) (A.γ *ᵥ p) = A.γ *ᵥ p := by
  rw [← γ_mul, h]

/-- **The two types of a block** (Section 15 and Lemma 15.21). A projection `z`, even, central, nonzero and
minimal among even central projections, is either minimal among all central projections (matrix
type), or the sum of two orthogonal minimal central projections exchanged by the parity (queer type). -/
theorem block_type {z : Fin A.N → ℂ} (hz : A.EvenCentral z) (hzz : A.mul z z = z) (hz0 : z ≠ 0)
    (hmin : ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e z = e → e = 0 ∨ e = z) :
    A.MinimalCentral z ∨
      ∃ p, A.Central p ∧ A.mul p p = p ∧ A.γ *ᵥ p ≠ p ∧ A.mul p (A.γ *ᵥ p) = 0 ∧
        p + A.γ *ᵥ p = z ∧ A.MinimalCentral p ∧ A.MinimalCentral (A.γ *ᵥ p) := by
  obtain ⟨s, q, hq, hmul, hne, hspan⟩ := exists_centralProjections A
  have qidem : ∀ k, A.mul (q k) (q k) = q k := fun k => by rw [hmul]; simp
  have qmin : ∀ k, A.MinimalCentral (q k) := fun k e he hee hle =>
    le_minimal hmul hne hspan k he hee hle
  -- a minimal central projection below `z`
  obtain ⟨c, hc⟩ := hspan z hz.2
  have zq : ∀ k, A.mul z (q k) = c k • q k := fun k => by
    rw [hc, sum_mul, Finset.sum_eq_single k]
    · rw [smul_mul, hmul]; simp
    · intro j _ hj; rw [smul_mul, hmul]; simp [hj]
    · simp
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (by rw [hc]; simp [h])
  set p := q k with hpdef
  have hpz : A.mul p z = p := by
    have hcen : A.Central (A.mul z p) := central_mul hz.2 (hq k)
    have hidem : A.mul (A.mul z p) (A.mul z p) = A.mul z p :=
      calc A.mul (A.mul z p) (A.mul z p) = A.mul z (A.mul p (A.mul z p)) := mul_assoc' _ _ _
        _ = A.mul z (A.mul p (A.mul p z)) := by rw [hz.2 p]
        _ = A.mul z (A.mul (A.mul p p) z) := by rw [mul_assoc']
        _ = A.mul z (A.mul z p) := by rw [qidem k, hz.2 p]
        _ = A.mul (A.mul z z) p := (mul_assoc' _ _ _).symm
        _ = A.mul z p := by rw [hzz]
    have hle : A.mul (A.mul z p) p = A.mul z p := by rw [mul_assoc', qidem]
    rcases qmin k _ hcen hidem hle with h | h
    · exfalso; rw [zq, smul_eq_zero] at h
      exact h.elim hk (hne k)
    · rw [hz.2 p]; exact h
  have pc : A.Central p := hq k
  have pp : A.mul p p = p := qidem k
  have gc : A.Central (A.γ *ᵥ p) := central_γ pc
  have gg : A.mul (A.γ *ᵥ p) (A.γ *ᵥ p) = A.γ *ᵥ p := γ_idem pp
  have gz : A.mul (A.γ *ᵥ p) z = A.γ *ᵥ p := by
    have := congrArg (A.γ *ᵥ ·) hpz
    simp only [γ_mul, hz.1] at this
    exact this
  -- `p γ p` is a central projection below `p`
  have pgc : A.Central (A.mul p (A.γ *ᵥ p)) := central_mul pc gc
  have pgidem : A.mul (A.mul p (A.γ *ᵥ p)) (A.mul p (A.γ *ᵥ p)) = A.mul p (A.γ *ᵥ p) :=
    calc A.mul (A.mul p (A.γ *ᵥ p)) (A.mul p (A.γ *ᵥ p))
        = A.mul p (A.mul (A.γ *ᵥ p) (A.mul p (A.γ *ᵥ p))) := mul_assoc' _ _ _
      _ = A.mul p (A.mul (A.γ *ᵥ p) (A.mul (A.γ *ᵥ p) p)) := by rw [gc p]
      _ = A.mul p (A.mul (A.mul (A.γ *ᵥ p) (A.γ *ᵥ p)) p) := by rw [mul_assoc']
      _ = A.mul p (A.mul p (A.γ *ᵥ p)) := by rw [gg, gc p]
      _ = A.mul (A.mul p p) (A.γ *ᵥ p) := (mul_assoc' _ _ _).symm
      _ = A.mul p (A.γ *ᵥ p) := by rw [pp]
  have pgle : A.mul (A.mul p (A.γ *ᵥ p)) p = A.mul p (A.γ *ᵥ p) :=
    calc A.mul (A.mul p (A.γ *ᵥ p)) p = A.mul p (A.mul (A.γ *ᵥ p) p) := mul_assoc' _ _ _
      _ = A.mul p (A.mul p (A.γ *ᵥ p)) := by rw [gc p]
      _ = A.mul (A.mul p p) (A.γ *ᵥ p) := (mul_assoc' _ _ _).symm
      _ = A.mul p (A.γ *ᵥ p) := by rw [pp]
  rcases qmin k _ pgc pgidem pgle with h0 | hp
  · -- queer type
    have e_even : A.EvenCentral (p + A.γ *ᵥ p) :=
      ⟨by rw [mulVec_add, γ_γ, add_comm], fun y => by rw [mul_add, add_mul, pc, gc]⟩
    have gp0 : A.mul (A.γ *ᵥ p) p = 0 := by rw [pc (A.γ *ᵥ p), h0]
    have e_idem : A.mul (p + A.γ *ᵥ p) (p + A.γ *ᵥ p) = p + A.γ *ᵥ p := by
      rw [mul_add, add_mul, add_mul, pp, gg, h0, gp0, add_zero, zero_add]
    have e_le : A.mul (p + A.γ *ᵥ p) z = p + A.γ *ᵥ p := by rw [add_mul, hpz, gz]
    have e_ne : p + A.γ *ᵥ p ≠ 0 := fun h => by
      have := congrArg (fun w => A.mul w p) h
      simp only [add_mul, pp, gp0, add_zero, zero_mul] at this
      exact hne k this
    have ez : p + A.γ *ᵥ p = z := (hmin _ e_even e_idem e_le).resolve_left e_ne
    have gne : A.γ *ᵥ p ≠ p := fun h => by
      rw [h, pp] at h0
      exact hne k h0
    refine Or.inr ⟨p, pc, pp, gne, h0, ez, qmin k, fun e he hee hle => ?_⟩
    have hγe := qmin k (A.γ *ᵥ e) (central_γ he) (γ_idem hee) (by
      have := congrArg (A.γ *ᵥ ·) hle
      simp only [γ_mul, γ_γ] at this
      exact this)
    rcases hγe with h | h
    · left
      have := congrArg (A.γ *ᵥ ·) h
      simpa only [γ_γ, mulVec_zero] using this
    · right
      have := congrArg (A.γ *ᵥ ·) h
      simpa only [γ_γ] using this
  · -- matrix type
    have hg : A.γ *ᵥ p = p := by
      have h1 : A.mul (A.γ *ᵥ p) p = A.γ *ᵥ p := by
        have := congrArg (A.γ *ᵥ ·) hp
        simp only [γ_mul, γ_γ] at this
        exact this
      rw [← h1, pc (A.γ *ᵥ p), hp]
    have pz : p = z := (hmin p ⟨hg, pc⟩ pp hpz).resolve_left (hne k)
    left
    rw [← pz]
    exact qmin k

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
