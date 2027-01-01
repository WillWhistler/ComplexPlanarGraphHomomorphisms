module

public import SymPlGH.Hardness.Ordinary.Chart.Secondary
public import SymPlGH.Hardness.Ordinary.Chart.Relations

/-!
# The meet of the support and its dual

See Lemma 32.8: `X := F ∩ D(F)` is
saturated, contains `E`, and lies in `D(X) = D(F) ∨ F`. The binary
`N ∘ 1_{D(F)}` equals `N` on each class of `X`, strictly positive there,
of rank `|X| / |E|`; its principal blocks
on the classes of `X` are scalar projections, so `X = E`. Applying `D`
gives `F ∩ D(F) = E` and `F ∨ D(F) = D(E)`.

* `twins_of_block_sq` (matrix lemma): for a nonnegative endpoint `N` and a
  union `K` of twin classes on which `Σ_{w ∈ K} N(y, w) N(w, y') = s N(y, y')`,
  any two colours of `K` with a nonzero entry are twins. The blocks of `N`
  are blow-ups of principal submatrices of its positive definite twin
  quotient, which are invertible.
* `meet_eq_twin_of_endpoints`: `F ⊓ D(F) = E` from the scalar-projection
  property of the blocks of `N ∘ 1_{D(F)}` on the classes of `F ⊓ D(F)`.
* `sup_eq_dual_of_meet`: `F ⊔ D(F) = D(E)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

/-- **Scalar-projection blocks of an endpoint are twin blocks.** -/
theorem twins_of_block_sq {N : Matrix C C ℝ} (E : NonnegEndpoint N) (K : Finset C)
    (hK : ∀ y ∈ K, ∀ w, N y = N w → w ∈ K) (s : ℝ)
    (hsq : ∀ y ∈ K, ∀ y' ∈ K, ∑ w ∈ K, N y w * N w y' = s * N y y') :
    ∀ y ∈ K, ∀ y' ∈ K, N y y' ≠ 0 → N y = N y' := by
  classical
  obtain ⟨B, hB, hBd, Q, part, hsurj, hQ, hN, hfib⟩ := NonnegEndpoint.exists_quotient_fibres E
  let BK : Finset B := K.image part
  have hKfib : ∀ w, part w ∈ BK ↔ w ∈ K := by
    intro w
    constructor
    · intro h
      obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp h
      exact hK y hy w ((hfib y w).mp hyw)
    · intro h; exact Finset.mem_image_of_mem part h
  have hfibre_card : ∀ β, (Finset.univ.filter fun w => part w = β).card = E.t := by
    intro β
    obtain ⟨w0, rfl⟩ := hsurj β
    rw [← E.twin_width w0, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfib w w0]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  -- `t Q_K² = s Q_K` on `BK`
  have hsqQ : ∀ y ∈ K, ∀ y' ∈ K,
      (E.t : ℝ) * ∑ β ∈ BK, Q (part y) β * Q β (part y') = s * Q (part y) (part y') := by
    intro y hy y' hy'
    have e := hsq y hy y' hy'
    rw [hN] at e
    simp only [Matrix.submatrix_apply] at e
    rw [← e, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := part) (t := BK)
      (fun w hw => (hKfib w).mpr hw)]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hset : (K.filter fun w => part w = β) = Finset.univ.filter fun w => part w = β := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(hKfib w).mp (h ▸ hβ), h⟩
    have : ∀ w ∈ K.filter (fun w => part w = β),
        Q (part y) (part w) * Q (part w) (part y') = Q (part y) β * Q β (part y') := by
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hset, hfibre_card, nsmul_eq_mul]
  -- the principal block on `BK` is positive definite, hence invertible
  let QK : Matrix BK BK ℝ := Q.submatrix Subtype.val Subtype.val
  have hQK : QK.PosDef := hQ.submatrix Subtype.val_injective
  have hQK2 : (E.t : ℝ) • (QK * QK) = s • QK := by
    ext β γ
    obtain ⟨y, hy, hyβ⟩ := Finset.mem_image.mp β.2
    obtain ⟨y', hy', hyγ⟩ := Finset.mem_image.mp γ.2
    have := hsqQ y hy y' hy'
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, QK, Matrix.submatrix_apply]
    rw [← hyβ, ← hyγ, ← this]
    congr 1
    exact Finset.sum_coe_sort BK (fun δ => Q (part y) δ * Q δ (part y'))
  have hunit : IsUnit QK := hQK.isUnit
  have hQ1 : (E.t : ℝ) • QK = s • (1 : Matrix BK BK ℝ) := by
    have hdet : IsUnit QK.det := (Matrix.isUnit_iff_isUnit_det QK).mp hunit
    have h1 : QK * ((E.t : ℝ) • QK) = QK * (s • 1) := by
      rw [Matrix.mul_smul, hQK2, Matrix.mul_smul, Matrix.mul_one]
    have h2 := congrArg (fun M => QK⁻¹ * M) h1
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul QK hdet, Matrix.one_mul] using h2
  intro y hy y' hy' hne
  by_contra hnt
  have hpart : part y ≠ part y' := fun h => hnt ((hfib y y').mp h)
  let β : BK := ⟨part y, Finset.mem_image_of_mem part hy⟩
  let γ : BK := ⟨part y', Finset.mem_image_of_mem part hy'⟩
  have hβγ : β ≠ γ := fun h => hpart (congrArg Subtype.val h)
  have := congrFun (congrFun hQ1 β) γ
  simp only [Matrix.smul_apply, Matrix.one_apply, hβγ, ↓reduceIte, smul_eq_mul, mul_zero, QK,
    Matrix.submatrix_apply] at this
  have ht : (E.t : ℝ) ≠ 0 := by exact_mod_cast E.t_pos.ne'
  apply hne
  rw [hN]
  exact (mul_eq_zero.mp this).resolve_left ht

variable (H : Matrix C C ℂ) (hadamard : H.IsHadamard)

/-- **(Lemma 32.8)**, the meet: if the blocks of `N ∘ 1_{D(F)}` on the classes
of `F ⊓ D(F)` are scalar projections, then `F ⊓ D(F) = E`. -/
theorem meet_eq_twin_of_endpoints {N : Matrix C C ℝ}
    (S : SelectedSaturation H hadamard N)
    (hle : twinSetoid N ≤ hadamardColumnDual H hadamard S.endN.supp)
    (nested : ∀ y₀, ∃ s : ℝ, ∀ y y',
      (S.endN.supp ⊓ hadamardColumnDual H hadamard S.endN.supp).r y₀ y →
      (S.endN.supp ⊓ hadamardColumnDual H hadamard S.endN.supp).r y₀ y' →
        ((N ⊙ Chart.indicator (hadamardColumnDual H hadamard S.endN.supp)) *
          (N ⊙ Chart.indicator (hadamardColumnDual H hadamard S.endN.supp))) y y' =
          s * (N ⊙ Chart.indicator (hadamardColumnDual H hadamard S.endN.supp)) y y') :
    S.endN.supp ⊓ hadamardColumnDual H hadamard S.endN.supp = twinSetoid N := by
  classical
  set F := S.endN.supp
  set DF := hadamardColumnDual H hadamard F
  set X := F ⊓ DF
  have hEF : twinSetoid N ≤ F := by
    intro a b hab
    have hab' : N a = N b := hab
    rw [← S.endN.supp_iff, congrFun hab' b, S.endN.diag]
    exact S.endN.c_pos.ne'
  refine le_antisymm ?_ (le_inf hEF hle)
  intro y₀ y hy
  obtain ⟨s, hs⟩ := nested y₀
  let K : Finset C := Finset.univ.filter fun w => X.r y₀ w
  have memK : ∀ w, w ∈ K ↔ X.r y₀ w := fun w => by simp [K]
  have hTK : ∀ a ∈ K, ∀ w, (N ⊙ Chart.indicator DF) a w = if w ∈ K then N a w else 0 := by
    intro a ha w
    simp only [Matrix.hadamard_apply, Chart.indicator]
    have ha' := (memK a).mp ha
    by_cases hw : w ∈ K
    · have haw : X.r a w := X.trans (X.symm ha') ((memK w).mp hw)
      have : DF.r a w := haw.2
      simp [hw, this]
    · simp only [hw, ↓reduceIte]
      by_cases hDF : DF.r a w
      · have hF : ¬ F.r a w := fun hF => hw ((memK w).mpr (X.trans ha' ⟨hF, hDF⟩))
        rw [← S.endN.supp_iff] at hF
        push Not at hF
        simp [hF]
      · simp [hDF]
  have hKclosed : ∀ a ∈ K, ∀ w, N a = N w → w ∈ K := by
    intro a ha w haw
    exact (memK w).mpr (X.trans ((memK a).mp ha) ⟨hEF haw, hle haw⟩)
  have hsq : ∀ a ∈ K, ∀ a' ∈ K, ∑ w ∈ K, N a w * N w a' = s * N a a' := by
    intro a ha a' ha'
    have e := hs a a' ((memK a).mp ha) ((memK a').mp ha')
    have hterm : ∀ j, (N ⊙ Chart.indicator DF) a j * (N ⊙ Chart.indicator DF) j a' =
        if j ∈ K then N a j * N j a' else 0 := by
      intro j
      rw [hTK a ha j]
      by_cases hj : j ∈ K
      · simp only [hj, ↓reduceIte, hTK j hj a', ha']
      · simp only [hj, ↓reduceIte, zero_mul]
    rw [Matrix.mul_apply, Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_filter,
      hTK a ha a'] at e
    simp only [ha', ↓reduceIte] at e
    rw [show (Finset.univ.filter fun j => j ∈ K) = K by ext; simp] at e
    exact e
  have hy0 : y₀ ∈ K := (memK y₀).mpr (X.refl y₀)
  have hyK : y ∈ K := (memK y).mpr hy
  have hne : N y₀ y ≠ 0 := (S.endN.supp_iff y₀ y).mpr hy.1
  exact twins_of_block_sq S.endN K hKclosed s hsq y₀ hy0 y hyK hne

/-- **(Lemma 32.8)**, the join: from `F ⊓ D(F) = E` and the saturation of
`F` and `D(F)` with their lattice widths, `F ⊔ D(F) = D(E)`. -/
theorem sup_eq_dual_of_meet [Nonempty C] (symmetric : ∀ a b, H a b = H b a)
    {N : Matrix C C ℝ} (S : SelectedSaturation H hadamard N)
    (hmeet : S.endN.supp ⊓ hadamardColumnDual H hadamard S.endN.supp = twinSetoid N)
    (latF : LatticeWidths S.endN.supp (hadamardColumnDual H hadamard S.endN.supp))
    (latD : LatticeWidths (hadamardColumnDual H hadamard S.endN.supp)
      (hadamardColumnDual H hadamard (hadamardColumnDual H hadamard S.endN.supp))) :
    S.endN.supp ⊔ hadamardColumnDual H hadamard S.endN.supp =
      hadamardColumnDual H hadamard (twinSetoid N) := by
  have hsizes : (S.endN.t * 2 ^ S.endN.e) * S.endD.t = Fintype.card C := by
    rw [mul_comm]; exact S.sizes
  have satDF := isSaturated_dual H hadamard symmetric (by have := S.endN.t_pos; positivity)
    S.supp_sat hsizes
  obtain ⟨h, -, -⟩ := dual_inf_of_saturated H hadamard S.supp_sat satDF latF latD
  rw [hmeet, S.dual_supp] at h
  rw [h, sup_comm]

end SymPlGH.Hardness.Ordinary
