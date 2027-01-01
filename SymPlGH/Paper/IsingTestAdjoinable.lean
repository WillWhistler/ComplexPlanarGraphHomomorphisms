module

public import SymPlGH.Hardness.Ordinary.Chart.Endpoint
public import SymPlGH.Hardness.Ordinary.Chart.ChartLattice

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Ising test for insertable matrices

At a sheet that is not hard, a real adjoinable class matrix `X` (a positive
multiple of the complex reading of an adjoinable class matrix,
`RealAdjoinable`) that is nonnegative and positive semidefinite, with a
constant diagonal `c > 0`, is a nonnegative endpoint (`NonnegEndpoint`):
uniform row classes of size `t`, support components of size `t · 2^e`, and
on each component a strict Ising cube `X a b = c ∏_k (1 or ρ_k)` with
`ρ ∈ (0, 1)^e` (`nonnegEndpoint_of_realAdjoinable`). The hypothesis on the
diagonal may be weakened to "no zero row"
(`nonnegEndpoint_of_realAdjoinable_fullRow`): the diagonal of an adjoinable
matrix is an adjoinable unary, constant on its support by the unary test
(`realAdjoinable_diag_eq`), and a positive semidefinite matrix with a zero
diagonal entry has a zero row.

This is `nonnegEndpoint_of_classActual` with the class actual hypothesis
replaced by adjoinability. The two inputs of the moment argument
(`nonnegEndpoint_of_moments`) are:

* the planar nonnegative theorem for real adjoinable matrices
  (`nonnegativeClass_of_realAdjoinable`);
* equal even row moments: `∑_j X(a, j)^{2k}` is the diagonal of
  `X^{∘k} (X^{∘k})ᵀ`, adjoinable by parallel and series composition and
  positive, hence constant by the unary test (`realAdjoinable_rowMoments_eq`).

The further conclusions: the indicators of the row classes and of the
support components are adjoinable (`isingTest_indicators`), and a vector is
in the kernel exactly when its sums over the row classes vanish
(`nonnegEndpoint_mulVec_eq_zero_iff`).
-/

noncomputable section

namespace SymPlGH.Paper.IsingTest

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix

section Kernel

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}

omit [Fintype n] [DecidableEq n] in
/-- Two indices have equal rows exactly when they have the same image in the
positive definite quotient. -/
theorem quotient_row_eq_iff {B : Type} [Fintype B] {Q : Matrix B B ℝ} {part : n → B}
    (onto : Function.Surjective part) (hQ : Q.PosDef) (hX : X = Q.submatrix part part)
    (a b : n) : X a = X b ↔ part a = part b := by
  classical
  constructor
  · intro h
    have hrow : Q (part a) = Q (part b) := by
      funext β
      obtain ⟨c, rfl⟩ := onto β
      have := congrFun h c
      rwa [hX] at this
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := congrFun (congrFun hQ.isHermitian j) i
      simpa [Matrix.conjTranspose_apply] using this
    have hcol : ∀ i, Q *ᵥ Pi.single i 1 = Q i := by
      intro i
      funext j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, hsym j i]
    have := hQ.mulVec_injective (by rw [hcol, hcol, hrow] :
      Q *ᵥ Pi.single (part a) (1 : ℝ) = Q *ᵥ Pi.single (part b) 1)
    have h1 := congrFun this (part a)
    by_contra hne
    simp [hne] at h1
  · intro h
    rw [hX]
    funext c
    simp [h]

open Classical in
/-- **The kernel of a nonnegative endpoint**: a vector lies in the kernel
exactly when its sum over every class of equal rows vanishes. -/
theorem nonnegEndpoint_mulVec_eq_zero_iff (E : NonnegEndpoint X) (v : n → ℝ) :
    X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0 := by
  classical
  obtain ⟨B, _, Q, part, onto, hQ, hXQ⟩ := E.quotient
  let w : B → ℝ := fun β => ∑ b ∈ Finset.univ.filter (fun b => part b = β), v b
  have hsum : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = w (part a) := by
    intro a
    refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
    exact quotient_row_eq_iff onto hQ hXQ b a
  have hXv : ∀ a, (X *ᵥ v) a = (Q *ᵥ w) (part a) := by
    intro a
    simp only [Matrix.mulVec, dotProduct, w, Finset.mul_sum]
    rw [hXQ]
    simp only [Matrix.submatrix_apply]
    rw [← Finset.sum_fiberwise Finset.univ part (fun b => Q (part a) (part b) * v b)]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b hb => ?_
    rw [(Finset.mem_filter.mp hb).2]
  have hQw : Q *ᵥ w = 0 ↔ w = 0 := by
    constructor
    · intro h
      exact hQ.mulVec_injective (by rw [h, Matrix.mulVec_zero])
    · intro h; rw [h, Matrix.mulVec_zero]
  simp only [hsum]
  constructor
  · intro h a
    have hz : Q *ᵥ w = 0 := by
      funext β
      obtain ⟨c, rfl⟩ := onto β
      rw [← hXv, h]; rfl
    rw [hQw.mp hz]; rfl
  · intro h
    have hw : w = 0 := by
      funext β
      obtain ⟨c, rfl⟩ := onto β
      exact h c
    funext a
    rw [hXv, hQw.mpr hw]; rfl

end Kernel

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The unary test on the diagonal of an adjoinable matrix**: the nonzero
diagonal entries of a real adjoinable class matrix with nonnegative diagonal
are one number. -/
theorem realAdjoinable_diag_eq (nh : ¬ IsTuringHard P) {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : RealAdjoinable L M) (nn : ∀ a, 0 ≤ M a a) {a b : Fin L.order} (ha : M a a ≠ 0)
    (hb : M b b ≠ 0) : M a a = M b b := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  obtain ⟨Pal, ext, carries⟩ :=
    ClassAdjoinable.exists_palette L hR (initialPalette P) (initialPalette_carries_edge P)
  have hedge : Pal.Carries (edgeQbar P) := ext _ (initialPalette_carries_edge P)
  have := Pal.diag_eq hedge carries (fun e => s * M e e) (fun e => read e e)
    (fun e => mul_nonneg hs.le (nn e)) nh (mul_ne_zero hs.ne' ha) (mul_ne_zero hs.ne' hb)
  exact mul_left_cancel₀ hs.ne' this

/-- Positive Hadamard powers of an adjoinable matrix are adjoinable. -/
theorem realAdjoinable_hadamardPow {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hM : RealAdjoinable L M) (k : ℕ) (hk : 0 < k) :
    RealAdjoinable L (fun a b => M a b ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa only [pow_one] using hM
  | succ k _ ih => simpa only [pow_succ] using ih.had hM

/-- **Equal even row moments**: for a real adjoinable class matrix with
positive diagonal at a sheet that is not hard, the sums
`∑_j (X(a, j)²)^k`, `k > 0`, do not depend on the row `a`. -/
theorem realAdjoinable_rowMoments_eq (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (hpos : ∀ a, 0 < X a a) (k : ℕ) (hk : 0 < k) (a b : Fin L.order) :
    ∑ j, (X a j ^ 2) ^ k = ∑ j, (X b j ^ 2) ^ k := by
  let Y : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => X a b ^ k
  have hY : RealAdjoinable L Y := realAdjoinable_hadamardPow hX k hk
  have hW : RealAdjoinable L (Y * Y.transpose) := hY.mul hY.transpose
  have hdiag : ∀ e, (Y * Y.transpose) e e = ∑ j, (X e j ^ 2) ^ k := by
    intro e
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    change X e j ^ k * X e j ^ k = _
    ring
  have hposW : ∀ e, 0 < ∑ j, (X e j ^ 2) ^ k := fun e =>
    lt_of_lt_of_le (pow_pos (pow_pos (hpos e) 2) k)
      (Finset.single_le_sum (f := fun j => (X e j ^ 2) ^ k) (fun j _ => by positivity)
        (Finset.mem_univ e))
  have := realAdjoinable_diag_eq nh hW (fun e => by rw [hdiag]; exact (hposW e).le)
    (by rw [hdiag]; exact (hposW a).ne') (by rw [hdiag]; exact (hposW b).ne')
  rwa [hdiag, hdiag] at this

/-- **The Ising test at a constant diagonal**: at a sheet that is not hard,
a real adjoinable class matrix with nonnegative entries that is positive
semidefinite and has a constant diagonal `c > 0` is a nonnegative endpoint:
uniform row classes and support components, a strict Ising cube with
couplings in `(0, 1)` on every component, rank and ratio. -/
theorem nonnegEndpoint_of_realAdjoinable (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) {c : ℝ} (c_pos : 0 < c)
    (diag : ∀ a, X a a = c) : Nonempty (NonnegEndpoint X) := by
  have : Nonempty (Fin L.order) := ⟨⟨0, L.order_pos⟩⟩
  refine nonnegEndpoint_of_moments X nn psd c_pos diag
    (nonnegativeClass_of_realAdjoinable nh hX (fun a b => (psd_symm psd a b).symm) nn) ?_
  intro a b k hk
  exact realAdjoinable_rowMoments_eq nh hX (fun e => by rw [diag]; exact c_pos) k hk a b

/-- **The Ising test with no zero row**: at a sheet that is not hard, a real
adjoinable class matrix with nonnegative entries that is positive
semidefinite and has no zero row has a constant positive diagonal and is a
nonnegative endpoint. -/
theorem nonnegEndpoint_of_realAdjoinable_fullRow (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) :
    Nonempty (NonnegEndpoint X) := by
  have hpos : ∀ a, 0 < X a a := by
    intro a
    refine lt_of_le_of_ne (nn a a) (Ne.symm fun h0 => ?_)
    obtain ⟨b, hb⟩ := full a
    exact hb (psd_eq_zero_of_diag psd h0 b)
  let a0 : Fin L.order := ⟨0, L.order_pos⟩
  exact nonnegEndpoint_of_realAdjoinable nh hX nn psd (hpos a0) fun a =>
    realAdjoinable_diag_eq nh hX (fun e => nn e e) (hpos a).ne' (hpos a0).ne'

/-- **The indicators of the Ising test**: for an adjoinable matrix with a
nonnegative endpoint, the indicators of its classes of equal rows and of its
support components are adjoinable. -/
theorem isingTest_indicators {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (E : NonnegEndpoint X) :
    RealAdjoinable L (setoidIndicator L (Setoid.ker fun a => X a)) ∧
      RealAdjoinable L (setoidIndicator L E.supp) :=
  ⟨realAdjoinable_indicator_of_twin hX E _ fun _ _ => Iff.rfl,
    realAdjoinable_indicator_of_supp hX E.supp E.supp_iff⟩

open Classical in
/-- **The Ising test for insertable matrices, all conclusions**: at a sheet
that is not hard, a real adjoinable class matrix with nonnegative entries
that is positive semidefinite and has no zero row is a nonnegative endpoint
whose row-class and component indicators are adjoinable and whose kernel is
the set of vectors with zero sum over every class of equal rows. -/
theorem isingTest_realAdjoinable (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (nn : ∀ a b, 0 ≤ X a b) (psd : X.PosSemidef) (full : FullRow X) :
    ∃ E : NonnegEndpoint X,
      RealAdjoinable L (setoidIndicator L (Setoid.ker fun a => X a)) ∧
      RealAdjoinable L (setoidIndicator L E.supp) ∧
      ∀ v : Fin L.order → ℝ,
        X *ᵥ v = 0 ↔ ∀ a, ∑ b ∈ Finset.univ.filter (fun b => X b = X a), v b = 0 := by
  obtain ⟨E⟩ := nonnegEndpoint_of_realAdjoinable_fullRow nh hX nn psd full
  exact ⟨E, (isingTest_indicators hX E).1, (isingTest_indicators hX E).2,
    nonnegEndpoint_mulVec_eq_zero_iff E⟩

end SymPlGH.Paper.IsingTest
