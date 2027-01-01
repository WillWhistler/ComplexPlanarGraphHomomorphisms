module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts

/-!
# The corner projections absorb the projections of smaller groups

See Section 15.

The projection `ω(D)` of a class map is the average `classAverageOp` of the graded place permutations
over the group `classPerms` of permutations preserving the classes and even on each class. The
permutations preserving the letters act multiplicatively (`permOp_mul`); `classPerms` is a group
(`classEven_mul`, `classEven_inv`); so the average absorbs every member of the group on both sides
(`classAverageOp_mul_permOp`, `permOp_mul_classAverageOp`), and hence the average over any nonempty
subset of the group (`classAverageOp_mul_average`); in particular it is idempotent (`classAverageOp_idem`). The subset of permutations preserving two
consecutive intervals and even on the classes of each is such a subset: this is the interval
inequality in the fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **Graded place permutations preserving the letters are multiplicative.** -/
theorem permOp_mul (U : List (Fin V.pieces)) (σ τ : Perm (Fin U.length))
    (hσ : ∀ i, U.get (σ⁻¹ i) = U.get i) (hτ : ∀ i, U.get (τ⁻¹ i) = U.get i) :
    V.permOp U τ * V.permOp U σ = V.permOp U (τ * σ) := by
  have hτσ : ∀ i, U.get ((τ * σ)⁻¹ i) = U.get i := by
    intro i
    rw [_root_.mul_inv_rev, Perm.mul_apply, hσ, hτ]
  simp only [permOp, hσ, hτ, hτσ, implies_true, ↓reduceDIte]
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  exact permMat_mul V.spinFamily V.spinDeg U.get U.get U.get σ τ _ _

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

variable {V}

/-- Class-even permutations are closed under products. -/
theorem classEven_mul {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C) {σ τ : Perm (Fin n)}
    (hσ : ClassEven cls σ) (hτ : ClassEven cls τ) : ClassEven cls (σ * τ) := by
  obtain ⟨h1, s1⟩ := hσ
  obtain ⟨h2, s2⟩ := hτ
  refine ⟨fun i => (h1 (τ i)).trans (h2 i), fun c => ?_⟩
  have := congrArg₂ (· * ·) (s1 c) (s2 c)
  simp only [mul_one] at this
  rw [← this, ← Perm.sign_mul, Perm.subtypePerm_mul]

/-- Class-even permutations are closed under inverses. -/
theorem classEven_inv {n : ℕ} {C : Type} [DecidableEq C] (cls : Fin n → C) {σ : Perm (Fin n)}
    (hσ : ClassEven cls σ) : ClassEven cls σ⁻¹ := by
  obtain ⟨h1, s1⟩ := hσ
  refine ⟨fun i => by simpa using (h1 (σ⁻¹ i)).symm, fun c => ?_⟩
  rw [Perm.subtypePerm_inv, Perm.sign_inv]
  exact s1 c

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}
open VerificationData (ClassEven classEven_inv classEven_mul)

/-- A permutation lies in the class permutations exactly when it is class-even. -/
theorem mem_classPerms (U : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin U.length → C)
    (σ : Perm (Fin U.length)) : σ ∈ V.classPerms U cls ↔ ClassEven cls σ := by
  classical
  simp only [classPerms, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A member of the class group preserves the letters when the classes refine the letters. -/
theorem letters_of_classEven (U : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) : ∀ i, U.get (σ⁻¹ i) = U.get i := by
  intro i
  apply hcls
  simpa using (hσ.1 (σ⁻¹ i)).symm

/-- **The average absorbs a member of the group on the right.** -/
theorem classAverageOp_mul_permOp (U : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {h : Perm (Fin U.length)} (hh : h ∈ V.classPerms U cls) :
    V.classAverageOp U cls * V.permOp U h = V.classAverageOp U cls := by
  have hhE := (mem_classPerms U cls h).mp hh
  rw [classAverageOp, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  calc ∑ g ∈ V.classPerms U cls, V.permOp U g * V.permOp U h
      = ∑ g ∈ V.classPerms U cls, V.permOp U (g * h) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        exact V.permOp_mul U h g (letters_of_classEven U cls hcls hhE)
          (letters_of_classEven U cls hcls ((mem_classPerms U cls g).mp hg))
    _ = ∑ g ∈ V.classPerms U cls, V.permOp U g := by
        refine Finset.sum_nbij' (fun g => g * h) (fun g => g * h⁻¹) ?_ ?_ ?_ ?_ ?_
        · intro g hg
          exact (mem_classPerms U cls _).mpr (classEven_mul cls ((mem_classPerms U cls g).mp hg) hhE)
        · intro g hg
          exact (mem_classPerms U cls _).mpr
            (classEven_mul cls ((mem_classPerms U cls g).mp hg) (classEven_inv cls hhE))
        · intro g _
          simp
        · intro g _
          simp
        · intro g _
          rfl

/-- **The average absorbs a member of the group on the left.** -/
theorem permOp_mul_classAverageOp (U : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {h : Perm (Fin U.length)} (hh : h ∈ V.classPerms U cls) :
    V.permOp U h * V.classAverageOp U cls = V.classAverageOp U cls := by
  have hhE := (mem_classPerms U cls h).mp hh
  rw [classAverageOp, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  calc ∑ g ∈ V.classPerms U cls, V.permOp U h * V.permOp U g
      = ∑ g ∈ V.classPerms U cls, V.permOp U (h * g) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        exact V.permOp_mul U g h (letters_of_classEven U cls hcls ((mem_classPerms U cls g).mp hg))
          (letters_of_classEven U cls hcls hhE)
    _ = ∑ g ∈ V.classPerms U cls, V.permOp U g := by
        refine Finset.sum_nbij' (fun g => h * g) (fun g => h⁻¹ * g) ?_ ?_ ?_ ?_ ?_
        · intro g hg
          exact (mem_classPerms U cls _).mpr (classEven_mul cls hhE ((mem_classPerms U cls g).mp hg))
        · intro g hg
          exact (mem_classPerms U cls _).mpr
            (classEven_mul cls (classEven_inv cls hhE) ((mem_classPerms U cls g).mp hg))
        · intro g _
          simp
        · intro g _
          simp
        · intro g _
          rfl

/-- **Subgroup inclusion** (Section 15): the average over the class group absorbs the
average over any nonempty subset of it, on both sides. -/
theorem classAverageOp_mul_average (U : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (H : Finset (Perm (Fin U.length))) (hH : H ⊆ V.classPerms U cls) (hne : H.Nonempty) :
    V.classAverageOp U cls * ((H.card : ℂ)⁻¹ • ∑ h ∈ H, V.permOp U h) = V.classAverageOp U cls ∧
      ((H.card : ℂ)⁻¹ • ∑ h ∈ H, V.permOp U h) * V.classAverageOp U cls = V.classAverageOp U cls := by
  have hcard : (H.card : ℂ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  constructor
  · rw [Matrix.mul_smul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun h hh => classAverageOp_mul_permOp U cls hcls (hH hh)]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · rw [Matrix.smul_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun h hh => permOp_mul_classAverageOp U cls hcls (hH hh)]
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The identity is a class permutation. -/
theorem one_mem_classPerms (U : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) : (1 : Perm (Fin U.length)) ∈ V.classPerms U cls :=
  (mem_classPerms U cls 1).mpr ⟨fun _ => rfl, fun _ => by
    rw [Perm.subtypePerm_one]
    exact Perm.sign_one⟩

/-- **The corner projection is idempotent** in the fibre. -/
theorem classAverageOp_idem (U : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) :
    V.classAverageOp U cls * V.classAverageOp U cls = V.classAverageOp U cls :=
  (classAverageOp_mul_average U cls hcls (V.classPerms U cls) subset_rfl
    ⟨1, one_mem_classPerms U cls⟩).1

end VerShared

end SymPlGH.Evaluation.Odd.Record
