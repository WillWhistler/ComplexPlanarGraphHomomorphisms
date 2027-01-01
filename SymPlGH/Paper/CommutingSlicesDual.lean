module

public import SymPlGH.Paper.SliceAverageConverse
public import SymPlGH.Paper.DualEulerian
public import SymPlGH.Hardness.Ordinary.Normalize

/-!
# Commuting slices at an arbitrary diagonal, and the dual in every choice

* `bTwo_eq_one_of_slices_commute_any`: **the converse of Lemma 33.1** for a symmetric Hadamard
  matrix with an arbitrary diagonal: if its slices commute, every entry of `Y₂` is `1`. The
  matrix `γ_a γ_b U(a, b)` with `γ_a² = conj U(a, a)` has unit diagonal, the same slices and the
  same `Y₂` (Lemma 33.3).
* `bTwo_eq_one_iff_slices_commute_any`: with Lemma 33.1 the two conditions are equivalent at
  every diagonal.
* `slices_commute_of_notHard_any`: **Theorem 33.4, first assertion, in every choice of
  `(H, θ)`**: at every ordinary lift of a presentation that is not hard, whatever the diagonal
  of its core, the slices of the core commute.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.DualAnyChoice

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel SymPlGH.Assembly
open SymPlGH.GHStatement
open scoped Matrix BigOperators ComplexConjugate

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

theorem unit_of_mem_unitary {z : ℂ} (hz : z ∈ unitary ℂ) : star z * z = 1 :=
  (Unitary.mem_iff.mp hz).1

theorem mem_unitary_of {z : ℂ} (hz : star z * z = 1) : z ∈ unitary ℂ :=
  Unitary.mem_iff.mpr ⟨hz, by rw [mul_comm]; exact hz⟩

/-- A gauge by unimodular numbers keeps a matrix Hadamard. -/
theorem isHadamard_gauge (hH : H.IsHadamard) {g : ι → ℂ} (hg : ∀ a, star (g a) * g a = 1) :
    (Channel.gauge 1 g H).IsHadamard := by
  have hg' : ∀ a, g a * star (g a) = 1 := fun a => by rw [mul_comm]; exact hg a
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · apply mem_unitary_of
    have hij := unit_of_mem_unitary (hH.apply_mem i j)
    simp only [Channel.gauge, Matrix.of_apply, one_mul, star_mul']
    linear_combination (star (H i j) * H i j * star (g i) * g i) * hg j +
      (star (H i j) * H i j) * hg i + hij
  · ext i j
    have h := congrFun (congrFun hH.mul_conjTranspose i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Channel.gauge, Matrix.of_apply, one_mul, star_mul'] at h ⊢
    have e : ∀ b, g i * H i b * g b * (star (g j) * star (H j b) * star (g b)) =
        (g i * star (g j)) * (H i b * star (H j b)) := fun b => by
      linear_combination (g i * star (g j) * (H i b * star (H j b))) * hg' b
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, h]
    split_ifs with hij
    · subst hij; rw [hg' i]; ring
    · ring
  · ext i j
    have h := congrFun (congrFun hH.conjTranspose_mul i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Channel.gauge, Matrix.of_apply, one_mul, star_mul'] at h ⊢
    have e : ∀ b, star (g b) * star (H b i) * star (g i) * (g b * H b j * g j) =
        (star (g i) * g j) * (star (H b i) * H b j) := fun b => by
      linear_combination (star (g i) * g j * (star (H b i) * H b j)) * hg b
    rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, h]
    split_ifs with hij
    · subst hij; rw [hg i]; ring
    · ring

/-- A unimodular square root of the conjugate of each diagonal entry. -/
theorem exists_diag_root (hH : H.IsHadamard) :
    ∃ g : ι → ℂ, (∀ a, star (g a) * g a = 1) ∧ ∀ a, g a * g a * H a a = 1 := by
  have root : ∀ a, ∃ s : ℂ, s ^ 2 = star (H a a) := fun a =>
    IsAlgClosed.exists_pow_nat_eq (star (H a a)) (n := 2) (by norm_num)
  choose g hg using root
  have hd : ∀ a, star (H a a) * H a a = 1 := fun a => unit_of_mem_unitary (hH.apply_mem a a)
  refine ⟨g, fun a => ?_, fun a => by rw [← sq, hg a]; exact hd a⟩
  -- `|g a|⁴ = |H a a|² = 1`
  have h4 : (star (g a) * g a) ^ 2 = 1 := by
    have : (star (g a) * g a) ^ 2 = star (g a ^ 2) * g a ^ 2 := by
      rw [star_pow]; ring
    rw [this, hg a, star_star, mul_comm]; exact hd a
  have hreal : star (g a) * g a = ((Complex.normSq (g a) : ℝ) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (g a)
  rw [hreal] at h4 ⊢
  have hr : (Complex.normSq (g a)) ^ 2 = 1 := by exact_mod_cast h4
  have hnn := Complex.normSq_nonneg (g a)
  have : Complex.normSq (g a) = 1 := by nlinarith
  rw [this]; simp

/-- **The converse of Lemma 33.1, at an arbitrary diagonal.** For a symmetric complex Hadamard
matrix whose diagonal is arbitrary, if its slices commute then every entry of `Y₂` is `1`. -/
theorem bTwo_eq_one_of_slices_commute_any (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i)
    (h : ∀ c d, Commute (slice H c) (slice H d)) (a b : ι) : bTwo H a b = 1 := by
  obtain ⟨g, hg, hroot⟩ := exists_diag_root hH
  have hk : star (1 : ℂ) * 1 = 1 := by simp
  have hH' := isHadamard_gauge hH hg
  have hsym' : ∀ i j, Channel.gauge 1 g H i j = Channel.gauge 1 g H j i := by
    intro i j; simp only [Channel.gauge, Matrix.of_apply, hsym i j]; ring
  have hdiag' : ∀ i, Channel.gauge 1 g H i i = 1 := by
    intro i; simp only [Channel.gauge, Matrix.of_apply, one_mul]
    linear_combination hroot i
  have hc : ∀ c d, Commute (slice (Channel.gauge 1 g H) c) (slice (Channel.gauge 1 g H) d) := by
    intro c d; rw [slice_gauge hk hg, slice_gauge hk hg]; exact h c d
  rw [← bTwo_gauge hk hg H a b]
  exact SymPlGH.Paper.SliceAverage.bTwo_eq_one_of_slices_commute hH' hsym' hdiag' hc a b

/-- **Lemma 33.1 and its converse, at an arbitrary diagonal**: every entry of `Y₂` is `1` if and
only if the slices commute. -/
theorem bTwo_eq_one_iff_slices_commute_any (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) :
    (∀ a b, bTwo H a b = 1) ↔ ∀ c d, Commute (slice H c) (slice H d) := by
  refine ⟨fun hb c d => ?_, fun h => bTwo_eq_one_of_slices_commute_any hH hsym h⟩
  obtain ⟨g, hg, hroot⟩ := exists_diag_root hH
  have hk : star (1 : ℂ) * 1 = 1 := by simp
  have hH' := isHadamard_gauge hH hg
  have hsym' : ∀ i j, Channel.gauge 1 g H i j = Channel.gauge 1 g H j i := by
    intro i j; simp only [Channel.gauge, Matrix.of_apply, hsym i j]; ring
  have hdiag' : ∀ i, Channel.gauge 1 g H i i = 1 := by
    intro i; simp only [Channel.gauge, Matrix.of_apply, one_mul]
    linear_combination hroot i
  have hb' : ∀ a b, bTwo (Channel.gauge 1 g H) a b = 1 := fun a b => by
    rw [bTwo_gauge hk hg H a b]; exact hb a b
  have := (SymPlGH.Paper.SliceAverage.bTwo_eq_one_iff_slices_commute hH' hsym' hdiag').mp hb' c d
  rwa [slice_gauge hk hg, slice_gauge hk hg] at this

end General

/-- **Theorem 33.4, first assertion, in every choice of `(H, θ)`.** If the problem of a
presentation is not hard, then at every ordinary lift, whatever the diagonal of its core, the
slices of the core commute. -/
theorem slices_commute_of_notHard_any {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (nh : ¬ IsTuringHard P) (c d : Fin L.order) :
    Commute (slice L.core c) (slice L.core d) := by
  have hcore : (Matrix.of fun a b => L.core a b / (liftDiagRoot L a * liftDiagRoot L b) :
      Matrix (Fin L.order) (Fin L.order) ℂ) = Channel.gauge 1 (fun a => (liftDiagRoot L a)⁻¹) L.core := by
    ext a b
    simp only [Channel.gauge, Matrix.of_apply, one_mul]
    have ha := liftDiagRoot_ne_zero L a
    have hb := liftDiagRoot_ne_zero L b
    field_simp
  have hk : star (1 : ℂ) * 1 = 1 := by simp
  have hg : ∀ a, star ((liftDiagRoot L a)⁻¹) * (liftDiagRoot L a)⁻¹ = 1 := by
    intro a
    have := (IsTorsion.inv (liftDiagRoot_torsion L a)).conj_mul_self
    exact this
  have h := SymPlGH.Paper.DualEulerian.slices_commute_of_notHard P (normalizeLift L)
    (normalizeLift_core_diag L) nh c d
  change Commute (slice (Matrix.of fun a b => L.core a b / (liftDiagRoot L a * liftDiagRoot L b) :
      Matrix (Fin L.order) (Fin L.order) ℂ) c)
    (slice (Matrix.of fun a b => L.core a b / (liftDiagRoot L a * liftDiagRoot L b) :
      Matrix (Fin L.order) (Fin L.order) ℂ) d) at h
  rw [hcore, slice_gauge hk hg, slice_gauge hk hg] at h
  exact h

end SymPlGH.Paper.DualAnyChoice
