module

public import SymPlGH.Problem.WeightedCharacterSupport
public import SymPlGH.Problem.WeightedHadamardKernel
public import SymPlGH.Core.Finite.FinitePowerTableCalibration

/-!
# The autocorrelation spectrum of a weighted character four-cycle

Grouping the two independent inner labels by their difference
diagonalizes the same four-cycle in the character basis. Finitely
many rays of its positive series powers give equal moduli of the
nonzero autocorrelations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH Matrix
open scoped Matrix Classical BigOperators

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Autocorrelation along a translation of the original group. -/
def fieldAutocorrelation (w : G → ℂ) (h : G) : ℂ :=
  ∑ a, w a * star (w (a * h))

/-- The four-cycle is the weighted two-path paired pointwise
with its conjugate on the same terminal colours. -/
def characterFourCycle (χ : G → G →* ℂˣ) (w : G → ℂ) : Matrix G G ℂ :=
  let T := weightedHadamardKernel (characterColumns χ) w
  Matrix.of fun x y => T x y * star (T x y)

/-- The character chart reads the exact autocorrelation at each
translation. The original weighted two-path may have zero entries. -/
theorem characterFourCycle_eq_autocorrelation (χ : G → G →* ℂˣ)
    (hadamard : (characterColumns χ).IsHadamard) (w : G → ℂ) :
    characterFourCycle χ w =
      (characterColumns χ)ᴴ * Matrix.diagonal (fieldAutocorrelation w) * characterColumns χ := by
  let H := characterColumns χ
  have character (a b j : G) : H (a*b) j = H a j * H b j := by
    change (↑(χ j (a*b)) : ℂ) = (↑(χ j a) : ℂ) * (↑(χ j b) : ℂ)
    rw [map_mul,Units.val_mul]
  have unit (a j : G) : H a j * star (H a j) = 1 :=
    Unitary.mul_star_self_of_mem (hadamard.apply_mem a j)
  ext x y
  let pair (a b : G) :=
    (w a * (H a x * star (H a y))) * star (w b * (H b x * star (H b y)))
  calc
    _ = ∑ a, ∑ b, pair a b := by
      simp only [characterFourCycle,Matrix.of_apply,weightedHadamardKernel_apply,
        star_sum,Finset.sum_mul,Finset.mul_sum,pair]
      exact Finset.sum_comm
    _ = ∑ a, ∑ h, pair a (a*h) := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Equiv.sum_comp (Equiv.mulLeft a) (pair a)).symm
    _ = ∑ a, ∑ h, (w a * star (w (a*h))) * (star (H h x) * H h y) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro h _
      simp only [pair,character,star_mul,star_star]
      calc
        _ = (w a * star (w (a*h))) * ((H a x * star (H a x)) *
              (H a y * star (H a y))) * (star (H h x) * H h y) := by ring
        _ = _ := by rw [unit,unit,one_mul,mul_one]
    _ = _ := by
      rw [Finset.sum_comm,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro h _
      rw [← Finset.sum_mul]
      simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,fieldAutocorrelation]
      change _ = star (H h x) * (∑ a, w a * star (w (a * h))) * H h y
      ring

omit [CommGroup G] in
private theorem norm_eq_of_finite_fourCycleDiagonal
    (H A : Matrix G G ℂ) (hadamard : H.IsHadamard) (c : G → ℂ)
    (table : A = Hᴴ * Matrix.diagonal c * H)
    (finite : (projectiveRay ℂ '' Set.range (fun n : ℕ => A ^ (n+1))).Finite)
    {h j : G} (first : c h ≠ 0) (second : c j ≠ 0) : ‖c h‖ = ‖c j‖ := by
  let _ : Nonempty G := ⟨h⟩
  let q : ℂ := Fintype.card G
  let D := Matrix.diagonal c
  have qLive : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have lead : H * A = q • (D * H) := by
    rw [table]
    change H * (Hᴴ * D * H) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc H Hᴴ,hadamard.mul_conjTranspose,Matrix.smul_mul,
      Matrix.one_mul,Matrix.smul_mul]
  have leadPower (n : ℕ) : H * A^n = q^n • (D^n * H) := by
    induction n with
    | zero => simp
    | succ n prev =>
      rw [pow_succ A,← Matrix.mul_assoc,prev,Matrix.smul_mul,Matrix.mul_assoc,lead,Matrix.mul_smul,
        smul_smul,pow_succ q,pow_succ D,Matrix.mul_assoc]
  let diagRead : Matrix G G ℂ →ₗ[ℂ] G → ℂ :=
    { toFun := fun M => (H * M * Hᴴ).diag
      map_add' := by
        intro M N
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.diag_add]
      map_smul' := by
        intro s M
        simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.diag_smul] }
  have read (n : ℕ) : diagRead (A^n) = q^(n+1) • c^n := by
    change (H * A^n * Hᴴ).diag = _
    rw [leadPower,Matrix.smul_mul,Matrix.mul_assoc,hadamard.mul_conjTranspose,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,← pow_succ,Matrix.diagonal_pow,Matrix.diag_smul,Matrix.diag_diagonal]
  have readFinite := finite_projectiveRay_image ℂ diagRead _ finite
  let powers : ℕ → G → ℂ := fun n => c^(n+1)
  have rayFinite : (projectiveRay ℂ '' Set.range powers).Finite := by
    refine readFinite.subset ?_
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    refine ⟨diagRead (A^(n+1)),⟨A^(n+1),⟨n,rfl⟩,rfl⟩,?_⟩
    rw [read,projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ qLive)]
  obtain ⟨power,positive,powered⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (Set.range powers) rayFinite c id 1 (by decide) powers (fun n => ⟨n,rfl⟩)
    (by simp [powers]) first second
  have modulus := Complex.norm_eq_one_of_pow_eq_one powered positive.ne'
  rw [norm_div] at modulus
  simpa only [one_mul] using (div_eq_iff (norm_ne_zero_iff.mpr second)).mp modulus

/-- Finitely many projective series powers of the actual
four-cycle make every nonzero autocorrelation have the same norm. -/
theorem fieldAutocorrelation_norm_of_finite_fourCycle (χ : G → G →* ℂˣ)
    (hadamard : (characterColumns χ).IsHadamard) (w : G → ℂ)
    (finite : (projectiveRay ℂ '' Set.range (fun n : ℕ => characterFourCycle χ w ^ (n+1))).Finite)
    {h j : G} (first : fieldAutocorrelation w h ≠ 0) (second : fieldAutocorrelation w j ≠ 0) :
    ‖fieldAutocorrelation w h‖ = ‖fieldAutocorrelation w j‖ :=
  norm_eq_of_finite_fourCycleDiagonal _ _ hadamard _
    (characterFourCycle_eq_autocorrelation χ hadamard w) finite first second

end SymPlGH.TwoSorted
