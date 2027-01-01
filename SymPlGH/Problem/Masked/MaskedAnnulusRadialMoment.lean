module

public import SymPlGH.Core.MaskedHadamardAnnulusScale
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Problem.WeightedHadamardKernel

/-!
# Finite raw type determines the radial fourth moment

Hadamard orthogonality determines the squared row norm. The
actual radial entrywise powers determine the nonzero entry modulus.
Together they fix the fourth moment without computing eigenvectors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

private def maskIndicator (S : Finset I) (j : I) : ℂ :=
  if j ∈ S then 1 else 0

private theorem maskedRadial_eq_weightedKernel (H : Matrix I I ℂ) (S : Finset I) :
    maskedRadialMatrix H S = weightedHadamardKernel Hᵀ (maskIndicator S) := by
  ext x y
  rw [weightedHadamardKernel_apply]
  simp only [maskedRadialMatrix,Matrix.transpose_apply,maskIndicator,ite_mul,one_mul,zero_mul]
  have sumOn : (∑ j : S, H x j.val * star (H y j.val)) = ∑ j ∈ S, H x j * star (H y j) :=
    Finset.sum_attach S (fun j => H x j * star (H y j))
  rw [sumOn,← Finset.sum_filter]
  simp

private theorem maskedRadial_diagonal (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x : I) : maskedRadialMatrix H S x x = (S.card : ℂ) := by
  simp only [maskedRadialMatrix,fun j : S => Unitary.mul_star_self_of_mem (hadamard.apply_mem x j.val),
    Finset.sum_const, Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]

private theorem maskedRadial_squaredRow (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (x : I) :
    (∑ y, ‖maskedRadialMatrix H S x y‖^2) = (Fintype.card I : ℝ) * (S.card : ℝ) := by
  let A := maskedRadialMatrix H S
  have hermitian : Aᴴ = A := by
    change (maskedRadialMatrix H S)ᴴ = maskedRadialMatrix H S
    rw [maskedRadial_eq_weightedKernel,weightedHadamardKernel_conjTranspose]
    congr 1
    funext j
    by_cases active : j ∈ S <;> simp [maskIndicator,active]
  have mulRead : A * A = (Fintype.card I : ℂ) • A := by
    change maskedRadialMatrix H S * maskedRadialMatrix H S = _ • maskedRadialMatrix H S
    rw [maskedRadial_eq_weightedKernel,weightedHadamardKernel_mul _ hadamard.transpose]
    congr 2
    funext j
    by_cases active : j ∈ S <;> simp [maskIndicator,active]
  have diag : A x x = (S.card : ℂ) := maskedRadial_diagonal H hadamard S x
  have energy : (∑ y, A x y * A y x) = (∑ y, (‖A x y‖ : ℂ)^2) := by
    apply Finset.sum_congr rfl
    intro y _
    have mate : A y x = star (A x y) :=
      (congrArg (fun B : Matrix I I ℂ => B y x) hermitian).symm
    rw [mate]
    exact Complex.mul_conj' _
  have eq' : ((∑ y, ‖A x y‖^2 : ℝ) : ℂ) = (Fintype.card I : ℂ) * (S.card : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_pow]
    rw [← energy]
    have h := congrArg (fun B : Matrix I I ℂ => B x x) mulRead
    simpa only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,diag] using h
  exact_mod_cast eq'

/-- The nonzero radial entries have full mask mass, as their
entrywise powers have finite projective type. -/
theorem maskedRadial_norm_of_finiteRays
    (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I) (nonempty : S.Nonempty)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : I × I => maskedRadialMatrix H S p.1 p.2 ^ (n+1)))).Finite)
    (x y : I) (live : maskedRadialMatrix H S x y ≠ 0) :
    ‖maskedRadialMatrix H S x y‖ = (S.card : ℝ) := by
  let f (p : I × I) := maskedRadialMatrix H S p.1 p.2
  let powers (n : ℕ) : I × I → ℂ := fun p => f p ^ (n+1)
  have frame : (projectiveRay ℂ '' Set.range powers).Finite := by
    rw [← Set.range_comp']
    exact finite
  have diag : f (x,x) = (S.card : ℂ) := maskedRadial_diagonal H hadamard S x
  have positive : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have diagLive : f (x,x) ≠ 0 := fun zero =>
    (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne' : (S.card : ℂ) ≠ 0) (diag.symm.trans zero)
  obtain ⟨k,kpos,periodic⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (Set.range powers) frame f id 1 Nat.one_pos powers (fun n => ⟨n,rfl⟩)
    (fun n p => by simp [powers]) (show f (x,y) ≠ 0 from live) diagLive
  have norm := Complex.norm_eq_one_of_pow_eq_one periodic kpos.ne'
  rw [norm_div,diag,Complex.norm_natCast] at norm
  exact (div_eq_iff positive.ne').mp norm |>.trans (one_mul _)

/-- Finite Schur-power rays at the literal radial correlation give
the precise fourth moment in the annulus calculation. -/
theorem maskedRadial_fourthMoment_of_finiteRays
    (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I) (nonempty : S.Nonempty)
    (finite : (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : I × I => maskedRadialMatrix H S p.1 p.2 ^ (n+1)))).Finite) (x : I) :
    (∑ y, ‖maskedRadialMatrix H S x y‖^4) = (Fintype.card I : ℝ) * (S.card : ℝ)^3 := by
  let f (p : I × I) := maskedRadialMatrix H S p.1 p.2
  have read (y : I) : ‖f (x,y)‖^4 = (S.card : ℝ)^2 * ‖f (x,y)‖^2 := by
    by_cases live : f (x,y) ≠ 0
    · rw [show ‖f (x,y)‖ = (S.card : ℝ) from
        maskedRadial_norm_of_finiteRays H hadamard S nonempty finite x y live,← pow_add]
    · simp [not_not.mp live]
  change (∑ y, ‖f (x,y)‖^4) = _
  calc
    _ = ∑ y, (S.card : ℝ)^2 * ‖f (x,y)‖^2 := Finset.sum_congr rfl (fun y _ => read y)
    _ = _ := by
      rw [← Finset.mul_sum]
      change (S.card : ℝ)^2 * (∑ y, ‖maskedRadialMatrix H S x y‖^2) = _
      rw [maskedRadial_squaredRow H hadamard]
      ring

end SymPlGH.TwoSorted
