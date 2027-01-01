module

public import SymPlGH.Problem.Paid.PaidCompensatedPowers
public import SymPlGH.Problem.Positive.PositivePowerCurvature

/-!
# Class readout of a paid compensated power

The positive root and the divided power are class pullbacks when
the modulus-square label reads the squared modulus of a phased Gram.
The physical sample is then a class pullback too, with one factor
of the common fibre size. Its zeros respect the Gram's support
partition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Classical

variable {q : ℕ} {K : Type} [Field K]

/-- The class modulus is the real norm of each representative entry. -/
def representativeModulusTable {I : Type*} (N : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => (‖N i j‖ : ℂ)

/-- The compensated table on representative classes, with totalized
entrywise inversion on the complement of the support. -/
def representativePowerCompensatedSquare {I : Type*} [Fintype I]
    (N : Matrix I I ℂ) (n : ℕ) : Matrix I I ℂ :=
  phaseCompensatedClassSquare (N ⊙ (representativeModulusTable N).map Inv.inv)
    (fun i j => (((‖N i j‖ ^ 2 : ℝ) : ℂ)) ^ n)

/-- The compensated square of the representative power vanishes. -/
theorem representativePowerCompensatedSquare_eq_zero
    {I : Type*} [Fintype I] (N : Matrix I I ℂ) (n : ℕ) (i j : I) (zero : N i j = 0) :
    representativePowerCompensatedSquare N n i j = 0 := by
  unfold representativePowerCompensatedSquare phaseCompensatedClassSquare
  simp only [Matrix.hadamard_apply, Matrix.map_apply, zero, zero_mul, inv_zero]

/-- The field values at the physical endpoints agree with the class
square after multiplication by the common fibre size. The source
hypotheses apply to every pair in the actual row domain. -/
theorem embed_binaryCompensatedPowerSample_eq_uniform
    (G V root : Matrix (Fin q) (Fin q) K) (D : Set (Fin q)) [DecidablePred (· ∈ D)]
    (embed : K →+* ℂ)
    (S : Setoid D) (width : ℕ)
    (fibres : ∀ c : Quotient S, Fintype.card {x : D // Quotient.mk S x = c} = width)
    (ρ : D → ℂ) (unit : ∀ x, ‖ρ x‖ = 1)
    (N : Matrix (Quotient S) (Quotient S) ℂ)
    (gauge : ∀ x y : D, embed (G x.val y.val) =
      (ρ x * star (ρ y)) * N (Quotient.mk S x) (Quotient.mk S y))
    (square : ∀ x y : D, embed (V x.val y.val) = ((‖embed (G x.val y.val)‖ ^ 2 : ℝ) : ℂ))
    (rootValue : ∀ x y : D, embed (root x.val y.val) =
      (Real.sqrt (‖embed (G x.val y.val)‖ ^ 2) : ℂ))
    (n : ℕ) (x y : D) :
    embed (binaryCompensatedPowerSample G V root D n x.val y.val) =
      (width : ℂ) * representativePowerCompensatedSquare N n (Quotient.mk S x) (Quotient.mk S y) := by
  let T := representativeModulusTable N
  let L : Matrix (Quotient S) (Quotient S) ℂ :=
    fun i j => ((‖N i j‖ ^ 2 : ℝ) : ℂ) ^ n
  let g : Matrix D D ℂ := fun x y => embed (G x.val y.val)
  let q := Quotient.mk S
  have modulus (x y : D) : ‖embed (G x.val y.val)‖ = ‖N (q x) (q y)‖ := by
    rw [gauge, norm_mul, norm_mul, norm_star, unit, unit, one_mul, one_mul]
  have readRoot (x y : D) : embed (root x.val y.val) = liftClassKernel S T x y := by
    change embed (root x.val y.val) = (‖N (q x) (q y)‖ : ℂ)
    rw [rootValue, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), modulus]
  have readPower (x y : D) :
      embed (binaryRelativeRootPower V root n x.val y.val) =
        liftClassKernel S (L ⊙ T.map Inv.inv) x y := by
    change embed (V x.val y.val ^ n / root x.val y.val) =
      ((‖N (q x) (q y)‖ ^ 2 : ℝ) : ℂ) ^ n * ((‖N (q x) (q y)‖ : ℂ))⁻¹
    rw [map_div₀, map_pow, square, modulus, readRoot, div_eq_mul_inv]
    rfl
  have values := embed_restrictedCompensatedSquare_eq G
    (binaryRelativeRootPower V root n) root D embed x y
  have rootMatrix : (fun x y : D => embed (root x.val y.val) : Matrix D D ℂ) =
      liftClassKernel S T := by
    ext i j
    exact readRoot i j
  have powerMatrix : (fun x y : D => embed (binaryRelativeRootPower V root n x.val y.val) :
      Matrix D D ℂ) = liftClassKernel S (L ⊙ T.map Inv.inv) := by
    ext i j
    exact readPower i j
  let h : Matrix D D ℂ := fun x y => embed (binaryRelativeRootPower V root n x.val y.val)
  let t : Matrix D D ℂ := fun x y => embed (root x.val y.val)
  change embed (binaryCompensatedPowerSample G V root D n x.val y.val) =
    (((g ⊙ h) * (g ⊙ h)) ⊙ (g.map Inv.inv ⊙ t)) x y at values
  change t = liftClassKernel S T at rootMatrix
  change h = liftClassKernel S (L ⊙ T.map Inv.inv) at powerMatrix
  rw [rootMatrix, powerMatrix] at values
  have exactSquare := phasedClassLift_compensatedSquare S width fibres ρ unit g N T L gauge
  exact values.trans (congrArg (fun A : Matrix D D ℂ => A x y) exactSquare)

/-- The actual query table can be supplied as a class label. Its
restriction reads a fixed class square up to the positive class width,
and it vanishes off every support component respected by the
representative Gram. -/
theorem exists_classPullback_compensatedPowerSample
    {P : Type}
    (G V root : Matrix (Fin q) (Fin q) K) (D : Set (Fin q)) [DecidablePred (· ∈ D)]
    (embed : K →+* ℂ)
    (S : Setoid D) (width : ℕ)
    (fibres : ∀ c : Quotient S, Fintype.card {x : D // Quotient.mk S x = c} = width)
    (ρ : D → ℂ) (unit : ∀ x, ‖ρ x‖ = 1)
    (N : Matrix (Quotient S) (Quotient S) ℂ)
    (gauge : ∀ x y : D, embed (G x.val y.val) =
      (ρ x * star (ρ y)) * N (Quotient.mk S x) (Quotient.mk S y))
    (square : ∀ x y : D, embed (V x.val y.val) = ((‖embed (G x.val y.val)‖ ^ 2 : ℝ) : ℂ))
    (rootValue : ∀ x y : D, embed (root x.val y.val) =
      (Real.sqrt (‖embed (G x.val y.val)‖ ^ 2) : ℂ))
    (component : Quotient S → P)
    (preserves : ∀ i j, component i ≠ component j → N i j = 0) (n : ℕ) :
    ∃ C : Matrix (Quotient S) (Quotient S) K,
      (∀ x y : D, binaryCompensatedPowerSample G V root D n x.val y.val =
        C (Quotient.mk S x) (Quotient.mk S y)) ∧
      (∀ i j, embed (C i j) = (width : ℂ) * representativePowerCompensatedSquare N n i j) ∧
      ∀ i j, component i ≠ component j → C i j = 0 := by
  let C : Matrix (Quotient S) (Quotient S) K :=
    fun i j => binaryCompensatedPowerSample G V root D n i.out.val j.out.val
  have evaluate := embed_binaryCompensatedPowerSample_eq_uniform
    G V root D embed S width fibres ρ unit N gauge square rootValue n
  have values (i j : Quotient S) : embed (C i j) =
      (width : ℂ) * representativePowerCompensatedSquare N n i j := by
    have read := evaluate i.out j.out
    change embed (C i j) = (width : ℂ) * representativePowerCompensatedSquare N n i j
    simpa only [Quotient.out_eq] using read
  refine ⟨C, ?_, values, ?_⟩
  · intro x y
    apply embed.injective
    rw [evaluate, values]
  · intro i j different
    apply embed.injective
    rw [values, representativePowerCompensatedSquare_eq_zero N n i j (preserves i j different),
      mul_zero, map_zero]

end SymPlGH.TwoSorted
