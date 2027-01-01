module

public import SymPlGH.Core.CyclicCarrierProbeCopy
public import SymPlGH.Core.CyclicCarrierProducts
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Evaluation.Odd.Structure.ComplexEntrance
public import SymPlGH.Evaluation.Odd.Structure.SupportPairCharts

/-!
# The code-indexed blocks of every carrier power are a magic array (Lemma 13.4, Theorem 15.11)

Theorem 15.11 (the passages of a code through the charge objects are
the normal powers of its charged passage) and Lemma 13.4 (a unitary
natural for the product and the unit of a COPY object has blocks forming a magic array of
projections).

If the carrier-indexed blocks `B_{yx}` of a passage `P` of a code through a carrier are normal with
magic Gram projections, `P` is natural for the COPY of the code and passes its unit, and `P` has a
positive period, then every power `P_n` is unitary, natural for the COPY of the code and passes the
unit of the code (the unit vector is fixed by every `B_{yy}` and killed by `B_{yx}`, `y ≠ x`, and
the supported power keeps this because a normal operator fixing a vector has an adjoint fixing it).
So the code-indexed blocks of `P_n` form a magic array of projections
(`carrierPowerPassage_codeMagic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical ComplexOrder

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

omit [DecidableEq D] in
/-- A normal matrix fixing a vector has an adjoint fixing it. -/
theorem adjoint_fixes_of_normal (M : Matrix D D ℂ) (normal : Mᴴ * M = M * Mᴴ) (v : D → ℂ)
    (fix : M *ᵥ v = v) : Mᴴ *ᵥ v = v := by
  set w := Mᴴ *ᵥ v - v with hw
  have zero : star w ⬝ᵥ w = 0 := by
    have e1 : star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, ← normal, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, fix,
        ← Matrix.conjTranspose_conjTranspose M, ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        fix]
    have e2 : star (Mᴴ *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ v := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, fix]
    have e3 : star v ⬝ᵥ (Mᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, fix]
    rw [hw, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, e1, e2, e3]
    ring
  have := dotProduct_star_self_eq_zero.mp zero
  rw [hw, sub_eq_zero] at this
  exact this

/-- The supported power keeps a fixed or killed vector of a normal operator with idempotent Gram. -/
theorem supportedCarrierPower_mulVec (M : Matrix D D ℂ) (normal : Mᴴ * M = M * Mᴴ) (v : D → ℂ)
    (c : Bool) (read : M *ᵥ v = if c then v else 0) (n : ℕ) :
    supportedCarrierPower M n *ᵥ v = if c then v else 0 := by
  unfold supportedCarrierPower
  cases c
  · simp only [Bool.false_eq_true, ite_false] at read ⊢
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, read]
    simp
  · simp only [ite_true] at read ⊢
    have adj := adjoint_fixes_of_normal M normal v read
    have pw : ∀ k : ℕ, M ^ k *ᵥ v = v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, read, ih]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, read, adj, pw]

variable (P : Matrix (X × D) (D × X) ℂ)

omit [Fintype X] in
/-- **The unit sums of every carrier power** from those of the passage. -/
theorem carrierPowerPassage_unitSum
    (normal : ∀ a b, (carrierCodePassageBlock P a b)ᴴ * carrierCodePassageBlock P a b =
      carrierCodePassageBlock P a b * (carrierCodePassageBlock P a b)ᴴ)
    (unit : ∀ j, ∑ i, passageBlock P j i = 1) (n : ℕ) (j : D) :
    ∑ i, passageBlock (carrierPowerPassage P n) j i = 1 := by
  have one (y x : X) : carrierCodePassageBlock P y x *ᵥ (fun _ : D => (1 : ℂ)) =
      if decide (y = x) then (fun _ : D => (1 : ℂ)) else (0 : D → ℂ) := by
    ext j
    have h := congrFun (congrFun (unit j) y) x
    simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, carrierCodePassageBlock, Matrix.submatrix_apply, mul_one]
    rw [h]
    by_cases e : y = x <;> simp [e]
  ext y x
  have h := supportedCarrierPower_mulVec (carrierCodePassageBlock P y x) (normal y x) _ _ (one y x) n
  have hj := congrFun h j
  simp only [Matrix.mulVec, dotProduct, mul_one] at hj
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  change ∑ i, supportedCarrierPower (carrierCodePassageBlock P y x) n j i = _
  rw [hj]
  by_cases e : y = x <;> simp [e]

/-- **The code-indexed blocks of every carrier power form a magic array.** -/
theorem carrierPowerPassage_codeMagic
    (normal : ∀ a b, (carrierCodePassageBlock P a b)ᴴ * carrierCodePassageBlock P a b =
      carrierCodePassageBlock P a b * (carrierCodePassageBlock P a b)ᴴ)
    (magic : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock P)))
    (copy : MatrixPassNatural (successiveCablePassage P P) P (coordinateCopy (C := D))ᴴ)
    (unit : ∀ j, ∑ i, passageBlock P j i = 1)
    (N : ℕ) (positive : 0 < N) (seam : carrierPowerPassage P N = carrierPowerPassage P 0) (n : ℕ) :
    CheckerboardBlockProjections (carrierPowerPassage P n) := by
  obtain ⟨iso, coiso⟩ := carrierPowerPassage_unitary P normal magic n
  exact checkerboardBlockProjections_of_copyNatural _ iso coiso
    (carrierPowerPassage_probeCopy P normal magic copy N positive seam n)
    (carrierPowerPassage_unitSum P normal unit n)

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The charged passages of both outer codes at every grade have magic code-indexed blocks**, at
a support pair of a cyclic datum (for Lemma 15.17). -/
theorem OddSupportPair.chargedPowers_magic_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) (n : ℕ) :
    CheckerboardBlockProjections (carrierPowerPassage charts.right.chargedPassage n) ∧
      CheckerboardBlockProjections (carrierPowerPassage charts.left.chargedPassage n) := by
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨right, left⟩ := pair.complexEntrance_of_cyclic C finite charts
  exact ⟨carrierPowerPassage_codeMagic _ right.normal right.magic
      (charts.right.chargedPassage_copyNatural charts.rightForm hadamard).1
      (charts.right.chargedPassage_inputSum charts.rightForm hadamard) period C.entryPositive right.seam n,
    carrierPowerPassage_codeMagic _ left.normal left.magic
      (charts.left.chargedPassage_copyNatural charts.leftForm hadamard.transpose).1
      (charts.left.chargedPassage_inputSum charts.leftForm hadamard.transpose) period C.entryPositive left.seam n⟩

end SymPlGH.Evaluation.Odd
