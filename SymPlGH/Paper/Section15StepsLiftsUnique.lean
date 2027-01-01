module

public import SymPlGH.Paper.Section15StepsLiftsUnpad
public import SymPlGH.Paper.Section15StepsLiftsPadGram
public import SymPlGH.Paper.Section15StepsLiftsLaws

/-!
# Section 15.11, Lemma 15.43(iv): the passage of a lift through a string is unique

A passage `R_{X,T}` of a lift (`IsLiftPassage`) is determined by its padding: the padding is undone
by the partial trace over the two legs (`unpadGen_padGen`), with the constants `m`, `m'` of the
fullness of the place (Lemma 15.40, first part). Hence two passages through the same string agree.

* `isLiftPassage_padGen`: the last clause of a passage is an equation for `padGen`.
* `isLiftPassage_target`: a passage is fixed by the product over `𝒩` of `𝒩 ⊗ T` and `X^♮`.
* `liftPassage_unique`: **two passages of a lift through a string agree**, at a place whose legs
  have the traces `m`, `m'` against the actions of the basis of `𝒩`, `m m' ≠ 0`.
* `liftPassage_unique_shore`, `liftPassage_statement_shore`: at the matrices of the shores, at a
  place of the distinguished classes, `m = m' = |S| |T| / q`; for an object with its lift and its
  passages (`PlaceLift`) this is Lemma 15.43(iv), `liftPassage_statement`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lift

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- The last clause of a passage is an equation for the padding `padGen`. -/
theorem isLiftPassage_padGen (Λ : LiftAt K sort pc Xo cX) {T : List Bool}
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (h : IsLiftPassage Λ T Rm) :
    padGen (padConc K sort T) Λ.ψ Λ.φ Rm = cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sort T) :=
  h.2.2.2.2

/-- A partial isometry is fixed by its final projection. -/
theorem fixed_of_partialIsometry {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Rm : Matrix A B ℂ) (hP : (Rmᴴ * Rm) * (Rmᴴ * Rm) = Rmᴴ * Rm) : Rm * Rmᴴ * Rm = Rm := by
  set P := Rmᴴ * Rm
  have hD : (Rm - Rm * P)ᴴ * (Rm - Rm * P) = 0 := by
    have hPh : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPh]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [show P * Rmᴴ * Rm = P * P by simp [P, Matrix.mul_assoc],
      show Rmᴴ * (Rm * P) = P * P by simp [P, Matrix.mul_assoc],
      show P * Rmᴴ * (Rm * P) = P * P * P by simp [P, Matrix.mul_assoc], hP, hP]
    abel
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp hD
  rw [Matrix.mul_assoc]
  exact (sub_eq_zero.mp hz).symm

/-- **A passage is fixed by the product over `𝒩` of `𝒩 ⊗ T` and the lift.** -/
theorem isLiftPassage_target (Λ : LiftAt K sort pc Xo cX) {T : List Bool}
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (h : IsLiftPassage Λ T Rm) :
    balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l * Rm = Rm := by
  have hP : (Rmᴴ * Rm) * (Rmᴴ * Rm) = Rmᴴ * Rm := by
    rw [h.1]
    exact balanceWith_idem (Λ.bim.isRightActionOf) (isLeftActionOf_adjLeft (sort := sort))
  rw [← h.2.1]
  exact fixed_of_partialIsometry Rm hP

/-- `ψ` carries the product of `𝒩 ⊗ T` with `H` to that of `𝒩 ⊗ T` with the lift. -/
theorem lift_psi_balance (Λ : LiftAt K sort pc Xo cX) (T : List Bool) :
    ((balanceWith sort (adjRight F sort (K.strCarrier T)) (adjLeft (Y := strType q [false]) F sort) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)).submatrix (Equiv.prodAssoc _ _ Xo).symm (Equiv.prodAssoc _ _ Xo).symm) *
      ((1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ) ⊗ₖ Λ.ψ) =
    ((1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ) ⊗ₖ Λ.ψ) *
      ((balanceWith sort (adjRight F sort (K.strCarrier T)) Λ.bim.l ⊗ₖ
        (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  unfold balanceWith
  rw [sum_smul_kronecker_left, sum_smul_kronecker_left, submatrix_sum_smul, submatrix_sum_smul,
    Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.submatrix_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← kron_kron_one_assoc, ← kron_kron_one_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Λ.ψ_left, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- **Two passages of a lift through a string agree** (Lemma 15.43(iv), uniqueness), at a place
whose legs have the traces `m` and `m'` against the actions of the basis of the list algebra, with
`m m' ≠ 0`. -/
theorem liftPassage_unique (Λ : LiftAt K sort pc Xo cX) (m m' : ℂ) (hmm : m * m' ≠ 0)
    (hM : ∀ e, (legMs sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m)
    (hH : ∀ e, (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m')
    (T : List Bool) {Rm Rm' : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    (h : IsLiftPassage Λ T Rm) (h' : IsLiftPassage Λ T Rm') : Rm = Rm' := by
  have hpad : padGen (padConc K sort T) Λ.ψ Λ.φ (Rm - Rm') = 0 := by
    rw [padGen_sub, isLiftPassage_padGen Λ h, isLiftPassage_padGen Λ h', sub_self]
  have key := unpadGen_padGen sort (padConc K sort T) Λ.ψ Λ.φ (Rm - Rm') (legMs sort pc)
    (adjRight F sort (K.strCarrier [true])) (adjLeft (Y := strType q T) F sort)
    (adjRight F sort (K.strCarrier T)) Λ.bim.l (adjLeft (Y := strType q [false]) F sort)
    (isRightActionOf_adjRight _) (isLeftActionOf_adjLeft (sort := sort))
    (fun η => adjLeft_adjRight_comm F sort _ pc η) (padConc_gram K sort T) (lift_psi_balance Λ T)
    Λ.φ_range
    (fun η => by simp only [Matrix.sub_mul, Matrix.mul_sub, h.2.2.1 η, h'.2.2.1 η]; rfl)
    (by rw [Matrix.mul_sub, isLiftPassage_target Λ h, isLiftPassage_target Λ h'])
    m m' (ptrL_balance sort _ _ (isLeftActionOf_adjLeft (sort := sort)) m hM)
    (by rw [Λ.ψ_source]; exact ptrR_balance sort _ _ Λ.bim.isRightActionOf m' hH)
  rw [hpad] at key
  have h0 : unpadGen (padConc K sort T) Λ.ψ Λ.φ 0 = 0 := by
    ext i j
    simp [unpadGen]
  rw [h0] at key
  have hz : Rm - Rm' = 0 := by
    have := congrArg (fun A => (m * m')⁻¹ • A) key
    simp only [smul_zero, smul_smul, inv_mul_cancel₀ hmm, one_smul] at this
    exact this.symm
  exact sub_eq_zero.mp hz

end Lift

section Shore

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The size `m = |S| |T| / q` of a fine class pair is nonzero. -/
theorem shore_size_ne_zero (M : pair.ShoreMatrices C finite charts) :
    (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ ≠ 0 := by
  obtain ⟨⟨x, hx⟩⟩ := M.nonemptyS
  obtain ⟨⟨y, hy⟩⟩ := M.nonemptyT
  have hq : (q : ℂ) ≠ 0 := by
    have : 0 < q := Fin.pos x
    exact_mod_cast this.ne'
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (inv_ne_zero hq)
  · exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  · exact_mod_cast (Finset.card_pos.mpr ⟨y, hy⟩).ne'

/-- **The passage of a lift through a string is unique** (Lemma 15.43(iv)), at the matrices of the
shores and a place of the distinguished classes. -/
theorem liftPassage_unique_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Λ : LiftAt (shoreKindCharts M) sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX)
    (T : List Bool) {Rm Rm' : Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q T) × Λ.L)
      (Λ.L × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q T)) ℂ}
    (h : IsLiftPassage Λ T Rm) (h' : IsLiftPassage Λ T Rm') : Rm = Rm' := by
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  have hm := shore_size_ne_zero M
  exact liftPassage_unique Λ _ _ (mul_ne_zero hm hm)
    (legM_trace_shore M sort lnum rnum hl hr a b ha hb) (legH_trace_shore M sort lnum rnum hl hr a b ha hb) T h h'

/-- **Lemma 15.43(iv)** for an object with its lift at a place of the distinguished classes and its
passages through the strings: for every string `T` there is exactly one passage `R_{X,T}`. -/
theorem liftPassage_statement_shore (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {lnum rnum : Fin N} (hl : sort lnum = false) (hr : sort rnum = true)
    {a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)} {b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum)}
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass) {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (outerCodeFamily _ _ M.hL M.hR) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) Xo cX) :
    liftPassage_statement Y.Λ :=
  fun T => ⟨Y.R T, Y.isPass T, fun _ hR => liftPassage_unique_shore M hl hr ha hb Y.Λ T hR (Y.isPass T)⟩

end Shore

end SymPlGH.Paper.Section15Steps
