module

public import SymPlGH.Paper.Section15StepsBundlesTheta
public import SymPlGH.Paper.Section15StepsBundles
public import SymPlGH.Evaluation.Frames.SlotReadersBraided

/-!
# Section 15.11, group D10: for numberings the parts of a bundle at the places add up to it (Lemma 15.60)

On the algebra of numberings `𝒩`, in the orthonormal coordinates `ι` of the regular range (a slot resolution `R` of the
frame), the image of the label `a` at the number `i` is the compressed slot image, and the right multiplication by it is
`R.slotRight ⟨s, a⟩ i`. The projection of the part of `𝒩 ⊗ X̲` at the place `c = (𝔩, 𝔯)` is

  `Θ_c = ∑_{(a, b)} R_{γ_𝔩(e_a) γ_𝔯(e_b)} ⊗ l(e_{(a, b)})`

(`numTheta`). Since every label is the entry at exactly one number, the projections `Θ_c` are orthogonal with the sum
`1` (Lemma 15.60): `𝒩 ⊗ X̲` is the orthogonal sum of its parts at the places.

* `bundlePoint_mul`, `sum_bundlePoint`: the basis elements of `𝒪` are orthogonal idempotents with the sum `1`.
* `slotRight_comm_mixed`: the images of labels of the two kinds commute.
* `numTheta_orth`, `numTheta_sum` (Lemma 15.60): **for numberings the projections `Θ_c` are orthogonal with the sum
  `1`**; `numTheta_idem`, `numTheta_herm`: each is an orthogonal projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section BundlePoints

variable {F : CodeFamily Bool}

theorem bundlePoint_eq (a : F.X false) (b : F.X true) :
    bundlePoint a b = fun z => slotPoint F bundleSort 0 a z * slotPoint F bundleSort 1 b z :=
  FrameChain.frameProd_slotPoints F bundleSort 0 1 (by decide) a b

/-- **In `𝒪` the product is pointwise.** -/
theorem frameProd_bundleSort (hM : MixedLiteral F) (η η' : F.Tup bundleSort → ℂ) :
    F.frameProd bundleSort η η' = fun z => η z * η' z := by
  funext z
  simp only [CodeFamily.frameProd, frameMul_bundleSort hM, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · simp

/-- **The basis elements of `𝒪` are orthogonal idempotents.** -/
theorem bundlePoint_mul (hM : MixedLiteral F) (a a' : F.X false) (b b' : F.X true) :
    F.frameProd bundleSort (bundlePoint a b) (bundlePoint a' b') =
      if a = a' ∧ b = b' then bundlePoint a b else 0 := by
  rw [frameProd_bundleSort hM, bundlePoint_eq, bundlePoint_eq]
  funext z
  simp only [slotPoint]
  by_cases h1 : a = a'
  · subst h1
    by_cases h2 : b = b'
    · subst h2
      simp only [and_self, if_true]
      split_ifs <;> simp
    · have : ¬ (a = a ∧ b = b') := fun h => h2 h.2
      rw [if_neg this]
      split_ifs with h3 h4 h5 <;> simp_all
  · have : ¬ (a = a' ∧ b = b') := fun h => h1 h.1
    rw [if_neg this]
    split_ifs with h3 h4 h5 h6 <;> simp_all

/-- **The basis elements of `𝒪` add up to the unit.** -/
theorem sum_bundlePoint : ∑ a : F.X false, ∑ b : F.X true, bundlePoint a b = F.frameUnit bundleSort := by
  funext z
  simp only [bundlePoint_eq, Finset.sum_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  have h0 := congrFun (sum_listGamma F bundleSort 0) z
  have h1 := congrFun (sum_listGamma F bundleSort 1) z
  simp only [Finset.sum_apply] at h0 h1
  calc (∑ a : F.X false, slotPoint F bundleSort 0 a z) * (∑ b : F.X true, slotPoint F bundleSort 1 b z)
      = (∑ c, listGamma F bundleSort 0 c z) * (∑ c, listGamma F bundleSort 1 c z) := rfl
    _ = 1 := by rw [h0, h1]; simp [CodeFamily.frameUnit]

end BundlePoints

section Numberings

variable {F : CodeFamily Bool} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)
  {L : Type} [Fintype L] [DecidableEq L]

/-- **The images of labels of the two kinds commute** in the algebra of numberings, when the two coarse codes pass each
other by the exchange. -/
theorem slotRight_comm_mixed (hM : MixedLiteral F) (x : F.X false) (y : F.X true) (j j' : Fin (n + 2)) :
    R.slotRight ⟨false, x⟩ j * R.slotRight ⟨true, y⟩ j' = R.slotRight ⟨true, y⟩ j' * R.slotRight ⟨false, x⟩ j := by
  have hc : ∀ b' a' : F.Pt, F.fusedCross (b', a') (⟨false, x⟩, ⟨true, y⟩) =
      if b' = ⟨true, y⟩ ∧ a' = ⟨false, x⟩ then 1 else 0 := by
    rintro ⟨t', y'⟩ ⟨s', x'⟩
    cases s' <;> cases t'
    · rw [F.fusedCross_eq_zero _ _ (by simp)]
      simp
    · change F.fusedBlock ⟨false, x'⟩ ⟨false, x⟩ ⟨true, y'⟩ ⟨true, y⟩ = _
      rw [fusedBlock_mk, blockDiagonal'_apply_eq, hM false true (by decide) x' x]
      by_cases h1 : x' = x <;> by_cases h2 : y' = y <;> simp [h1, h2, Matrix.one_apply]
    · rw [F.fusedCross_eq_zero _ _ (by simp)]
      simp
    · rw [F.fusedCross_eq_zero _ _ (by simp)]
      simp
  rw [R.slotRight_mul_slotRight, R.slotRight_mul_slotRight, R.compSlotImage_mul_braided ⟨false, x⟩ ⟨true, y⟩ j j']
  simp only [hc, ite_smul, one_smul, zero_smul]
  congr 2
  symm
  rw [Finset.sum_eq_single (⟨true, y⟩ : F.Pt)]
  · rw [Finset.sum_eq_single (⟨false, x⟩ : F.Pt)]
    · simp
    · intro c _ hc'; simp [hc']
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ => by simp [hb]
  · simp

theorem sum_slotRight (full : Fintype.card F.Pt = n + 2) (c : F.Pt) : ∑ i, R.slotRight c i = 1 := by
  simp only [SlotResolution.slotRight]
  rw [rightMul_sum (F.compMulOf sort R.ι) Finset.univ (fun i => F.compSlotImage sort R c i),
    R.sum_compSlotImage_point full]
  exact R.specialDaggerFrobenius.rightUnit

theorem slotRight_mul_point (full : Fintype.card F.Pt = n + 2) (c : F.Pt) (i j : Fin (n + 2)) (h : i ≠ j) :
    R.slotRight c i * R.slotRight c j = 0 := by
  rw [R.slotRight_mul_slotRight, R.compSlotImage_mul_point full, if_neg (Ne.symm h)]
  ext a b
  simp [mul_insertRightUnit_apply]

theorem slotRight_idem (c : F.Pt) (i : Fin (n + 2)) : R.slotRight c i * R.slotRight c i = R.slotRight c i := by
  rw [R.slotRight_mul_slotRight, R.compSlotImage_mul_slot, if_pos rfl]
  rfl

/-- **The projection `Θ_c` for numberings**, `c = (𝔩, 𝔯)`: `∑_{(a, b)} R_{γ_𝔩(e_a) γ_𝔯(e_b)} ⊗ l(e_{(a, b)})` on
`𝒩 ⊗ X̲`, the right multiplications those of the algebra of numberings (Lemma 15.60). -/
def numTheta (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (l r : Fin (n + 2)) :
    Matrix (Fin k × L) (Fin k × L) ℂ :=
  ∑ a : F.X false, ∑ b : F.X true, (R.slotRight ⟨true, b⟩ r * R.slotRight ⟨false, a⟩ l) ⊗ₖ B.l (bundlePoint a b)

variable (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)

theorem bundleAct_mul (hM : MixedLiteral F) (a a' : F.X false) (b b' : F.X true) :
    B.l (bundlePoint a b) * B.l (bundlePoint a' b') = if a = a' ∧ b = b' then B.l (bundlePoint a b) else 0 := by
  rw [← B.l_mul]
  change B.l (F.frameProd bundleSort _ _) = _
  rw [bundlePoint_mul hM]
  split_ifs
  · rfl
  · exact bimod_l_zero B

theorem numTheta_mul (hM : MixedLiteral F) (l r l' r' : Fin (n + 2)) :
    numTheta R B l r * numTheta R B l' r' = ∑ a : F.X false, ∑ b : F.X true,
      (R.slotRight ⟨true, b⟩ r * R.slotRight ⟨true, b⟩ r' * (R.slotRight ⟨false, a⟩ l * R.slotRight ⟨false, a⟩ l')) ⊗ₖ
        B.l (bundlePoint a b) := by
  have term : ∀ (a a' : F.X false) (b b' : F.X true),
      ((R.slotRight ⟨true, b⟩ r * R.slotRight ⟨false, a⟩ l) ⊗ₖ B.l (bundlePoint a b)) *
        ((R.slotRight ⟨true, b'⟩ r' * R.slotRight ⟨false, a'⟩ l') ⊗ₖ B.l (bundlePoint a' b')) =
      if a = a' ∧ b = b' then (R.slotRight ⟨true, b⟩ r * R.slotRight ⟨true, b⟩ r' *
        (R.slotRight ⟨false, a⟩ l * R.slotRight ⟨false, a⟩ l')) ⊗ₖ B.l (bundlePoint a b) else 0 := by
    intro a a' b b'
    rw [← mul_kronecker_mul, bundleAct_mul B hM]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have hm : R.slotRight ⟨true, b⟩ r * R.slotRight ⟨false, a⟩ l *
          (R.slotRight ⟨true, b⟩ r' * R.slotRight ⟨false, a⟩ l') =
          R.slotRight ⟨true, b⟩ r * R.slotRight ⟨true, b⟩ r' *
          (R.slotRight ⟨false, a⟩ l * R.slotRight ⟨false, a⟩ l') := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotRight ⟨false, a⟩ l) (R.slotRight ⟨true, b⟩ r'),
          slotRight_comm_mixed R hM a b l r']
        simp only [Matrix.mul_assoc]
      rw [hm]
    · rw [kronecker_zero]
  rw [numTheta, numTheta, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · rw [Finset.mul_sum, Finset.sum_eq_single b]
    · rw [term, if_pos ⟨rfl, rfl⟩]
    · intro b' _ hb
      rw [term, if_neg fun h => hb h.2.symm]
    · simp
  · intro a' _ ha
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun b' _ => by rw [term, if_neg fun h => ha h.1.symm]
  · simp

/-- **Lemma 15.60: the projections at two different places are orthogonal.** -/
theorem numTheta_orth (hM : MixedLiteral F) (full : Fintype.card F.Pt = n + 2) (l r l' r' : Fin (n + 2))
    (h : (l, r) ≠ (l', r')) : numTheta R B l r * numTheta R B l' r' = 0 := by
  rw [numTheta_mul R B hM]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hl : l = l'
  · have hr : r ≠ r' := fun hr => h (by rw [hl, hr])
    rw [slotRight_mul_point R full _ r r' hr, Matrix.zero_mul, zero_kronecker]
  · rw [slotRight_mul_point R full _ l l' hl, Matrix.mul_zero, zero_kronecker]

/-- **Each `Θ_c` is an idempotent.** -/
theorem numTheta_idem (hM : MixedLiteral F) (l r : Fin (n + 2)) :
    numTheta R B l r * numTheta R B l r = numTheta R B l r := by
  rw [numTheta_mul R B hM, numTheta]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [slotRight_idem, slotRight_idem]

/-- **Each `Θ_c` is self-adjoint.** -/
theorem numTheta_herm (hM : MixedLiteral F) (l r : Fin (n + 2)) : (numTheta R B l r)ᴴ = numTheta R B l r := by
  rw [numTheta, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_kronecker, Matrix.conjTranspose_mul, R.slotRight_herm, R.slotRight_herm,
    slotRight_comm_mixed R hM]
  congr 1
  exact B.l_adj _ _ (by
    rw [leftMulM_bundleSort hM, Matrix.diagonal_conjTranspose]
    congr 1
    funext z
    simp only [Pi.star_apply, bundlePoint_eq, slotPoint]
    split_ifs <;> simp)

theorem sum_slotRight_filter (full : Fintype.card F.Pt = n + 2) (s : Bool) (x : F.X s) :
    ∑ i ∈ Finset.univ.filter (fun i => sort i = s), R.slotRight ⟨s, x⟩ i = 1 := by
  rw [← sum_slotRight R full ⟨s, x⟩, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · exact (R.slotRight_eq_zero (Ne.symm h)).symm

omit [DecidableEq L] in
theorem finset_sum_kron_left {α A C D : Type} (t : Finset α) (M : α → Matrix A A ℂ) (Nm : Matrix C D ℂ) :
    (∑ i ∈ t, M i) ⊗ₖ Nm = ∑ i ∈ t, M i ⊗ₖ Nm := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq L] in
theorem finset_sum4_reorder {A B C D M : Type} [AddCommMonoid M] (sA : Finset A) (sB : Finset B) (sC : Finset C)
    (sD : Finset D) (f : A → B → C → D → M) :
    ∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, f a b c d = ∑ c ∈ sC, ∑ d ∈ sD, ∑ a ∈ sA, ∑ b ∈ sB, f a b c d := by
  have h1 : ∀ a, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, f a b c d = ∑ c ∈ sC, ∑ b ∈ sB, ∑ d ∈ sD, f a b c d :=
    fun a => Finset.sum_comm
  have h2 : ∀ c a, ∑ b ∈ sB, ∑ d ∈ sD, f a b c d = ∑ d ∈ sD, ∑ b ∈ sB, f a b c d := fun c a => Finset.sum_comm
  have h3 : ∀ c, ∑ a ∈ sA, ∑ d ∈ sD, ∑ b ∈ sB, f a b c d = ∑ d ∈ sD, ∑ a ∈ sA, ∑ b ∈ sB, f a b c d :=
    fun c => Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun a _ => h2 c a).trans (h3 c)

/-- **Lemma 15.60: for numberings the projections `Θ_c` add up to `1`**, the sum over the places, a number of the left
kind and a number of the right kind. -/
theorem numTheta_sum (full : Fintype.card F.Pt = n + 2) :
    ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
      numTheta R B l r = 1 := by
  simp only [numTheta]
  rw [finset_sum4_reorder]
  have e : ∀ (a : F.X false) (b : F.X true),
      ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
        (R.slotRight ⟨true, b⟩ r * R.slotRight ⟨false, a⟩ l) ⊗ₖ B.l (bundlePoint a b) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B.l (bundlePoint a b) := by
    intro a b
    simp only [← finset_sum_kron_left, ← Finset.sum_mul, sum_slotRight_filter R full,
      Matrix.one_mul]
  simp only [e, ← theta_sum_kron_right, ← bimod_l_sum, sum_bundlePoint, B.l_unit, Matrix.one_kronecker_one]

end Numberings

end SymPlGH.Paper.Section15Steps
