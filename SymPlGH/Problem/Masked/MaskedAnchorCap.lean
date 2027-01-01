module

public import SymPlGH.Problem.Masked.MaskedNeutralCable

/-!
# The anchor cap of the masked neutral passage

The fixed code point reads squared moduli of the original charged
blocks. Their resolution gives unit row sums. On the mask class,
the normalized Hadamard column makes every unequal code block
vanish at the anchor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} (C : MaskedHadamardClassNumbering H S)

abbrev MaskedAnchorCap.Code := Fin (Fintype.card I / S.card)
open MaskedAnchorCap

/-- The real binary table at the distinguished copied code point. -/
def anchorCap : Matrix I I ℝ := Matrix.of fun a b =>
  ∑ j : Code (I := I) (S := S), Complex.normSq (passageBlock C.chargedPassage j C.referenceClass a b)

/-- The anchor cap entry at `(a, b)` equals the neutral passage block between the reference class
    and itself at `(a, b)`. -/
theorem anchorCap_read (a b : I) : (C.anchorCap a b : ℂ) =
    passageBlock C.neutralPassage C.referenceClass C.referenceClass a b := by
  change (↑(∑ j : Code (I := I) (S := S), Complex.normSq (C.compressedBalancedMap a b C.referenceClass j)) : ℂ) =
    (C.compressedBalancedMap a b * (C.compressedBalancedMap a b)ᴴ) C.referenceClass C.referenceClass
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,mul_comm]

/-- The anchor cap is nonnegative. -/
theorem anchorCap_nonneg (a b : I) : 0 ≤ C.anchorCap a b := by
  change 0 ≤ ∑ j, Complex.normSq (passageBlock C.chargedPassage j C.referenceClass a b)
  exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (passageBlock C.chargedPassage j C.referenceClass a b))

variable (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)

include F hadamard in
/-- Each row sums to the diagonal entry of the charged block resolution. -/
theorem anchorCap_rowSum (a : I) : ∑ b, C.anchorCap a b = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [anchorCap,Matrix.of_apply,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]
  rw [Finset.sum_comm]
  let B (j : Code (I := I) (S := S)) := passageBlock C.chargedPassage j C.referenceClass
  have square (j : Code (I := I) (S := S)) : (B j * (B j)ᴴ) a a = B j a a := by
    rw [show (B j)ᴴ = B j from C.chargedPassage_block_hermitian F hadamard C.referenceClass j]
    have idempotent := C.chargedPassage_outputProduct F hadamard C.referenceClass j j
    have entry := congrFun (congrFun idempotent a) a
    simpa only [B,ite_true] using entry
  have value (j : Code (I := I) (S := S)) :
      (∑ b, star (B j a b) * B j a b) = B j a a := by
    rw [← square j,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,mul_comm]
  have sum := congrFun (congrFun (C.chargedPassage_outputSum F hadamard C.referenceClass) a) a
  simpa only [Matrix.sum_apply,Matrix.one_apply_eq,← Complex.star_def,B,← value] using sum

include F hadamard in
/-- Some charged block has a nonzero diagonal entry at each colour. -/
theorem anchorCap_diagonal_ne_zero (a : I) : C.anchorCap a a ≠ 0 := by
  let B (j : Code (I := I) (S := S)) := passageBlock C.chargedPassage j C.referenceClass
  have sum := congrFun (congrFun (C.chargedPassage_outputSum F hadamard C.referenceClass) a) a
  have live : ∃ j, B j a a ≠ 0 := by
    by_contra! zero
    simp only [Matrix.sum_apply, Matrix.one_apply_eq, show ∀ j,
        passageBlock C.chargedPassage j C.referenceClass a a = 0 from zero,
      Finset.sum_const_zero,zero_ne_one] at sum
  obtain ⟨j,nonzero⟩ := live
  have positive : 0 < ∑ k, Complex.normSq (B k a a) := Finset.sum_pos'
    (fun k _ => Complex.normSq_nonneg (B k a a)) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr nonzero⟩
  exact positive.ne'

omit [Fintype I] [DecidableEq I] in
private theorem overlap_at_normalizedColumn {D : Type} [Fintype D] [DecidableEq D]
    (K : Matrix D D ℂ) (hadamard : K.IsHadamard) (r i j : D) (unit : ∀ x, K x r = 1)
    (other : j ≠ i) : hadamardCodeOverlap K i j r () = 0 := by
  have orthogonal := congrFun (congrFun hadamard.conjTranspose_mul j) i
  have sum : (∑ x, K x i * star (K x j)) = 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,
      Matrix.one_apply_ne other,smul_zero,mul_comm] using orthogonal
  simp only [hadamardCodeOverlap,hadamardCodeRatio,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.of_apply,unit,star_one,one_mul,sum,mul_zero]

omit [Fintype I] [DecidableEq I] in
private theorem overlap_at_inputColumn {D : Type} [Fintype D] [DecidableEq D]
    (K : Matrix D D ℂ) (hadamard : K.IsHadamard) (r i j : D) (unit : ∀ x, K x r = 1)
    (off : j ≠ r) : hadamardCodeOverlap K i j i () = 0 := by
  have orthogonal := congrFun (congrFun hadamard.conjTranspose_mul j) r
  have sum : (∑ x, star (K x j)) = 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,unit,mul_one,Matrix.smul_apply,
      Matrix.one_apply_ne off,smul_zero] using orthogonal
  have simplify (x : D) : star (K x i) * (K x i * star (K x j)) = star (K x j) := by
    rw [← mul_assoc,Unitary.star_mul_self_of_mem (hadamard.apply_mem x i),one_mul]
  simp only [hadamardCodeOverlap,hadamardCodeRatio,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.of_apply,simplify,sum,mul_zero]

omit [Fintype I] [DecidableEq I] in
private theorem overlap_of_unitOutput {D : Type} [Fintype D] [DecidableEq D]
    (K : Matrix D D ℂ) (hadamard : K.IsHadamard) (r i c : D) (unit : ∀ x, K x r = 1)
    (off : c ≠ i) : hadamardCodeOverlap K i r c () = 0 := by
  have orthogonal := congrFun (congrFun hadamard.conjTranspose_mul c) i
  have sum : (∑ x, star (K x c) * K x i) = 0 := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,
      Matrix.one_apply_ne off,smul_zero] using orthogonal
  simp only [hadamardCodeOverlap,hadamardCodeRatio,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.of_apply,unit,star_one,mul_one,sum,mul_zero]

include F hadamard in
private theorem chargedColumn_zero_of_overlap (i j : Code (I := I) (S := S)) (a b : I)
    (zero : ∀ l : S, hadamardCodeOverlap (F.rowFactor l) i j (C.column b).1 () = 0) :
        passageBlock C.chargedPassage j i a b = 0 := by
  let r := (C.column b).1
  let d := (C.column b).2
  let M := doubleHadamardColumnChart F.columnFactor
  let W := Matrix.blockDiagonal (fun t : S =>
    hadamardCodeOverlap (F.rowFactor t) i j * (hadamardCodeOverlap (F.rowFactor t) i j)ᴴ)
  have atColour : C.column b = (r,d) := Prod.ext rfl rfl
  have zeroColumn (x : Code (I := I) (S := S) × S) (t : S) : W x (r,t) = 0 := by
    simp only [W,Matrix.blockDiagonal_apply]
    split
    · simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, show ∀ l,
        hadamardCodeOverlap (F.rowFactor l) i j r () = 0 from zero,
        star_zero,mul_zero]
    · rfl
  have vanished (x : Code (I := I) (S := S) × S) : (W * M) x (r,d) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    rcases y with ⟨k,t⟩
    by_cases same : k = r
    · subst k
      rw [zeroColumn,zero_mul]
    · have zero : M (k,t) (r,d) = 0 := by
        simp only [M,doubleHadamardColumnChart,Matrix.of_apply,same,ite_false]
      rw [zero,mul_zero]
  rw [C.chargedPassage_block F hadamard,Matrix.submatrix_apply,atColour]
  change (Mᴴ * W * M) (C.column a) (r,d) = 0
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [vanished,mul_zero,Finset.sum_const_zero]

include F hadamard in
private theorem charged_column_at_mask_zero (i j : Code (I := I) (S := S)) (off : j ≠ i)
    (a b : I) (inMask : b ∈ S) : passageBlock C.chargedPassage j i a b = 0 :=
  C.chargedColumn_zero_of_overlap F hadamard i j a b (fun l => by
    rw [(C.maskClass b).mpr inMask]
    exact overlap_at_normalizedColumn (F.rowFactor l) (F.rowHadamard l) C.referenceClass i j (F.anchor l) off)

include F hadamard in
private theorem chargedColumn_at_matchingClass (a b : I) (j : Code (I := I) (S := S)) :
    passageBlock C.chargedPassage j (C.column b).1 a b =
      if j = C.referenceClass then (1 : Matrix I I ℂ) a b else 0 := by
  let i := (C.column b).1
  let r := C.referenceClass
  have offClass (b' : Code (I := I) (S := S)) (off : b' ≠ r) :
      passageBlock C.chargedPassage b' i a b = 0 :=
    C.chargedColumn_zero_of_overlap F hadamard i b' a b (fun l =>
      overlap_at_inputColumn (F.rowFactor l) (F.rowHadamard l) r i b' (F.anchor l) off)
  change passageBlock C.chargedPassage j i a b = if j = r then _ else 0
  by_cases same : j = r
  · subst j
    rw [ite_eq_left rfl]
    have total := congrFun (congrFun (C.chargedPassage_outputSum F hadamard i) a) b
    rw [Matrix.sum_apply,Finset.sum_eq_single r] at total
    · exact total
    · intro j _ off
      exact offClass j off
    · simp
  · rw [ite_eq_right same]
    exact offClass j same

include F hadamard in
/-- On a carrier colour of class `i`, the matching code colour
passes the neutral cable with both original coordinates fixed. -/
theorem neutralPassage_at_matchingClass (a b : I) (j : Code (I := I) (S := S)) :
    passageBlock C.neutralPassage j (C.column b).1 a b =
      if j = (C.column b).1 then (1 : Matrix I I ℂ) a b else 0 := by
  let i := (C.column b).1
  let r := C.referenceClass
  let B := C.compressedBalancedMap a b
  have forward (k : Code (I := I) (S := S)) : B i k = if k = r then (1 : Matrix I I ℂ) a b else 0 :=
    C.chargedColumn_at_matchingClass F hadamard a b k
  have returnEntry : B j r = if j = i then (1 : Matrix I I ℂ) a b else 0 := by
    by_cases same : j = i
    · subst j
      rw [forward,ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right same]
      exact C.chargedColumn_zero_of_overlap F hadamard j r a b (fun l =>
        overlap_of_unitOutput (F.rowFactor l) (F.rowHadamard l) r j i (F.anchor l) (Ne.symm same))
  change (B * Bᴴ) i j = if j = i then (1 : Matrix I I ℂ) a b else 0
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,forward,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,returnEntry]
  by_cases matchCode : j = i <;> by_cases same : a = b <;> simp [matchCode,same,Matrix.one_apply]

include F hadamard in
/-- Every original colour of the mask passes each code vector
at the original charged cut. -/
theorem chargedPassage_at_mask (i j : Code (I := I) (S := S)) (a b : I) (inMask : b ∈ S) :
    passageBlock C.chargedPassage j i a b = if j = i then (1 : Matrix I I ℂ) a b else 0 := by
  by_cases same : j = i
  · subst j
    rw [ite_eq_left rfl]
    have total := congrFun (congrFun (C.chargedPassage_outputSum F hadamard i) a) b
    rw [Matrix.sum_apply,Finset.sum_eq_single i] at total
    · exact total
    · intro j _ off
      exact C.charged_column_at_mask_zero F hadamard i j off a b inMask
    · simp
  · rw [ite_eq_right same]
    exact C.charged_column_at_mask_zero F hadamard i j same a b inMask

include F hadamard in
/-- A colour in the mask supplies an actual unit diagonal entry
for the positive-power calibration. -/
theorem anchorCap_at_mask (a : I) (inMask : a ∈ S) : C.anchorCap a a = 1 := by
  let r := C.referenceClass
  change (∑ j, Complex.normSq (passageBlock C.chargedPassage j r a a)) = 1
  have entry (j : Code (I := I) (S := S)) : passageBlock C.chargedPassage j r a a =
      if j = r then 1 else 0 := by
    rw [C.chargedPassage_at_mask F hadamard r j a a inMask,Matrix.one_apply_eq]
  rw [Finset.sum_eq_single r]
  · rw [entry,ite_eq_left rfl,Complex.normSq_one]
  · intro j _ off
    rw [entry,ite_eq_right off,Complex.normSq_zero]
  · simp

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
