module

public import SymPlGH.Problem.Balanced.BalancedSupportPreservation
public import SymPlGH.Problem.Masked.MaskedDoubleHadamardForm

/-!
# Fine and outer classes of a double Hadamard form

The image of a vector supported on the reference class has constant
support along each fine row class. If the opposite mask is a union of
those classes, the opposite outer partition coarsens the fine one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {H : Matrix I I ℂ} {S : Finset I} {C : MaskedHadamardClassNumbering H S}
  (F : MaskedDoubleHadamardForm C)

include F

/-- The row gauge is the only change in the image of a masked vector
between two rows in the same fine class. -/
theorem mulVec_eq_of_same_fineClass (hadamard : H.IsHadamard)
    (w : I → ℂ) (supported : ∀ i ∉ S, w i = 0)
    {a b : I} (same : (C.row a).2 = (C.row b).2) :
    (H *ᵥ w) a = (H a C.anchor.val * star (H b C.anchor.val)) * (H *ᵥ w) b := by
  have entry (x i : I) (inMask : i ∈ S) :
      H x i = H x C.anchor.val * F.columnFactor C.referenceClass (C.row x).2 (C.column i).2 := by
    rw [F.exactValue x i,(C.maskClass i).mpr inMask,F.anchor,one_mul]
  simp only [Matrix.mulVec_apply,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases inMask : i ∈ S
  · change H a i * w i = (H a C.anchor.val * star (H b C.anchor.val)) * (H b i * w i)
    rw [entry a i inMask,entry b i inMask,same]
    calc
      _ = (H a C.anchor.val * F.columnFactor C.referenceClass (C.row b).2 (C.column i).2) * w i *
          ((star (H b C.anchor.val)) * H b C.anchor.val) := by
        rw [Unitary.star_mul_self_of_mem (hadamard.apply_mem b C.anchor.val),mul_one]
      _ = _ := by ring
  · simp [supported i inMask]

/-- The support of the image is a union of entire fine row classes. -/
theorem mulVec_support_of_same_fineClass (hadamard : H.IsHadamard)
    (w : I → ℂ) (supported : ∀ i ∉ S, w i = 0)
    {a b : I} (same : (C.row a).2 = (C.row b).2) :
    (H *ᵥ w) a ≠ 0 ↔ (H *ᵥ w) b ≠ 0 := by
  have live (x : I) : H x C.anchor.val ≠ 0 := by
    intro zero
    have unit := Unitary.mul_star_self_of_mem (hadamard.apply_mem x C.anchor.val)
    rw [zero,zero_mul] at unit
    exact zero_ne_one unit
  rw [F.mulVec_eq_of_same_fineClass hadamard w supported same,mul_ne_zero_iff]
  exact and_iff_right (mul_ne_zero (live a) (star_ne_zero.mpr (live b)))

private theorem balancedRows_zero_across_fineClasses
    {x y a b : I} (same : (C.row x).2 = (C.row y).2) (different : (C.row a).2 ≠ (C.row b).2) :
    balancedCorrelation Hᵀ x a y b = 0 := by
  let U := Fin (Fintype.card I / S.card)
  let col (u : U) (v : S) := C.column.symm (u,v)
  let coefficient (j : U) :=
    H x C.anchor.val * H a C.anchor.val * star (H y C.anchor.val) * star (H b C.anchor.val) *
      (F.rowFactor (C.row y).2 (C.row x).1 j * F.rowFactor (C.row a).2 (C.row a).1 j *
        star (F.rowFactor (C.row y).2 (C.row y).1 j) * star (F.rowFactor (C.row b).2 (C.row b).1 j))
  have term (j : U) (k : S) :
      H x (col j k) * H a (col j k) * star (H y (col j k)) * star (H b (col j k)) =
        coefficient j * (F.columnFactor j (C.row a).2 k * star (F.columnFactor j (C.row b).2 k)) := by
    have colRead : C.column (col j k) = (j,k) := C.column.apply_symm_apply (j,k)
    have unit : F.columnFactor j (C.row y).2 k * star (F.columnFactor j (C.row y).2 k) = 1 :=
      Unitary.mul_star_self_of_mem ((F.columnHadamard j).apply_mem _ _)
    rw [F.exactValue x (col j k),F.exactValue a (col j k),
      F.exactValue y (col j k),F.exactValue b (col j k),colRead,same]
    simp only [star_mul]
    calc
      _ = (F.columnFactor j (C.row y).2 k * star (F.columnFactor j (C.row y).2 k)) *
        (coefficient j * (F.columnFactor j (C.row a).2 k * star (F.columnFactor j (C.row b).2 k))) := by
        dsimp only [coefficient]
        ring
      _ = _ := by rw [unit,one_mul]
  have orthogonal (j : U) :
      ∑ k : S, F.columnFactor j (C.row a).2 k * star (F.columnFactor j (C.row b).2 k) = 0 := by
    change (F.columnFactor j * (F.columnFactor j)ᴴ) (C.row a).2 (C.row b).2 = 0
    rw [(F.columnHadamard j).mul_conjTranspose,Matrix.smul_apply,Matrix.one_apply]
    simp [different]
  unfold balancedCorrelation
  simp only [Matrix.transpose_apply,← Equiv.sum_comp C.column.symm,Fintype.sum_prod_type]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j _
  change (∑ k : S, H x (col j k) * H a (col j k) * star (H y (col j k)) * star (H b (col j k))) = _
  simp only [term,← Finset.mul_sum,orthogonal,mul_zero]

/-- Every fine row class lies in one opposite outer class as soon as
the opposite mask is a union of fine row classes. The off-mask
correlations vanish by orthogonality of a single Hadamard factor. -/
theorem fineClass_le_transposeOuterClass (hadamard : H.IsHadamard)
    {T : Finset I} (A : MaskedHadamardClassNumbering Hᵀ T)
    (maskUnion : ∀ x y, (C.row x).2 = (C.row y).2 → (x ∈ T ↔ y ∈ T))
    {x y : I} (same : (C.row x).2 = (C.row y).2) :
    (A.column x).1 = (A.column y).1 := by
  have cardLive : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨A.anchor.val,A.anchor.property⟩).ne'
  have maximal := (balancedClassCorrelation_eq_card_iff Hᵀ hadamard.transpose T x y).mpr
    (fun a active b off => F.balancedRows_zero_across_fineClasses same
      (fun sameFine => off ((maskUnion a b sameFine).mp active)))
  have value : balancedClassMean Hᵀ T x y = (T.card : ℂ)⁻¹ := by
    change ((T.card : ℂ)⁻¹)^2 * balancedClassCorrelation Hᵀ T x y = _
    rw [maximal,pow_two,mul_assoc,inv_mul_cancel₀ cardLive,mul_one]
  by_contra different
  simp only [A.projection,different,ite_false] at value
  exact inv_ne_zero cardLive value.symm

/-- A vector and its image give the opposite fine-class support
conditions and both refinements. The conjugate image supplies the
reverse direction by the exact Hadamard Gram law. -/
theorem pair_classRefinement (hadamard : H.IsHadamard)
    {T : Finset I} {A : MaskedHadamardClassNumbering Hᵀ T}
    (G : MaskedDoubleHadamardForm A) (w : I → ℂ)
    (rightSupport : ∀ i, w i ≠ 0 ↔ i ∈ S)
    (leftSupport : ∀ i, (H *ᵥ w) i ≠ 0 ↔ i ∈ T) :
    (∀ a b, (C.row a).2 = (C.row b).2 → (a ∈ T ↔ b ∈ T)) ∧
      (∀ a b, (A.row a).2 = (A.row b).2 → (a ∈ S ↔ b ∈ S)) ∧
      (∀ a b, (C.row a).2 = (C.row b).2 → (A.column a).1 = (A.column b).1) ∧
      (∀ a b, (A.row a).2 = (A.row b).2 → (C.column a).1 = (C.column b).1) := by
  let v := star (H *ᵥ w)
  have recover : Hᵀ *ᵥ v = (Fintype.card I : ℂ) • star w := by
    rw [show v = star (H *ᵥ w) from rfl,Matrix.mulVec_transpose,Matrix.star_mulVec,Matrix.vecMul_vecMul,
      hadamard.conjTranspose_mul,Matrix.vecMul_smul,Matrix.vecMul_one]
  have vSupport (i : I) : v i ≠ 0 ↔ i ∈ T :=
    star_ne_zero.trans (leftSupport i)
  have cardLive : (Fintype.card I : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨C.anchor.val⟩).ne'
  have recoverSupport (i : I) : (Hᵀ *ᵥ v) i ≠ 0 ↔ i ∈ S := by
    rw [recover,Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff,Pi.star_apply,star_ne_zero,
      rightSupport,and_iff_right cardLive]
  have onRight (i : I) (off : i ∉ S) : w i = 0 := by
    by_contra live
    exact off ((rightSupport i).mp live)
  have onLeft (i : I) (off : i ∉ T) : v i = 0 := by
    by_contra live
    exact off ((vSupport i).mp live)
  have unionLeft (a b : I) (same : (C.row a).2 = (C.row b).2) : a ∈ T ↔ b ∈ T :=
    (leftSupport a).symm.trans ((F.mulVec_support_of_same_fineClass hadamard w onRight same).trans (leftSupport b))
  have unionRight (a b : I) (same : (A.row a).2 = (A.row b).2) : a ∈ S ↔ b ∈ S :=
    (recoverSupport a).symm.trans ((G.mulVec_support_of_same_fineClass hadamard.transpose v onLeft same).trans
      (recoverSupport b))
  exact ⟨unionLeft,unionRight,fun _ _ same => F.fineClass_le_transposeOuterClass hadamard A unionLeft same,
    fun _ _ same => G.fineClass_le_transposeOuterClass hadamard.transpose C unionRight same⟩

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {H B : Matrix I I ℂ}
  {S T : Finset I} (C : MaskedHadamardClassNumbering H S) (A : MaskedHadamardClassNumbering B T)

abbrev Width_maskedHadamardClassRefinement (U : Finset I) := Fin (Fintype.card I / U.card)

/-- The outer class of a fine row class, read on its reference row. -/
def outerOfFine (l : S) : Width_maskedHadamardClassRefinement T :=
  (A.column (C.row.symm (C.referenceClass,l))).1

/-- The outer class of a fine row class is the outer class of the column. -/
theorem outerOfFine_read
    (refines : ∀ a b, (C.row a).2 = (C.row b).2 → (A.column a).1 = (A.column b).1)
    (a : I) :
    C.outerOfFine A (C.row a).2 = (A.column a).1 := by
  apply refines
  rw [C.row.apply_symm_apply]

/-- The number of fine classes inside an opposite outer class
times the fine width is the full size of that outer class. -/
theorem card_outerOfFine_fibre
    (refines : ∀ a b, (C.row a).2 = (C.row b).2 → (A.column a).1 = (A.column b).1)
    (j : Width_maskedHadamardClassRefinement T) :
    Fintype.card (Width_maskedHadamardClassRefinement S) * Fintype.card {l : S // C.outerOfFine A l = j} = T.card := by
  let e : {a : I // (A.column a).1 = j} ≃ Width_maskedHadamardClassRefinement S × {l : S // C.outerOfFine A l = j} :=
    { toFun := fun a => ((C.row a.val).1,⟨(C.row a.val).2,
        (C.outerOfFine_read A refines a.val).trans a.property⟩)
      invFun := fun x => ⟨C.row.symm (x.1,x.2.val),by
        rw [← C.outerOfFine_read A refines, C.row.apply_symm_apply]
        exact x.2.property⟩
      left_inv := fun a => Subtype.ext (C.row.symm_apply_apply a.val)
      right_inv := fun x => by
        apply Prod.ext
        · change (C.row (C.row.symm (x.1,x.2.val))).1 = x.1
          exact congrArg (fun z : Width_maskedHadamardClassRefinement S × S => z.1) (C.row.apply_symm_apply (x.1,x.2.val))
        · apply Subtype.ext
          change (C.row (C.row.symm (x.1,x.2.val))).2 = x.2.val
          exact congrArg (fun z : Width_maskedHadamardClassRefinement S × S => z.2) (C.row.apply_symm_apply (x.1,x.2.val)) }
  let count : {a : I // (A.column a).1 = j} ≃ T :=
    { toFun := fun a => (A.column a.val).2
      invFun := fun t => ⟨A.column.symm (j,t),congrArg Prod.fst (A.column.apply_symm_apply (j,t))⟩
      left_inv := fun a => Subtype.ext (A.column.injective
        ((A.column.apply_symm_apply (j,(A.column a.val).2)).trans
          (Prod.ext a.property.symm rfl)))
      right_inv := fun t => congrArg Prod.snd (A.column.apply_symm_apply (j,t)) }
  rw [← Fintype.card_prod,← Fintype.card_congr e,Fintype.card_congr count,Fintype.card_coe]

/-- Both fine refinements have the same number of classes per
outer class, regardless of the two selected outer labels. -/
theorem paired_card_outerOfFine_fibre
    (refines : ∀ a b, (C.row a).2 = (C.row b).2 → (A.column a).1 = (A.column b).1)
    (opposite : ∀ a b, (A.row a).2 = (A.row b).2 → (C.column a).1 = (C.column b).1)
    (j : Width_maskedHadamardClassRefinement T) (k : Width_maskedHadamardClassRefinement S) :
    Fintype.card {l : S // C.outerOfFine A l = j} =
      Fintype.card {m : T // A.outerOfFine C m = k} := by
  let p := Fintype.card (Width_maskedHadamardClassRefinement S)
  let r := Fintype.card (Width_maskedHadamardClassRefinement T)
  have pPositive : 0 < p := Fintype.card_pos_iff.mpr ⟨C.referenceClass⟩
  have rPositive : 0 < r := Fintype.card_pos_iff.mpr ⟨A.referenceClass⟩
  have degreeS : Fintype.card I = p * S.card := by
    rw [Fintype.card_congr C.column,Fintype.card_prod,Fintype.card_coe]
  have degreeT : Fintype.card I = r * T.card := by
    rw [Fintype.card_congr A.column,Fintype.card_prod,Fintype.card_coe]
  have left : p * Fintype.card {l : S // C.outerOfFine A l = j} = T.card :=
    C.card_outerOfFine_fibre A refines j
  have right : r * Fintype.card {m : T // A.outerOfFine C m = k} = S.card :=
    A.card_outerOfFine_fibre C opposite k
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos rPositive pPositive)
  calc
    _ = r * T.card := by rw [Nat.mul_assoc,left]
    _ = p * S.card := degreeT.symm.trans degreeS
    _ = p * (r * Fintype.card {m : T // A.outerOfFine C m = k}) := congrArg (p * ·) right.symm
    _ = _ := by ac_rfl

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering
