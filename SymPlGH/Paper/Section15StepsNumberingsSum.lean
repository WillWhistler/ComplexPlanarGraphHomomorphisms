module

public import SymPlGH.Paper.Section15StepsNumberingsRestriction
public import SymPlGH.Paper.Section15StepsBundlesThetaNumberings

/-!
# Section 15.11, Lemma 15.60: for numberings a bundle is the orthogonal sum of the lifts over the places

In the orthonormal coordinates `ι` of the numberings, with `D = ι ⊗ 1` on `𝒩 ⊗ X̲`:

* `slotInd`, `listGamma_eq_slotInd`: the indicator of the tuples with the label `c` at a number;
* `ι_mul_slotRight`: the merge of a label into a number, read on the numberings, is the right multiplication
  of the list algebra by the indicator, `ι R_{c,i} = R_{[c at i]} ι`;
* `numCoord_mul_numTheta`: `D Θ_c = Θ̲_c D`, the projection `Θ_c` of the numberings is the compression of the
  place projection `Θ̲_c` of the lists;
* `NumberedPart`: a lift at a place `c` with an isometry `W_c` onto `Θ̲_c (𝒩 ⊗ X̲)` carrying its left action to that of
  `𝒩` (Lemma 15.59);
* `NumberedPart.J`, `NumberedPart.J_gram`, `NumberedPart.J_range`, `NumberedPart.J_fix`, `NumberedPart.J_orth`,
  `numberedParts_sum` (Lemma 15.60): **`J_c = Dᴴ W_c` identifies the restriction `P_{X_c} X^♮_c` of the lift at `c`
  to the numberings with the part `Θ_c (𝒩 ⊗ X̲)`; the parts at two places are orthogonal and they add up to `1`:
  `𝒩 ⊗ X̲ = ⊕_c X^♮_c`**.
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

variable {F : CodeFamily Bool} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The indicator of the tuples with the label `c` at the number `i`.** -/
def slotInd (i : Fin (n + 2)) (c : F.Pt) : F.Tup sort → ℂ :=
  fun t => if (⟨sort i, t i⟩ : F.Pt) = c then 1 else 0

theorem listGamma_eq_slotInd (i : Fin (n + 2)) (s : Bool) (hs : sort i = s) (a : F.X (sort i)) :
    listGamma F sort i a = slotInd (sort := sort) i ⟨s, cast (congrArg F.X hs) a⟩ := by
  subst hs
  funext t
  simp only [listGamma, slotPoint, slotInd, cast_eq]
  by_cases h : t i = a
  · simp [h]
  · rw [if_neg h, if_neg]
    intro e
    exact h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

/-- **The merge of a label into a number, read on the numberings**: `ι R_{c,i} = R_{[c at i]} ι`, the right
multiplication of the list algebra by the indicator of the label at the number. -/
theorem ι_mul_slotRight (c : F.Pt) (i : Fin (n + 2)) :
    R.ι * R.slotRight c i = listRight F sort (slotInd i c) * R.ι := by
  obtain ⟨s, x⟩ := c
  set v := (F.slotColumn sort i s).submatrix id (fun _ : Unit => x) with hv
  have hw : R.ι * F.compSlotImage sort R ⟨s, x⟩ i = numProj R * v := by
    change R.ι * (R.ιᴴ * F.slotImageOn sort i ⟨s, x⟩) = _
    rw [slotImageOn_eq_regular, ← R.range, ← Matrix.mul_assoc, ← Matrix.mul_assoc, numProj_idem]
  have hm : F.frameMul sort * insertRightUnit v = listRight F sort (slotInd i ⟨s, x⟩) := by
    ext t b
    rw [mul_insertRightUnit_apply]
    simp only [listRight, rightMulM, Matrix.of_apply, hv, Matrix.submatrix_apply, id, slotColumn, slotInd]
  have hreg := R.frameMul_regular_right
  have hk := kron_self_mul_insertRightUnit R.ι (F.compSlotImage sort R ⟨s, x⟩ i)
  rw [hw] at hk
  calc R.ι * R.slotRight ⟨s, x⟩ i
      = R.ι * (R.ιᴴ * (F.frameMul sort * ((R.ι ⊗ₖ R.ι) * insertRightUnit (F.compSlotImage sort R ⟨s, x⟩ i)))) := by
        rw [SlotResolution.slotRight, R.compMulOf_eq]; simp only [Matrix.mul_assoc]
    _ = R.ι * (R.ιᴴ * (F.frameMul sort * (insertRightUnit (numProj R * v) * R.ι))) := by rw [hk]
    _ = numProj R * ((F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ numProj R)) *
          insertRightUnit v * R.ι) := by
        rw [← one_kron_mul_insertRightUnit]; simp only [numProj, Matrix.mul_assoc]
    _ = numProj R * (numProj R * F.frameMul sort * insertRightUnit v * R.ι) := by rw [hreg]
    _ = numProj R * (F.frameMul sort * insertRightUnit v) * R.ι := by
        simp only [← Matrix.mul_assoc]; rw [numProj_mul_ι]
    _ = listRight F sort (slotInd i ⟨s, x⟩) * R.ι := by
        rw [hm, numProj_listRight_comm, Matrix.mul_assoc, numProj_mul_ι]

variable {L : Type} [Fintype L] [DecidableEq L]

/-- **The coordinates of the numberings beside a wire**, `D = ι ⊗ 1`. -/
abbrev numCoord (L : Type) [Fintype L] [DecidableEq L] : Matrix (F.Tup sort × L) (Fin k × L) ℂ :=
  R.ι ⊗ₖ (1 : Matrix L L ℂ)

theorem numCoord_iso : (numCoord R L)ᴴ * numCoord R L = 1 := by
  rw [numCoord, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem numCoord_range : numCoord R L * (numCoord R L)ᴴ = numProj R ⊗ₖ (1 : Matrix L L ℂ) := by
  rw [numCoord, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The projection `Θ_c` of the numberings is the compression of the place projection of the lists**:
`D Θ_c = Θ̲_c D`, `c = (𝔩, 𝔯)`. -/
theorem numCoord_mul_numTheta (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
    (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true) :
    numCoord R L * numTheta R B l r = bundleTheta sort l r hl hr B * numCoord R L := by
  have term : ∀ (a : F.X false) (b : F.X true),
      numCoord R L * ((R.slotRight ⟨true, b⟩ r * R.slotRight ⟨false, a⟩ l) ⊗ₖ B.l (bundlePoint a b)) =
        (listRight F sort (F.frameProd sort (slotInd l ⟨false, a⟩) (slotInd r ⟨true, b⟩)) ⊗ₖ
          B.l (bundlePoint a b)) * numCoord R L := by
    intro a b
    rw [numCoord, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, ι_mul_slotRight, Matrix.mul_assoc, ι_mul_slotRight, ← Matrix.mul_assoc, listRight_mul]
  rw [numTheta, Matrix.mul_sum]
  simp only [Matrix.mul_sum, term]
  unfold bundleTheta
  rw [Matrix.sum_mul]
  refine (Fintype.sum_equiv (Equiv.cast (congrArg F.X hl)) _ _ fun a => ?_).symm
  rw [Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.cast (congrArg F.X hr)) _ _ fun b => ?_
  simp only [Equiv.cast_apply]
  rw [place, listGamma_eq_slotInd l false hl, listGamma_eq_slotInd r true hr]

/-- **The place projection of the numberings**, `c = (𝔩, 𝔯)`, for the labels `a` of the rows and `b` of the columns:
`R_{b,𝔯} R_{a,𝔩}` on the coordinates of the numberings. -/
def numPlace (a : F.X false) (b : F.X true) (l r : Fin (n + 2)) : Matrix (Fin k) (Fin k) ℂ :=
  R.slotRight ⟨true, b⟩ r * R.slotRight ⟨false, a⟩ l

/-- **The place projection of the numberings is the restriction of the place projection of the lists**:
`ι p^{num}_c = R_{p_c} ι`, `p_c` the place of the labels `a`, `b` at `𝔩`, `𝔯`. -/
theorem ι_mul_numPlace (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true) (a : F.X (sort l))
    (b : F.X (sort r)) :
    R.ι * numPlace R (cast (congrArg F.X hl) a) (cast (congrArg F.X hr) b) l r =
      listRight F sort (place F sort l r a b) * R.ι := by
  rw [numPlace, ← Matrix.mul_assoc, ι_mul_slotRight, Matrix.mul_assoc, ι_mul_slotRight, ← Matrix.mul_assoc,
    ← listRight_mul, place, listGamma_eq_slotInd l false hl, listGamma_eq_slotInd r true hr]

theorem numPlace_mul (hM : MixedLiteral F) (a : F.X false) (b : F.X true) (l r l' r' : Fin (n + 2)) :
    numPlace R a b l r * numPlace R a b l' r' =
      R.slotRight ⟨true, b⟩ r * R.slotRight ⟨true, b⟩ r' * (R.slotRight ⟨false, a⟩ l * R.slotRight ⟨false, a⟩ l') := by
  rw [numPlace, numPlace, Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotRight ⟨false, a⟩ l),
    slotRight_comm_mixed R hM a b l r']
  simp only [Matrix.mul_assoc]

/-- **For numberings the place projections are orthogonal**, `p_c p_{c'} = 0` for `c ≠ c'`. -/
theorem numPlace_orth (hM : MixedLiteral F) (full : Fintype.card F.Pt = n + 2) (a : F.X false) (b : F.X true)
    (l r l' r' : Fin (n + 2)) (h : (l, r) ≠ (l', r')) : numPlace R a b l r * numPlace R a b l' r' = 0 := by
  rw [numPlace_mul R hM]
  by_cases hl : l = l'
  · have hr : r ≠ r' := fun hr => h (by rw [hl, hr])
    rw [slotRight_mul_point R full _ r r' hr, Matrix.zero_mul]
  · rw [slotRight_mul_point R full _ l l' hl, Matrix.mul_zero]

/-- **Each place projection of the numberings is an orthogonal projection.** -/
theorem numPlace_idem (hM : MixedLiteral F) (a : F.X false) (b : F.X true) (l r : Fin (n + 2)) :
    numPlace R a b l r * numPlace R a b l r = numPlace R a b l r := by
  rw [numPlace_mul R hM, slotRight_idem, slotRight_idem, numPlace]

theorem numPlace_herm (hM : MixedLiteral F) (a : F.X false) (b : F.X true) (l r : Fin (n + 2)) :
    (numPlace R a b l r)ᴴ = numPlace R a b l r := by
  rw [numPlace, Matrix.conjTranspose_mul, R.slotRight_herm, R.slotRight_herm, slotRight_comm_mixed R hM]

/-- **For numberings the place projections add up to `1`**, the sum over the places. -/
theorem numPlace_sum (full : Fintype.card F.Pt = n + 2) (a : F.X false) (b : F.X true) :
    ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
      numPlace R a b l r = 1 := by
  simp only [numPlace, ← Finset.mul_sum, ← Finset.sum_mul, sum_slotRight_filter R full, Matrix.one_mul]

/-- **A lift at a place `c = (𝔩, 𝔯)` identified with the part of the bundle at `c`** (Lemma 15.59): a bimodule wire
with an isometry `W_c` onto `Θ̲_c (𝒩 ⊗ X̲)` that carries its left action to the left action of `𝒩`. -/
structure NumberedPart (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)
    (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true) where
  Lc : Type
  [fin : Fintype Lc]
  [dec : DecidableEq Lc]
  bim : BimoduleWire (F.frameMul sort) (F.frameUnit sort) Lc
  W : Matrix (F.Tup sort × L) Lc ℂ
  iso : Wᴴ * W = 1
  range : W * Wᴴ = bundleTheta sort l r hl hr B
  left : ∀ η, W * bim.l η = adjLeft (Y := L) F sort η * W

attribute [instance] NumberedPart.fin NumberedPart.dec

variable {R} {B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L}
  {l r : Fin (n + 2)} {hl : sort l = false} {hr : sort r = true}

/-- **The identification of the restriction of the lift at `c` to the numberings with the part `Θ_c`**,
`J_c = Dᴴ W_c`. -/
def NumberedPart.J (Wc : NumberedPart B l r hl hr) (R : F.SlotResolution sort k) : Matrix (Fin k × L) Wc.Lc ℂ :=
  (numCoord R L)ᴴ * Wc.W

/-- `J_cᴴ J_c = P_{X_c}`: the source of `J_c` is the restriction of the lift to the numberings. -/
theorem NumberedPart.J_gram (Wc : NumberedPart B l r hl hr) :
    (Wc.J R)ᴴ * Wc.J R = Wc.bim.l (numUnit R) := by
  rw [NumberedPart.J, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc
    (numCoord R L), numCoord_range, ← adjLeft_numUnit R, ← Wc.left, ← Matrix.mul_assoc, Wc.iso, Matrix.one_mul]

/-- `J_c J_cᴴ = Θ_c`: the range of `J_c` is the part of `𝒩 ⊗ X̲` at `c` for the numberings. -/
theorem NumberedPart.J_range (Wc : NumberedPart B l r hl hr) :
    Wc.J R * (Wc.J R)ᴴ = numTheta R B l r := by
  rw [NumberedPart.J, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.W,
    Wc.range, ← numCoord_mul_numTheta R B l r hl hr, ← Matrix.mul_assoc, numCoord_iso, Matrix.one_mul]

/-- `J_c P_{X_c} = J_c`. -/
theorem NumberedPart.J_fix (Wc : NumberedPart B l r hl hr) :
    Wc.J R * Wc.bim.l (numUnit R) = Wc.J R := by
  have hD : (numCoord R L)ᴴ * (numProj R ⊗ₖ (1 : Matrix L L ℂ)) = (numCoord R L)ᴴ := by
    rw [numCoord, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, numProj,
      ← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  rw [NumberedPart.J, Matrix.mul_assoc, Wc.left, adjLeft_numUnit, ← Matrix.mul_assoc, hD]

/-- `Θ_c J_c = J_c`. -/
theorem NumberedPart.numTheta_mul_J (Wc : NumberedPart B l r hl hr) :
    numTheta R B l r * Wc.J R = Wc.J R := by
  rw [← Wc.J_range, Matrix.mul_assoc, Wc.J_gram, Wc.J_fix]

/-- **Lemma 15.60: the parts at two different places are orthogonal**, `J_cᴴ J_{c'} = 0`. -/
theorem NumberedPart.J_orth (hM : MixedLiteral F) (full : Fintype.card F.Pt = n + 2) {l' r' : Fin (n + 2)}
    {hl' : sort l' = false} {hr' : sort r' = true} (Wc : NumberedPart B l r hl hr) (Wc' : NumberedPart B l' r' hl' hr')
    (h : (l, r) ≠ (l', r')) : (Wc.J R)ᴴ * Wc'.J R = 0 := by
  rw [← Wc.numTheta_mul_J, ← Wc'.numTheta_mul_J, conjTranspose_mul, numTheta_herm R B hM, Matrix.mul_assoc,
    ← Matrix.mul_assoc (numTheta R B l r), numTheta_orth R B hM full l r l' r' h, Matrix.zero_mul, Matrix.mul_zero]

/-- **Lemma 15.60: with a numbering adjoined, a bundle is the orthogonal sum, over the places, of the lifts**:
`∑_c J_c J_cᴴ = 1` on `𝒩 ⊗ X̲`, each `J_c` an isometry from the restriction of the lift at `c` onto `Θ_c (𝒩 ⊗ X̲)`. -/
theorem numberedParts_sum (full : Fintype.card F.Pt = n + 2)
    (Wf : ∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true), NumberedPart B l r hl hr) :
    ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
      (if hl : sort l = false then if hr : sort r = true then
        (Wf l r hl hr).J R * ((Wf l r hl hr).J R)ᴴ else 0 else 0) = 1 := by
  rw [← numTheta_sum R B full]
  refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_filter] at hl hr
  simp only [hl.2, hr.2, ↓reduceDIte]
  rw [NumberedPart.J_range]

end SymPlGH.Paper.Section15Steps
