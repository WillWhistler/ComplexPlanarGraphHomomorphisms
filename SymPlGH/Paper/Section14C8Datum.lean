module

public import SymPlGH.Paper.Section14C8Classes
public import SymPlGH.Paper.Section14LeafF8Datum

/-!
# A framed datum of the matrix `C₈`

Section 14, the worked instance "The matrix `C₈` on two parallel edges": the bipartite form of the twinned matrix of
order eight, `C = C₈` with the weight `1` at the even degree classes and `0` at the odd ones on each side, the period
`4`. This file builds the framed product datum of the instance:

* the field (`exists_c8_field`): an exact field with `i`, a conjugation compatible with the embedding in `ℂ`, and the
  roots `√n`, `n ≤ 64`;
* the datum (`frameOf`): the block `C₈(x, x') = i^{f(x)+f(x')+β(x,x')}`, one field `1` on each shore of grade `0`
  modulo `2`, unit gauges and framed orders `2`; both field lists are constant `1` (`leftField_eq_one`,
  `rightField_eq_one`);
* `embed_frameOf_block`: the block read in `ℂ` is `C₈` (`ExamplesC8.c8`, read through `GaussianInt.toComplex`);
* `c8_isHadamard`: `C₈` is a complex Hadamard matrix;
* `frameOf_isEvenDatum`: the datum is even at the entry period `4`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.LeafF8Datum
open SymPlGH.Paper.OrderEight (exponent)

local notation "toC" => GaussianInt.toComplex

/-! ## `C₈` in `ℂ` -/

/-- `C₈` read in `ℂ`. -/
def c8C : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun x y => toC (c8 x y)

theorem c8_mul_star : ∀ x x' : Fin 8, ∑ y : Fin 8, c8 x y * star (c8 x' y) = if x = x' then 8 else 0 := by
  decide +kernel

theorem c8_star_mul : ∀ y y' : Fin 8, ∑ x : Fin 8, c8 x y * star (c8 x y') = if y = y' then 8 else 0 := by
  decide +kernel

theorem c8_mul_star_self : ∀ x y : Fin 8, star (c8 x y) * c8 x y = 1 := by
  decide +kernel

theorem toC_ipZ (k : ZMod 4) : toC (Examples14.ipZ k) = Complex.I ^ k.val := by
  unfold Examples14.ipZ
  rw [map_pow]
  congr 1
  apply Complex.ext <;> simp

/-- **`C₈` is a complex Hadamard matrix.** -/
theorem c8_isHadamard : c8C.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
  · rw [Unitary.mem_iff]
    simp only [c8C, Matrix.of_apply, star_toComplex, ← map_mul, c8_mul_star_self, mul_comm (c8 i j), map_one,
      and_self]
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    simp only [c8C, Matrix.conjTranspose_apply, Matrix.of_apply, star_toComplex, ← map_mul, ← map_sum,
      c8_mul_star]
    split_ifs <;> simp [map_ofNat]
  · rw [Fintype.card_fin]
    exact IsRegular.of_ne_zero (by norm_num)

/-! ## The field -/

theorem isAlgebraic_I : IsAlgebraic ℚ Complex.I :=
  ⟨Polynomial.X ^ 2 + Polynomial.C 1, by
    intro h
    have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    simp at this, by simp⟩

/-- **An exact field for `C₈`**: it contains `i`, it has a conjugation compatible with its embedding in `ℂ`, and it
contains the square roots `√n` for `n ≤ 64`. -/
theorem exists_c8_field :
    ∃ (F : ExactFieldPresentation) (z : F.K), F.complexEmbedding z = Complex.I ∧
      (∃ conj : F.K →+* F.K, ∀ w, F.complexEmbedding (conj w) = star (F.complexEmbedding w)) ∧
      ∀ n ≤ 64, ∃ root : F.K, F.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n := by
  obtain ⟨F₁, -, w, -, hw⟩ := ExactFieldPresentation.exists_extension_of_isAlgebraic
    rationalExactField (fun _ : Unit => Complex.I) (fun _ => isAlgebraic_I)
  obtain ⟨L, embed, keep, conj, roots, -⟩ :=
    ExactFieldPresentation.exists_fixed_powerExtension_withConjugation_atRoots F₁ 64
      (S := Empty) (T := Empty) one_pos one_pos Empty.elim Empty.elim
  refine ⟨L, embed (w ()), ?_, conj, roots⟩
  have h := hw ()
  unfold ExactFieldPresentation.complexEmbedding at h ⊢
  rw [RingHom.comp_apply, keep]
  exact h

/-! ## The datum -/

variable (F : ExactFieldPresentation) (z : F.K)

/-- The presentation of `C₈` over `F` with the constant field `1` on each shore. -/
def presentationOf : Presentation 8 8 where
  field := F
  block x y := z ^ (exponent x y).val
  leftFields := [fun _ => 1]
  rightFields := [fun _ => 1]

/-- Both fields of grade `0` modulo `2`. -/
def paletteOf : ResiduePalette (presentationOf F z) where
  leftOrder := 2
  rightOrder := 2
  leftPositive := two_pos
  rightPositive := two_pos
  left_grade _ := 0
  right_grade _ := 0
  leftGrade_lt _ := two_pos
  rightGrade_lt _ := two_pos

/-- The framed product datum of `C₈`: unit gauges and framed orders `2`. -/
def frameOf : FramedProductData (presentationOf F z) (paletteOf F z) :=
  FramedProductData.ofFiniteOrder _ _ 1 one_pos
    (fun m _ => Or.inr (by rw [pow_one]; exact congrFun (get_unit m) _)) 1 one_pos
    (fun m _ => Or.inr (by rw [pow_one]; exact congrFun (get_unit m) _))
    1 (fun _ => IsOfFinOrder.one) 1 (fun _ => IsOfFinOrder.one) 2 two_pos dvd_rfl 2 two_pos dvd_rfl

theorem frameOf_block (x y : Fin 8) : (frameOf F z).presentation.block x y = z ^ (exponent x y).val := by
  show (1 : Fin 8 → F.K) x * z ^ (exponent x y).val * (1 : Fin 8 → F.K) y = _
  simp

theorem leftFamilies_unit (r : Fin 2) (t : Fin 8 → F.K) (ht : t ∈ (frameOf F z).leftFamilies r) :
    t = 1 ∧ r.val = 0 :=
  mem_unitTables _ (fun _ => rfl) _ _ (fun _ => rfl) _ r t ht

theorem rightFamilies_unit (r : Fin 2) (t : Fin 8 → F.K) (ht : t ∈ (frameOf F z).rightFamilies r) :
    t = 1 ∧ r.val = 0 :=
  mem_unitTables _ (fun _ => rfl) _ _ (fun _ => rfl) _ r t ht

theorem leftField_eq_one (m : Fin (frameOf F z).presentation.leftFields.length) :
    (frameOf F z).presentation.leftFields.get m = 1 ∧
      (framedTableFieldGrade (frameOf F z).leftFamilies m).val = 0 :=
  leftFamilies_unit F z _ _ (framedTableFieldList_get_mem (frameOf F z).leftFamilies m)

theorem rightField_eq_one (m : Fin (frameOf F z).presentation.rightFields.length) :
    (frameOf F z).presentation.rightFields.get m = 1 ∧
      (framedTableFieldGrade (frameOf F z).rightFamilies m).val = 0 :=
  rightFamilies_unit F z _ _ (framedTableFieldList_get_mem (frameOf F z).rightFamilies m)

theorem leftFields_ne_nil : (frameOf F z).presentation.leftFields ≠ [] := by
  have one := one_mem_framedProductTableFinset (presentationOf F z).leftFields 2 two_pos
    (fun _ => ⟨0, two_pos⟩) 1 one_pos (frameOf F z).leftRootOrZero (1 : Fin 8 → F.K)
    (frameOf F z).leftPeriod 2 (frameOf F z).leftPeriodPositive two_pos
  obtain ⟨label, -⟩ := exists_framedTableFieldLabel (frameOf F z).leftFamilies ⟨0, two_pos⟩ 1 one
  exact List.ne_nil_of_length_pos (Fin.pos label)

theorem rightFields_ne_nil : (frameOf F z).presentation.rightFields ≠ [] := by
  have one := one_mem_framedProductTableFinset (presentationOf F z).rightFields 2 two_pos
    (fun _ => ⟨0, two_pos⟩) 1 one_pos (frameOf F z).rightRootOrZero (1 : Fin 8 → F.K)
    (frameOf F z).rightPeriod 2 (frameOf F z).rightPeriodPositive two_pos
  obtain ⟨label, -⟩ := exists_framedTableFieldLabel (frameOf F z).rightFamilies ⟨0, two_pos⟩ 1 one
  exact List.ne_nil_of_length_pos (Fin.pos label)

theorem localPalette_leftOrder : (FramedCyclicPresentation.localPalette (frameOf F z) 4).leftOrder = 2 := by
  show Nat.gcd 2 4 = 2
  norm_num

theorem localPalette_rightOrder : (FramedCyclicPresentation.localPalette (frameOf F z) 4).rightOrder = 2 := by
  show Nat.gcd 2 4 = 2
  norm_num

/-- **The framed datum of `C₈` is even** at the entry period `4`. -/
theorem frameOf_isEvenDatum : FramedCyclicPresentation.IsEvenDatum (frameOf F z) 4 where
  entryPower := ⟨2, rfl⟩
  leftPower := ⟨1, by rw [localPalette_leftOrder]; rfl⟩
  rightPower := ⟨1, by rw [localPalette_rightOrder]; rfl⟩
  leftEven := by rw [localPalette_leftOrder]; exact even_two
  rightEven := by rw [localPalette_rightOrder]; exact even_two
  leftOddZero word hodd := by
    exfalso
    have hsum : (word.map (FramedCyclicPresentation.localPalette (frameOf F z) 4).left_grade).sum = 0 := by
      refine List.sum_eq_zero fun g hg => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hg
      show (framedTableFieldGrade (frameOf F z).leftFamilies m).val % _ = 0
      rw [(leftField_eq_one F z m).2, Nat.zero_mod]
    rw [hsum] at hodd
    exact Nat.not_odd_zero hodd
  rightOddZero word hodd := by
    exfalso
    have hsum : (word.map (FramedCyclicPresentation.localPalette (frameOf F z) 4).right_grade).sum = 0 := by
      refine List.sum_eq_zero fun g hg => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hg
      show (framedTableFieldGrade (frameOf F z).rightFamilies m).val % _ = 0
      rw [(rightField_eq_one F z m).2, Nat.zero_mod]
    rw [hsum] at hodd
    exact Nat.not_odd_zero hodd

variable {F z}

/-- **The block read in `ℂ` is `C₈`.** -/
theorem embed_frameOf_block (hz : F.complexEmbedding z = Complex.I) (x y : Fin 8) :
    (frameOf F z).presentation.field.complexEmbedding ((frameOf F z).presentation.block x y) = toC (c8 x y) := by
  rw [frameOf_block]
  change F.complexEmbedding (z ^ (exponent x y).val) = _
  rw [map_pow, hz, c8, toC_ipZ]

theorem z_sq (hz : F.complexEmbedding z = Complex.I) : z * z = -1 := by
  apply F.complexEmbedding_injective
  rw [map_mul, hz, map_neg, map_one, Complex.I_mul_I]

theorem z_pow_four (hz : F.complexEmbedding z = Complex.I) : z ^ 4 = 1 := by
  apply F.complexEmbedding_injective
  rw [map_pow, hz, map_one, Complex.I_pow_four]

end SymPlGH.Paper.RouteC8
