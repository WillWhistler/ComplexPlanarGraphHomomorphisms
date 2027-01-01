module

public import SymPlGH.Paper.Section14LeafF8DatumRays
public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Structure.Primary.RootedEntrance
public import SymPlGH.Structure.Sheet.Extension
public import SymPlGH.Problem.GHPottsRationalPresentation
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A framed datum of the Fourier matrix `F₈`

The Fourier matrix `F₈ = (ζ^{xy})` on `ℤ/8`, `ζ = exp(2πi/8)`, with the constant field `1` on each
shore, is a framed product datum of the even route (`exists_fourierEight_datum`): it has a framed
cyclic presentation at the entry period `8` whose tag period is `8`, it is an even datum, it has
finite raw type, and its field has a conjugation and the square roots `√n`, `n ≤ 64`.

* The field (`exists_fourierEight_field`): an exact field with `ζ`, a conjugation compatible with
  the embedding in `ℂ`, and the roots `√n`, `n ≤ 64`.
* The datum (`frameOf`): block `ζ^{xy}`, one field `1` on each shore of grade `0` modulo `2`, unit
  gauges and framed orders `2`. Every framed table is the constant `1` at residue `0`
  (`mem_unitTables`), so both field lists are constant `1`, nonempty, of grade `0`.
* `F₈` is a complex Hadamard matrix (`fourierEight_isHadamard`), by the character sums of `ℤ/8`.
* Raw type: `ζ^{xy}` is a unit bicharacter of `ℤ/8` and the fields are constant, so every gadget
  has finitely many rays at every word (`finite_rays_of_unitBichar`, Lemma 11.3).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8Datum

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper.QuadraticPhase

/-! ## The root `ζ = exp(2πi/8)` and the characters of `ℤ/8` -/

/-- `ζ = exp(2πi/8)`. -/
abbrev rootEight : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

theorem rootEight_primitive : IsPrimitiveRoot rootEight 8 := by
  have := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  simpa [rootEight] using this

theorem rootEight_pow_mod (n : ℕ) : rootEight ^ n = rootEight ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, rootEight_primitive.pow_eq_one, one_pow,
    one_mul]

/-- The character `k ↦ ζ^k` of `ℤ/8`. -/
def chi (k : ZMod 8) : ℂ := rootEight ^ k.val

theorem chi_add (a b : ZMod 8) : chi (a + b) = chi a * chi b := by
  rw [chi, chi, chi, ← pow_add, rootEight_pow_mod (a.val + b.val), ZMod.val_add]

theorem chi_mul_val (a b : ZMod 8) : rootEight ^ (a.val * b.val) = chi (a * b) := by
  rw [chi, ZMod.val_mul, ← rootEight_pow_mod]

theorem norm_chi (k : ZMod 8) : ‖chi k‖ = 1 := by
  rw [chi, norm_pow, rootEight_primitive.norm'_eq_one (by norm_num), one_pow]

theorem mem_unitary_of_norm {w : ℂ} (hw : ‖w‖ = 1) : w ∈ unitary ℂ := by
  have h : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  rw [Unitary.mem_iff]
  exact ⟨by rw [mul_comm]; exact h, h⟩

theorem star_chi (k : ZMod 8) : star (chi k) = chi (-k) := by
  have h : star (chi k) * chi k = 1 := (Unitary.mem_iff.mp (mem_unitary_of_norm (norm_chi k))).1
  have h2 : chi k * chi (-k) = 1 := by rw [← chi_add, add_neg_cancel, chi, ZMod.val_zero, pow_zero]
  calc star (chi k) = star (chi k) * (chi k * chi (-k)) := by rw [h2, mul_one]
    _ = chi (-k) := by rw [← mul_assoc, h, one_mul]

/-- **The character sums of `ℤ/8`**: `∑_x ζ^{kx}` is `8` at `k = 0` and `0` otherwise. -/
theorem sum_chi_mul (k : ZMod 8) : ∑ x : ZMod 8, chi (k * x) = if k = 0 then 8 else 0 := by
  split_ifs with hk
  · subst hk
    simp [chi]
  · set ω := rootEight ^ k.val with hω
    have term : ∀ x : ZMod 8, chi (k * x) = ω ^ x.val := by
      intro x
      rw [← chi_mul_val, hω, pow_mul]
    have hne : ω ≠ 1 := by
      intro h1
      rw [hω, rootEight_primitive.pow_eq_one_iff_dvd] at h1
      have hlt := k.val_lt
      have hpos : k.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
      obtain ⟨c, hc⟩ := h1
      rcases c with _ | c
      · exact hpos (by simpa using hc)
      · omega
    have h8 : ω ^ 8 = 1 := by
      rw [hω, ← pow_mul, mul_comm, pow_mul, rootEight_primitive.pow_eq_one, one_pow]
    calc ∑ x : ZMod 8, chi (k * x) = ∑ x : Fin 8, ω ^ (x : ℕ) := Finset.sum_congr rfl fun x _ => term x
      _ = ∑ i ∈ Finset.range 8, ω ^ i := Fin.sum_univ_eq_sum_range (fun i => ω ^ i) 8
      _ = 0 := by rw [geom_sum_eq hne, h8, sub_self, zero_div]

/-- `(x, y) ↦ ζ^{xy}` is a unit bicharacter of `ℤ/8`. -/
theorem isUnitBichar_chi : IsUnitBichar (A := ZMod 8) (B := ZMod 8) fun a b => chi (a * b) where
  norm_one a b := norm_chi _
  add_left a a' b := by rw [add_mul, chi_add]
  add_right a b b' := by rw [mul_add, chi_add]

/-! ## `F₈` is a complex Hadamard matrix -/

/-- A colour of `F₈` read in `ℤ/8`. -/
abbrev toZ (x : Fin 8) : ZMod 8 := x

/-- The Fourier matrix `F₈ = (ζ^{xy})`. -/
def fourierEight : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun x y => rootEight ^ (x.val * y.val)

theorem fourierEight_eq (x y : Fin 8) : fourierEight x y = chi (toZ x * toZ y) := by
  rw [fourierEight, Matrix.of_apply]
  exact chi_mul_val (toZ x) (toZ y)

/-- **`F₈` is a complex Hadamard matrix.** -/
theorem fourierEight_isHadamard : fourierEight.IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose (fun i j => ?_) ?_ ?_
  · rw [fourierEight_eq]
    exact mem_unitary_of_norm (norm_chi _)
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin]
    have term : ∀ k : Fin 8, fourierEight i k * fourierEight.conjTranspose k j =
        chi ((toZ i - toZ j) * toZ k) := by
      intro k
      rw [Matrix.conjTranspose_apply, fourierEight_eq, fourierEight_eq, star_chi, ← chi_add]
      congr 1
      ring
    calc ∑ k : Fin 8, fourierEight i k * fourierEight.conjTranspose k j
        = ∑ k : Fin 8, chi ((toZ i - toZ j) * toZ k) := Finset.sum_congr rfl fun k _ => term k
      _ = ∑ k : ZMod 8, chi ((toZ i - toZ j) * k) := rfl
      _ = if toZ i - toZ j = 0 then 8 else 0 := sum_chi_mul _
      _ = _ := by
        by_cases h : i = j
        · subst h; simp
        · have hz : toZ i - toZ j ≠ 0 := fun h' => h (sub_eq_zero.mp h')
          simp [hz, h]
  · rw [Fintype.card_fin]
    exact IsRegular.of_ne_zero (by norm_num)

/-! ## The field -/

theorem isAlgebraic_rootEight : IsAlgebraic ℚ rootEight :=
  ⟨Polynomial.X ^ 8 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, by
    simp [rootEight_primitive.pow_eq_one]⟩

/-- **An exact field for `F₈`**: it contains `ζ`, it has a conjugation compatible with its embedding
in `ℂ`, and it contains the square roots `√n` for `n ≤ 64`. -/
theorem exists_fourierEight_field :
    ∃ (F : ExactFieldPresentation) (z : F.K), F.complexEmbedding z = rootEight ∧
      (∃ conj : F.K →+* F.K, ∀ w, F.complexEmbedding (conj w) = star (F.complexEmbedding w)) ∧
      ∀ n ≤ 64, ∃ root : F.K, F.complexEmbedding root = SymPlGH.CopyPartition.balancedCopyScale n := by
  obtain ⟨F₁, -, w, -, hw⟩ := ExactFieldPresentation.exists_extension_of_isAlgebraic
    rationalExactField (fun _ : Unit => rootEight) (fun _ => isAlgebraic_rootEight)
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

/-- The presentation of `F₈` over `F` with the constant field `1` on each shore. -/
def presentationOf : Presentation 8 8 where
  field := F
  block x y := z ^ (x.val * y.val)
  leftFields := [fun _ => 1]
  rightFields := [fun _ => 1]

theorem get_unit {α K : Type} [One K] (m : Fin [fun _ : α => (1 : K)].length) :
    [fun _ : α => (1 : K)].get m = 1 := by
  rcases m with ⟨_ | _, h⟩
  · rfl
  · simp at h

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

/-- The framed product datum of `F₈`: unit gauges and framed orders `2`. -/
def frameOf : FramedProductData (presentationOf F z) (paletteOf F z) :=
  FramedProductData.ofFiniteOrder _ _ 1 one_pos
    (fun m _ => Or.inr (by rw [pow_one]; exact congrFun (get_unit m) _)) 1 one_pos
    (fun m _ => Or.inr (by rw [pow_one]; exact congrFun (get_unit m) _))
    1 (fun _ => IsOfFinOrder.one) 1 (fun _ => IsOfFinOrder.one) 2 two_pos dvd_rfl 2 two_pos dvd_rfl

theorem frameOf_block (x y : Fin 8) : (frameOf F z).presentation.block x y = z ^ (x.val * y.val) := by
  show (1 : Fin 8 → F.K) x * z ^ (x.val * y.val) * (1 : Fin 8 → F.K) y = _
  simp

/-- Every framed table of a constant field `1` of grade `0` modulo `2`, with a unit gauge, is the
constant `1`, at residue `0`. -/
theorem mem_unitTables {α K : Type} [Finite α] [Field K] (grade : Fin [fun _ : α => (1 : K)].length → Fin 2)
    (hgrade : ∀ m, (grade m).val = 0) (hroot) (gauge : α → K) (hgauge : ∀ x, gauge x = 1)
    (period : ℕ) (r : Fin 2) (t : α → K)
    (ht : t ∈ framedProductTableFinset [fun _ : α => (1 : K)] 2 two_pos grade 1 one_pos hroot gauge
      period 2 r) :
    t = 1 ∧ r.val = 0 := by
  unfold framedProductTableFinset at ht
  rw [mem_framedResidueTables_iff] at ht
  obtain ⟨degree, hdeg, original, horig, rfl⟩ := ht
  rw [mem_gradedProductTableFinset_iff] at horig
  obtain ⟨word, hres, htab⟩ := horig
  have hsum : (word.map fun label => (grade label).val).sum = 0 :=
    List.sum_eq_zero (by simp [hgrade])
  have hmod : degree.val % 2 = 0 := by
    have := congrArg Fin.val hres
    simp only [gradedProductResidue, hsum, Nat.zero_mod] at this
    exact this.symm
  have hone : original = 1 := by
    rw [← htab]
    unfold gradedProductTable
    exact List.prod_eq_one fun t ht => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
      exact get_unit m
  refine ⟨?_, by omega⟩
  funext x
  simp [framedNormalizedTable, hone, hgauge]

theorem get_ofFn_eq {β : Type} {n : ℕ} (f : Fin n → β) (i : Fin (List.ofFn f).length) :
    (List.ofFn f).get i = f ⟨i.val, by simpa using i.isLt⟩ := by
  simp

theorem framedTableFieldList_get_mem {α K : Type} {order : ℕ} (families : Fin order → Finset (α → K))
    (label : Fin (framedTableFieldList families).length) :
    (framedTableFieldList families).get label ∈ families (framedTableFieldGrade families label) := by
  classical
  have h := get_ofFn_eq (fun index : Fin (Fintype.card (FramedTableLabel families)) =>
    ((Fintype.equivFin (FramedTableLabel families)).symm index).2.1) label
  rw [show (framedTableFieldList families).get label = _ from h]
  unfold framedTableFieldGrade
  exact ((Fintype.equivFin (FramedTableLabel families)).symm _).2.2

theorem leftFamilies_unit (r : Fin 2) (t : Fin 8 → F.K) (ht : t ∈ (frameOf F z).leftFamilies r) :
    t = 1 ∧ r.val = 0 :=
  mem_unitTables _ (fun _ => rfl) _ _ (fun _ => rfl) _ r t ht

theorem rightFamilies_unit (r : Fin 2) (t : Fin 8 → F.K) (ht : t ∈ (frameOf F z).rightFamilies r) :
    t = 1 ∧ r.val = 0 :=
  mem_unitTables _ (fun _ => rfl) _ _ (fun _ => rfl) _ r t ht

theorem leftField_eq_one (m : Fin (frameOf F z).presentation.leftFields.length) :
    (frameOf F z).presentation.leftFields.get m = 1 ∧
      (framedTableFieldGrade (frameOf F z).leftFamilies m).val = 0 := by
  have h := framedTableFieldList_get_mem (frameOf F z).leftFamilies m
  have := leftFamilies_unit F z _ _ h
  exact this

theorem rightField_eq_one (m : Fin (frameOf F z).presentation.rightFields.length) :
    (frameOf F z).presentation.rightFields.get m = 1 ∧
      (framedTableFieldGrade (frameOf F z).rightFamilies m).val = 0 := by
  have h := framedTableFieldList_get_mem (frameOf F z).rightFamilies m
  have := rightFamilies_unit F z _ _ h
  exact this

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

theorem localPalette_leftOrder : (FramedCyclicPresentation.localPalette (frameOf F z) 8).leftOrder = 2 := by
  show Nat.gcd 2 8 = 2
  norm_num

theorem localPalette_rightOrder : (FramedCyclicPresentation.localPalette (frameOf F z) 8).rightOrder = 2 := by
  show Nat.gcd 2 8 = 2
  norm_num

/-- **The framed datum of `F₈` is even.** -/
theorem frameOf_isEvenDatum : FramedCyclicPresentation.IsEvenDatum (frameOf F z) 8 where
  entryPower := ⟨3, rfl⟩
  leftPower := ⟨1, by rw [localPalette_leftOrder]; rfl⟩
  rightPower := ⟨1, by rw [localPalette_rightOrder]; rfl⟩
  leftEven := by rw [localPalette_leftOrder]; exact even_two
  rightEven := by rw [localPalette_rightOrder]; exact even_two
  leftOddZero word hodd := by
    exfalso
    have hsum : (word.map (FramedCyclicPresentation.localPalette (frameOf F z) 8).left_grade).sum = 0 := by
      refine List.sum_eq_zero fun g hg => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hg
      show (framedTableFieldGrade (frameOf F z).leftFamilies m).val % _ = 0
      rw [(leftField_eq_one F z m).2, Nat.zero_mod]
    rw [hsum] at hodd
    exact Nat.not_odd_zero hodd
  rightOddZero word hodd := by
    exfalso
    have hsum : (word.map (FramedCyclicPresentation.localPalette (frameOf F z) 8).right_grade).sum = 0 := by
      refine List.sum_eq_zero fun g hg => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hg
      show (framedTableFieldGrade (frameOf F z).rightFamilies m).val % _ = 0
      rw [(rightField_eq_one F z m).2, Nat.zero_mod]
    rw [hsum] at hodd
    exact Nat.not_odd_zero hodd

variable {F z}

theorem pow_eight_eq_one (hz : F.complexEmbedding z = rootEight) : z ^ 8 = 1 := by
  apply F.complexEmbedding_injective
  rw [map_pow, hz, rootEight_primitive.pow_eq_one, map_one]

theorem embed_frameOf_block (hz : F.complexEmbedding z = rootEight) (x y : Fin 8) :
    (frameOf F z).presentation.field.complexEmbedding ((frameOf F z).presentation.block x y) =
      rootEight ^ (x.val * y.val) := by
  rw [frameOf_block]
  exact (map_pow _ _ _).trans (congrArg (· ^ (x.val * y.val)) hz)

/-- **The framed datum of `F₈` has a cyclic presentation at the entry period `8` with tag period
`8` and finite raw type.** -/
theorem exists_cyclic (hz : F.complexEmbedding z = rootEight) :
    ∃ Cy : FramedCyclicPresentation (frameOf F z) 8, Cy.tagPeriod = 8 ∧ Cy.HasFiniteRawType := by
  have periodic : ∀ i j, (frameOf F z).presentation.block i j ^ 8 = 1 := by
    intro i j
    have h : ∀ k : ℕ, (z ^ k) ^ 8 = (1 : F.K) := fun k => by
      rw [← pow_mul, mul_comm, pow_mul, pow_eight_eq_one hz, one_pow]
    rw [frameOf_block]
    exact h _
  have hadamard : (show Matrix (Fin 8) (Fin 8) ℂ from fun i j =>
      (presentationOf F z).field.complexEmbedding ((frameOf F z).presentation.block i j)).IsHadamard := by
    have e : (show Matrix (Fin 8) (Fin 8) ℂ from fun i j =>
        (presentationOf F z).field.complexEmbedding ((frameOf F z).presentation.block i j)) =
        fourierEight := by
      funext i j
      exact embed_frameOf_block hz i j
    rw [e]
    exact fourierEight_isHadamard
  obtain ⟨C⟩ := (frameOf F z).exists_cyclicPresentation 8 (by norm_num) (by norm_num) periodic hadamard
  let Cy : FramedCyclicPresentation (frameOf F z) 8 :=
    { C with
      tagPeriod := 8
      two_le := by norm_num
      even := ⟨4, rfl⟩
      entryDivides := dvd_rfl
      leftDivides := (by norm_num : 2 ∣ 8)
      rightDivides := (by norm_num : 2 ∣ 8)
      leftRoots := fun m x => Or.inr (by rw [(leftField_eq_one F z m).1]; exact one_pow _)
      rightRoots := fun m x => Or.inr (by rw [(rightField_eq_one F z m).1]; exact one_pow _) }
  refine ⟨Cy, rfl, Cy.finiteRawType_iff_local.mpr fun n word charge => ?_⟩
  have hblock : ∀ x y : Fin 8, (frameOf F z).presentation.field.complexEmbedding
      ((frameOf F z).presentation.block x y) = chi (x * y) := fun x y =>
    (embed_frameOf_block hz x y).trans (chi_mul_val x y)
  have hl : ∀ i, IsQuadraticMark (fun x : ZMod 8 => (frameOf F z).presentation.field.complexEmbedding
      ((frameOf F z).presentation.leftFields.get i x)) := by
    intro i
    have e : (fun x : ZMod 8 => (frameOf F z).presentation.field.complexEmbedding
        ((frameOf F z).presentation.leftFields.get i x)) = fun _ => 1 := by
      funext x
      rw [(leftField_eq_one F z i).1]
      exact map_one _
    rw [e]
    exact isQuadraticMark_const_one
  have hr : ∀ i, IsQuadraticMark (fun x : ZMod 8 => (frameOf F z).presentation.field.complexEmbedding
      ((frameOf F z).presentation.rightFields.get i x)) := by
    intro i
    have e : (fun x : ZMod 8 => (frameOf F z).presentation.field.complexEmbedding
        ((frameOf F z).presentation.rightFields.get i x)) = fun _ => 1 := by
      funext x
      rw [(rightField_eq_one F z i).1]
      exact map_one _
    rw [e]
    exact isQuadraticMark_const_one
  refine (finite_rays_of_unitBichar _ isUnitBichar_chi hblock hl hr
    (FramedCyclicPresentation.localPalette (frameOf F z) 8) word).subset ?_
  rintro _ ⟨G, -, -, live, rfl⟩
  exact ⟨G, live, rfl⟩

/-- **An `F₈` framed datum exists.** There are a framed product datum `D` of the Fourier matrix `F₈`
and a framed cyclic presentation of `D` at the entry period `8` with tag period `8` such that `D` is
an even datum, the presentation has finite raw type, the field of `D` has a conjugation and the
square roots `√n`, `n ≤ 64`, the block read in `ℂ` is `ζ^{xy}` with `ζ = exp(2πi/8)`, and both
field lists are nonempty and constant `1`. -/
theorem exists_fourierEight_datum :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 8),
      FramedCyclicPresentation.IsEvenDatum D 8 ∧ Cy.HasFiniteRawType ∧ D.ConjugationRoots ∧
      Cy.tagPeriod = 8 ∧
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) =
          Complex.exp (2 * Real.pi * Complex.I / 8) ^ (x.val * y.val)) ∧
      (∀ m x, D.presentation.leftFields.get m x = 1) ∧
      (∀ m y, D.presentation.rightFields.get m y = 1) ∧
      D.presentation.leftFields ≠ [] ∧ D.presentation.rightFields ≠ [] := by
  obtain ⟨F, z, hz, conj, roots⟩ := exists_fourierEight_field
  obtain ⟨Cy, tag, raw⟩ := exists_cyclic hz
  refine ⟨presentationOf F z, paletteOf F z, frameOf F z, Cy, frameOf_isEvenDatum F z, raw,
    ⟨conj, fun n hn => roots n (by norm_num at hn; exact hn)⟩, tag, embed_frameOf_block hz,
    fun m x => ?_, fun m y => ?_, leftFields_ne_nil F z, rightFields_ne_nil F z⟩
  · rw [(leftField_eq_one F z m).1, Pi.one_apply]
  · rw [(rightField_eq_one F z m).1, Pi.one_apply]

end SymPlGH.Paper.LeafF8Datum
