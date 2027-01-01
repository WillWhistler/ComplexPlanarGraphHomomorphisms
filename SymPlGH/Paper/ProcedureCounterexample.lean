module

public import SymPlGH.Paper.Choices.Adjacency
public import SymPlGH.Paper.NormalForm.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Absolute values do not see an Ising bit on the unit circle

Let `κ` be a complex number with `|κ| = 1` such that `z = κ²` is a root of
`x⁸ + 12x⁷ + 45x⁶ + 48x⁵ + 44x⁴ + 48x³ + 45x² + 12x + 1`. This polynomial is
`(z² + 3z)⁴ Φ₁₂(w)` at `w = (3z + 1)/(z² + 3z) = (3 + z⁻¹)/(3 + z)` (`octic_eq`),
so `w` is a primitive twelfth root of unity. The Ising matrix
`W(κ) = [[1, κ], [κ, 1]]` then has the following properties.

* It is in normal form, as a nonbipartite and as a bipartite block: one Ising
  bit with coupling `κ`, order one, one twin, all phases one
  (`isingTable_normalForm`, `isingTable_bipartiteNormalForm`).
* Its entries all have absolute value one, and the table `U = (W W^* W)/W` is
  constant up to roots of unity, since the ratio of its two values is `w`
  (`norm_isingTable`, `pathRatio_div_isingTable_isOfFinOrder`). So the positive
  table `|W| ∘ |U|` is constant (`norm_mul_norm_pathRatio_eq`): absolute values
  give a single bit vector, and with it no normal form.
* The tests modulo roots of unity on the block itself do see the bit: `κ²` is
  not a root of unity (`not_isOfFinOrder_sq`), the two rows are not of the same
  word (`not_sameWordRows_isingTable`) and they are adjacent
  (`adjacentRows_isingTable`). These are the tests of the rigidity of reduced
  presentations, applied to the presentation of `W(κ)` with one axis; the only
  hypothesis they use on the coupling is `κ ∉ {0, ±1, ±i}`.

Such `κ` exist (`exists_unit_coupling`): write `3 + z = r u` with `u² = w⁻¹`,
`w = √3/2 - i/2`, and `r > 0` chosen so that `|z| = 1`.
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

/-- The polynomial `x⁸ + 12x⁷ + 45x⁶ + 48x⁵ + 44x⁴ + 48x³ + 45x² + 12x + 1`. -/
def octic (z : ℂ) : ℂ :=
  z ^ 8 + 12 * z ^ 7 + 45 * z ^ 6 + 48 * z ^ 5 + 44 * z ^ 4 + 48 * z ^ 3 + 45 * z ^ 2 + 12 * z + 1

/-- The octic is `(z² + 3z)⁴ Φ₁₂((3z + 1)/(z² + 3z))`, cleared of denominators. -/
theorem octic_eq (z : ℂ) :
    octic z = (3 * z + 1) ^ 4 - (3 * z + 1) ^ 2 * (z ^ 2 + 3 * z) ^ 2 + (z ^ 2 + 3 * z) ^ 4 := by
  unfold octic; ring

/-- The Ising matrix `W(κ)` on two colours. -/
def isingTable (κ : ℂ) : Fin 2 → Fin 2 → ℂ := fun x y => if x = y then 1 else κ

section Unit

variable {κ : ℂ} (hn : ‖κ‖ = 1) (ho : octic (κ ^ 2) = 0)
include hn

theorem normSq_eq_one : Complex.normSq κ = 1 := by
  rw [Complex.normSq_eq_norm_sq, hn, one_pow]

theorem ne_zero_of_norm : κ ≠ 0 := by
  intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn

theorem conj_eq_inv : conj κ = κ⁻¹ := by
  have h : κ * conj κ = 1 := by
    rw [Complex.mul_conj, normSq_eq_one hn, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_right h

theorem norm_sq_eq_one : ‖κ ^ 2‖ = 1 := by rw [norm_pow, hn, one_pow]

omit hn in
theorem three_add_ne_zero (z : ℂ) (hz : ‖z‖ = 1) : 3 + z ≠ 0 := by
  intro h
  have : z = -3 := by linear_combination h
  rw [this, norm_neg] at hz
  norm_num at hz

/-- On the unit circle the ratio of the two factors of `U` is
`(3 + κ⁻²)/(3 + κ²)`. -/
theorem flipRatio_eq : flipRatio κ = (3 + (κ ^ 2)⁻¹) / (3 + κ ^ 2) := by
  change (2 + (Complex.normSq κ : ℂ) + conj κ / κ) / (1 + 2 * (Complex.normSq κ : ℂ) + κ ^ 2) = _
  rw [normSq_eq_one hn, conj_eq_inv hn, Complex.ofReal_one]
  have e1 : (2 + 1 + κ⁻¹ / κ : ℂ) = 3 + (κ ^ 2)⁻¹ := by ring
  have e2 : (1 + 2 * 1 + κ ^ 2 : ℂ) = 3 + κ ^ 2 := by ring
  rw [e1, e2]

include ho

/-- At a root of the octic on the unit circle, `w = (3 + z⁻¹)/(3 + z)` satisfies
`w⁴ - w² + 1 = 0`. -/
theorem cyclotomic_twelve : (flipRatio κ) ^ 4 - (flipRatio κ) ^ 2 + 1 = 0 := by
  have hz : κ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero_of_norm hn)
  have h3 : 3 + κ ^ 2 ≠ 0 := three_add_ne_zero (κ ^ 2) (norm_sq_eq_one hn)
  rw [flipRatio_eq hn]
  have e := octic_eq (κ ^ 2)
  rw [ho] at e
  generalize κ ^ 2 = z at hz h3 e ⊢
  set w := (3 + z⁻¹) / (3 + z)
  have hd : z ^ 2 + 3 * z ≠ 0 := by
    have : z ^ 2 + 3 * z = z * (3 + z) := by ring
    rw [this]; exact mul_ne_zero hz h3
  have hwD : w * (z ^ 2 + 3 * z) = 3 * z + 1 := by
    simp only [w]; field_simp; ring
  rw [← hwD] at e
  have h4 : (z ^ 2 + 3 * z) ^ 4 * (w ^ 4 - w ^ 2 + 1) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h (pow_ne_zero 4 hd)
  · exact h

/-- `w` is a root of unity: `w¹² = 1`. -/
theorem flipRatio_pow_twelve : flipRatio κ ^ 12 = 1 := by
  have h := cyclotomic_twelve hn ho
  linear_combination (flipRatio κ ^ 8 + flipRatio κ ^ 6 - flipRatio κ ^ 2 - 1) * h

theorem flipRatio_isOfFinOrder : IsOfFinOrder (flipRatio κ) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨12, by norm_num, flipRatio_pow_twelve hn ho⟩

omit hn in
theorem sq_ne_one : κ ^ 2 ≠ 1 := by
  intro h; rw [h] at ho; unfold octic at ho; norm_num at ho

omit hn in
theorem sq_ne_neg_one : κ ^ 2 ≠ -1 := by
  intro h; rw [h] at ho; unfold octic at ho; norm_num at ho

omit hn in
theorem ne_one : κ ≠ 1 := fun h => sq_ne_one ho (by rw [h, one_pow])

omit hn in
theorem ne_neg_one : κ ≠ -1 := fun h => sq_ne_one ho (by rw [h]; norm_num)

omit hn in
theorem ne_I : κ ≠ Complex.I := fun h => sq_ne_neg_one ho (by rw [h, Complex.I_sq])

omit hn in
theorem ne_neg_I : κ ≠ -Complex.I := fun h => sq_ne_neg_one ho (by rw [h, neg_sq, Complex.I_sq])

/-- `κ` is not a root of unity: the ratio `w` is one, and for a coupling outside
`{0, ±1, ±i}` the two are never both roots of unity. -/
theorem not_isOfFinOrder : ¬ IsOfFinOrder κ := fun h =>
  axis_visible (ne_one ho) (ne_neg_one ho) (ne_I ho) (ne_neg_I ho) one_ne_zero
    ⟨by simpa using h, by simpa using flipRatio_isOfFinOrder hn ho⟩

/-- `κ²` is not a root of unity. -/
theorem not_isOfFinOrder_sq : ¬ IsOfFinOrder (κ ^ 2) := fun h =>
  axis_visible (ne_one ho) (ne_neg_one ho) (ne_I ho) (ne_neg_I ho) two_ne_zero
    ⟨h, (flipRatio_isOfFinOrder hn ho).pow⟩

end Unit

/-! ### The presentation of `W(κ)` with one axis -/

section Presentation

variable {κ : ℂ}

/-- The word of a colour of `W(κ)`. -/
def isingWord (x : Fin 2) : Unit → Bool := fun _ => decide (x = 1)

theorem isingWord_onto (s : Unit → Bool) : ∃ x, isingWord x = s := by
  cases h : s () with
  | false => exact ⟨0, funext fun u => by cases u; simp [isingWord, h]⟩
  | true => exact ⟨1, funext fun u => by cases u; simp [isingWord, h]⟩

theorem isingWord_eq_iff (x y : Fin 2) : isingWord x = isingWord y ↔ x = y := by
  constructor
  · intro h
    have := congrFun h ()
    fin_cases x <;> fin_cases y <;> simp_all [isingWord]
  · rintro rfl; rfl

theorem labelMoment_ising (s : Unit → Bool) (d : ℕ) :
    labelMoment (fun _ : Fin 2 => ()) isingWord (fun _ => 1) () s d = 1 := by
  classical
  obtain ⟨x, rfl⟩ := isingWord_onto s
  unfold labelMoment
  rw [Fintype.sum_eq_single x]
  · simp
  · intro y hy
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    exact hy ((isingWord_eq_iff y x).mp h)

theorem momentLaw_ising : MomentLaw (fun _ : Fin 2 => ()) isingWord (fun _ => (1 : ℂ)) := by
  intro d
  refine ⟨fun _ => false, fun a s => ?_⟩
  cases a
  rw [labelMoment_ising, labelMoment_ising]
  simp [wordSign]

/-- The presentation of `W(κ)`: one axis with parameter `κ`, a core of order
one, all gauges one. -/
def isingPresentation (h0 : κ ≠ 0) (h1 : κ ≠ 1) (hm1 : κ ≠ -1) :
    GridPresentation (isingTable κ) where
  Core := Unit
  Axis := Unit
  leftCore := fun _ => ()
  leftWord := isingWord
  rightCore := fun _ => ()
  rightWord := isingWord
  left_onto := fun _ s => (isingWord_onto s).imp fun _ h => ⟨rfl, h⟩
  right_onto := fun _ s => (isingWord_onto s).imp fun _ h => ⟨rfl, h⟩
  scale := 1
  scale_ne_zero := one_ne_zero
  leftPhase := fun _ => 1
  rightPhase := fun _ => 1
  leftPhase_torsion := fun _ => IsOfFinOrder.one
  rightPhase_torsion := fun _ => IsOfFinOrder.one
  core := 1
  core_torsion := fun a b => by
    rw [Subsingleton.elim a b, Matrix.one_apply_eq]; exact IsOfFinOrder.one
  hadamard := by simp
  axis := fun _ => κ
  axis_ne_zero := fun _ => h0
  axis_ne_one := fun _ => h1
  axis_ne_neg_one := fun _ => hm1
  entry := fun x y => by
    unfold isingTable wordFactor
    fin_cases x <;> fin_cases y <;> simp [isingWord]
  leftMoment := momentLaw_ising
  rightMoment := momentLaw_ising

theorem isingPresentation_reduced (h0 : κ ≠ 0) (h1 : κ ≠ 1) (hm1 : κ ≠ -1) (hi : κ ≠ Complex.I)
    (hmi : κ ≠ -Complex.I) : (isingPresentation h0 h1 hm1).Reduced :=
  fun _ => ⟨hi, hmi⟩

theorem rowsProportional_ising_iff (h2 : κ ^ 2 ≠ 1) (x x' : Fin 2) :
    RowsProportional (isingTable κ) x x' ↔ x = x' := by
  constructor
  · rintro ⟨c, -, hc⟩
    by_contra hne
    have e0 := hc x
    have e1 := hc x'
    simp [isingTable, hne, Ne.symm hne] at e0 e1
    apply h2
    linear_combination κ * e1 - e0
  · rintro rfl; exact rowsProportional_refl _ _

theorem transposeTable_ising : transposeTable (isingTable κ) = isingTable κ := by
  funext y x
  unfold transposeTable isingTable
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem rowClassSize_ising (h2 : κ ^ 2 ≠ 1) (x : Fin 2) : rowClassSize (isingTable κ) x = 1 := by
  classical
  unfold rowClassSize
  have : (Finset.univ.filter fun x' => RowsProportional (isingTable κ) x' x) = {x} := by
    ext x'
    simp [rowsProportional_ising_iff h2]
  convert congrArg Finset.card this using 2
  simp

theorem uniformClasses_ising (h2 : κ ^ 2 ≠ 1) : UniformClasses (isingTable κ) := by
  refine ⟨fun x x' => by rw [rowClassSize_ising h2, rowClassSize_ising h2], fun y y' => ?_⟩
  rw [transposeTable_ising, rowClassSize_ising h2, rowClassSize_ising h2]

end Presentation

/-! ### The counterexample -/

section Counterexample

variable {κ : ℂ} (hn : ‖κ‖ = 1) (ho : octic (κ ^ 2) = 0)
include hn

/-- Every entry of `W(κ)` has absolute value one. -/
theorem norm_isingTable (x y : Fin 2) : ‖isingTable κ x y‖ = 1 := by
  unfold isingTable
  split_ifs
  · exact norm_one
  · exact hn

include ho

/-- The table `U = (W W^* W)/W` is constant up to roots of unity: any two of
its entries differ by a root of unity. -/
theorem pathRatio_div_isingTable_isOfFinOrder (x y x' y' : Fin 2) :
    IsOfFinOrder (pathRatio (isingTable κ) x y / pathRatio (isingTable κ) x' y') := by
  set G := isingPresentation (ne_zero_of_norm hn) (ne_one ho) (ne_neg_one ho)
  obtain ⟨lf, rf⟩ := G.fibres_of_uniform (uniformClasses_ising (sq_ne_one ho)) x y
  obtain ⟨lf', rf'⟩ := G.fibres_of_uniform (uniformClasses_ising (sq_ne_one ho)) x' y'
  rw [rowClassSize_ising (sq_ne_one ho)] at lf lf'
  rw [transposeTable_ising, rowClassSize_ising (sq_ne_one ho)] at rf rf'
  rw [G.pathRatio_eq lf rf x y, G.pathRatio_eq lf' rf' x' y',
    mul_div_mul_left _ _ (G.pathScalar_ne_zero lf rf x y)]
  have hw := flipRatio_isOfFinOrder hn ho
  have hc0 := cubicFactor_ne_zero κ false false
  have read : ∀ a b : Fin 2, G.pathWord (G.leftWord a) (G.rightWord b) =
      if a = b then cubicFactor κ false false else cubicFactor κ false true := by
    intro a b
    change ∏ _j : Unit, cubicFactor κ (isingWord a ()) (isingWord b ()) = _
    rw [Fintype.prod_unique]
    fin_cases a <;> fin_cases b <;> simp [isingWord, cubicFactor]
  have hfr : cubicFactor κ false true = flipRatio κ * cubicFactor κ false false := by
    unfold flipRatio; field_simp
  rw [read, read]
  split_ifs
  · rw [div_self hc0]; exact IsOfFinOrder.one
  · rw [hfr, mul_comm, div_mul_cancel_left₀ hc0]; exact tors_inv hw
  · rw [hfr, mul_div_assoc, div_self hc0, mul_one]; exact hw
  · rw [div_self (cubicFactor_ne_zero κ false true)]; exact IsOfFinOrder.one

/-- **The positive table `|W| ∘ |U|` is constant.** Absolute values put both
colours of `W(κ)` on one bit vector. -/
theorem norm_mul_norm_pathRatio_eq (x y x' y' : Fin 2) :
    ‖isingTable κ x y‖ * ‖pathRatio (isingTable κ) x y‖ =
      ‖isingTable κ x' y'‖ * ‖pathRatio (isingTable κ) x' y'‖ := by
  rw [norm_isingTable hn, norm_isingTable hn, one_mul, one_mul]
  have h := norm_tors (pathRatio_div_isingTable_isOfFinOrder hn ho x y x' y')
  have hne : pathRatio (isingTable κ) x' y' ≠ 0 := by
    intro h0; rw [h0, div_zero, norm_zero] at h; exact zero_ne_one h
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)] at h
  exact h

/-- The two rows of `W(κ)` are not of the same word for the test modulo roots
of unity. -/
theorem not_sameWordRows_isingTable : ¬ SameWordRows (isingTable κ) 0 1 := by
  set G := isingPresentation (ne_zero_of_norm hn) (ne_one ho) (ne_neg_one ho)
  rw [G.sameWordRows_iff (isingPresentation_reduced _ _ _ (ne_I ho) (ne_neg_I ho))
    (uniformClasses_ising (sq_ne_one ho))]
  change isingWord 0 ≠ isingWord 1
  rw [Ne, isingWord_eq_iff]
  decide

/-- The two rows of `W(κ)` are adjacent for the test modulo roots of unity:
the test finds the bit. -/
theorem adjacentRows_isingTable : AdjacentRows (isingTable κ) 0 1 := by
  set G := isingPresentation (ne_zero_of_norm hn) (ne_one ho) (ne_neg_one ho)
  rw [G.adjacentRows_iff (isingPresentation_reduced _ _ _ (ne_I ho) (ne_neg_I ho))
    (uniformClasses_ising (sq_ne_one ho))]
  change hammingDist (isingWord 0) (isingWord 1) = 1
  decide

omit hn ho in
/-- The colours of `W(κ)` as triples (bit vector, index, twin number). -/
def isingColour : Fin 2 ≃ (Fin 1 → Fin 2) × Fin 1 × Fin 1 where
  toFun x := (fun _ => x, 0, 0)
  invFun p := p.1 0
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨s, a, k⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => by rw [Subsingleton.elim i 0], Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩

omit hn ho in
theorem isingTable_colour (s s' : Fin 1 → Fin 2) :
    isingTable κ (s 0) (s' 0) = SymPlGH.Structure.Grid.gridFactor (fun _ => κ) s s' := by
  simp [isingTable, SymPlGH.Structure.Grid.gridFactor]

omit hn in
theorem pow_four_ne_one : κ ^ 4 ≠ 1 := fun h => sq_ne_one ho (by
  have : (κ ^ 2 - 1) * (κ ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (eq_neg_of_add_eq_zero_left h') (sq_ne_neg_one ho))

omit hn ho in
theorem profileLaw_ones {e : ℕ} :
    ProfileLaw (fun (_ : Fin e → Fin 2) (_ : Fin 1) (_ : Fin 1) => (1 : ℂ)) (fun _ => 1) := by
  intro d
  refine ⟨phaseProfile (fun (_ : Fin e → Fin 2) (_ : Fin 1) (_ : Fin 1) => (1 : ℂ))
    (fun _ => 1) 0 0 d,
    fun a => ⟨1, Or.inl IsOfFinOrder.one, ?_⟩⟩
  rw [one_smul, Subsingleton.elim a 0]

omit hn ho in
theorem signLaw_ones {e : ℕ} :
    SignLaw (fun (_ : Fin e → Fin 2) (_ : Fin 1) (_ : Fin 1) => (1 : ℂ)) (fun _ => 1) := by
  intro d
  refine ⟨fun _ => false, fun s a => ?_⟩
  have h1 : SymPlGH.Structure.Grid.signCharacter (K := ℂ) (fun _ : Fin e => false) s = 1 := by
    simp [SymPlGH.Structure.Grid.signCharacter]
  rw [h1, one_smul]
  rfl

omit hn ho in
theorem isRootHadamard_one : IsRootHadamard (fun (_ _ : Fin 1) => (1 : ℂ)) :=
  ⟨fun _ _ => IsOfFinOrder.one, fun a b => by simp [Subsingleton.elim a b]⟩

omit hn ho in
/-- **`W(κ)` is in normal form**: one Ising bit with coupling `κ`, Hadamard
factor of order one, one twin of magnitude one, all phases one. -/
def isingNormalForm (hn : ‖κ‖ = 1) (ho : octic (κ ^ 2) = 0) : NormalForm (isingTable κ) where
  bits := 1
  order := 1
  twins := 1
  order_pos := one_pos
  twins_pos := one_pos
  colour := isingColour
  scale := 1
  scale_ne_zero := one_ne_zero
  coupling := fun _ => κ
  coupling_ne_zero := fun _ => ne_zero_of_norm hn
  coupling_pow_four_ne_one := fun _ => pow_four_ne_one ho
  hadamard := fun _ _ => 1
  hadamard_isRootHadamard := isRootHadamard_one
  hadamard_symm := fun _ _ => rfl
  magnitude := fun _ => 1
  magnitude_reduced := ⟨fun _ => one_ne_zero, fun _ _ _ => rfl⟩
  phase := fun _ _ _ => 1
  phase_root := fun _ _ _ => IsOfFinOrder.one
  entry := fun s _ _ s' _ _ => by
    change isingTable κ (s 0) (s' 0) = _
    rw [isingTable_colour]; ring
  profileLaw := profileLaw_ones
  signLaw := signLaw_ones

/-- `W(κ)` has a normal form. -/
theorem isingTable_hasNormalForm : HasNormalForm (isingTable κ) := ⟨isingNormalForm hn ho⟩

omit hn ho in
/-- **`W(κ)` is in bipartite normal form**, with the same data on both sides. -/
def isingBipartiteNormalForm (hn : ‖κ‖ = 1) (ho : octic (κ ^ 2) = 0) :
    BipartiteNormalForm (isingTable κ) where
  bits := 1
  order := 1
  rowTwins := 1
  colTwins := 1
  order_pos := one_pos
  rowTwins_pos := one_pos
  colTwins_pos := one_pos
  rowColour := isingColour
  colColour := isingColour
  scale := 1
  scale_ne_zero := one_ne_zero
  coupling := fun _ => κ
  coupling_ne_zero := fun _ => ne_zero_of_norm hn
  coupling_pow_four_ne_one := fun _ => pow_four_ne_one ho
  hadamard := fun _ _ => 1
  hadamard_isRootHadamard := isRootHadamard_one
  rowMagnitude := fun _ => 1
  colMagnitude := fun _ => 1
  rowMagnitude_reduced := ⟨fun _ => one_ne_zero, fun _ _ _ => rfl⟩
  colMagnitude_reduced := ⟨fun _ => one_ne_zero, fun _ _ _ => rfl⟩
  rowPhase := fun _ _ _ => 1
  colPhase := fun _ _ _ => 1
  rowPhase_root := fun _ _ _ => IsOfFinOrder.one
  colPhase_root := fun _ _ _ => IsOfFinOrder.one
  entry := fun s _ _ s' _ _ => by
    change isingTable κ (s 0) (s' 0) = _
    rw [isingTable_colour]; ring
  rowProfileLaw := profileLaw_ones
  rowSignLaw := signLaw_ones
  colProfileLaw := profileLaw_ones
  colSignLaw := signLaw_ones

/-- `W(κ)` has a bipartite normal form. -/
theorem isingTable_hasBipartiteNormalForm : HasBipartiteNormalForm (isingTable κ) :=
  ⟨isingBipartiteNormalForm hn ho⟩

end Counterexample

/-! ### Existence of the coupling -/

/-- The twelfth root of unity `w = √3/2 - i/2` is a root of `Φ₁₂`. -/
theorem cyclotomic_twelve_value :
    let w : ℂ := ((√3 : ℝ) : ℂ) / 2 - Complex.I / 2
    w ^ 4 - w ^ 2 + 1 = 0 := by
  intro w
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hi := Complex.I_sq
  simp only [w]
  set a : ℂ := ((√3 : ℝ) : ℂ)
  have hs' : a ^ 2 - 3 = 0 := by rw [hs]; ring
  have hi' : Complex.I ^ 2 + 1 = 0 := by rw [hi]; ring
  linear_combination (3 * Complex.I ^ 2 / 8 - Complex.I * a / 4 + a ^ 2 / 16 - 1 / 16) * hs' +
    (Complex.I ^ 2 / 16 - Complex.I * a / 4 + 13 / 16) * hi'

/-- **There are couplings as in the counterexample**: some `κ` with `|κ| = 1`
has `κ²` a root of the octic. -/
theorem exists_unit_coupling : ∃ κ : ℂ, ‖κ‖ = 1 ∧ octic (κ ^ 2) = 0 := by
  set w : ℂ := ((√3 : ℝ) : ℂ) / 2 - Complex.I / 2 with hw
  have hΦ : w ^ 4 - w ^ 2 + 1 = 0 := cyclotomic_twelve_value
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3pos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have s3big : (14 / 9 : ℝ) ≤ Real.sqrt 3 := by nlinarith
  have wre : w.re = Real.sqrt 3 / 2 := by simp [hw]
  have wim : w.im = -(1 / 2) := by simp [hw]
  -- a square root `u` of `w̄` with nonnegative real part
  obtain ⟨u, hu, hre⟩ : ∃ u : ℂ, u ^ 2 = conj w ∧ 0 ≤ u.re := by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (conj w) (by norm_num : 0 < 2)
    rcases le_total 0 v.re with h | h
    · exact ⟨v, hv, h⟩
    · exact ⟨-v, by rw [neg_sq, hv], by simp only [Complex.neg_re]; linarith⟩
  set c := u.re
  set d := u.im
  have e1 : c ^ 2 - d ^ 2 = Real.sqrt 3 / 2 := by
    have := congrArg Complex.re hu
    simp only [sq, Complex.mul_re, Complex.conj_re] at this
    rw [wre] at this; nlinarith [this]
  have e2 : c * d * 2 = 1 / 2 := by
    have := congrArg Complex.im hu
    simp only [sq, Complex.mul_im, Complex.conj_im] at this
    rw [wim] at this; linarith [this]
  have e3 : c ^ 2 + d ^ 2 = 1 := by
    have h4 : (c ^ 2 + d ^ 2) ^ 2 = (c ^ 2 - d ^ 2) ^ 2 + (2 * c * d) ^ 2 := by ring
    rw [e1, show 2 * c * d = 1 / 2 by linarith, div_pow, s3] at h4
    have h5 : (c ^ 2 + d ^ 2) ^ 2 = 1 := by linarith
    have h6 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
    nlinarith [h5, h6]
  have hc2 : 9 * c ^ 2 - 8 ≥ 0 := by nlinarith
  set q := Real.sqrt (9 * c ^ 2 - 8)
  have hq : q ^ 2 = 9 * c ^ 2 - 8 := Real.sq_sqrt hc2
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set r : ℝ := 3 * c - q
  have hrpos : 0 < r := by
    have : q < 3 * c := by nlinarith
    simp only [r]; linarith
  have hr : r ^ 2 - 6 * r * c + 8 = 0 := by simp only [r]; nlinarith [hq]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (r : ℂ) * u - 3 := ⟨_, rfl⟩
  have hzre : z.re = r * c - 3 := by rw [hz]; simp [c]
  have hzim : z.im = r * d := by rw [hz]; simp [d]
  have hnz : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply, hzre, hzim]; nlinarith [hr, e3]
  have hzc : z * conj z = 1 := by rw [Complex.mul_conj, hnz, Complex.ofReal_one]
  have hnu : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    change ((c * c + d * d : ℝ) : ℂ) = 1
    rw [show c * c + d * d = 1 by nlinarith [e3], Complex.ofReal_one]
  have hcu : conj u = w * u := by
    have : w = conj u ^ 2 := by rw [← map_pow, hu, Complex.conj_conj]
    rw [this]; linear_combination (-conj u) * hnu
  have hconjz : conj z = (r : ℂ) * conj u - 3 := by
    rw [hz]; simp [map_sub, map_mul, Complex.conj_ofReal, map_ofNat]
  have key : 3 * z + 1 = w * (z ^ 2 + 3 * z) := by
    have h1 : 3 + conj z = w * (3 + z) := by
      rw [hconjz, hcu, hz]; ring
    linear_combination z * h1 - hzc
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  refine ⟨κ, ?_, ?_⟩
  · have hz1 : ‖z‖ = 1 := by
      have h := Complex.sq_norm z
      rw [hnz] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp h
    have h1 : ‖κ‖ ^ 2 = 1 := by rw [← norm_pow, hκ, hz1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg κ) two_ne_zero).mp h1
  · rw [hκ, octic_eq, key]
    linear_combination (z ^ 2 + 3 * z) ^ 4 * hΦ

end SymPlGH.Paper.Procedure
