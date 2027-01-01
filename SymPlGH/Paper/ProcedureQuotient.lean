module

public import SymPlGH.Paper.ProcedureLaws
public import SymPlGH.Paper.Choices.Adjacency

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block with its magnitudes divided out

Steps 1 to 7 of the procedure on the block itself. Let `A` be a rectangular
block with a bipartite normal form `F`.

* *Step 1*: two rows are proportional exactly when they have the same bit
  vector and the same index (`rowsProportional_iff_form`).
* *Step 2*: the procedure chooses numbers `ρ(x)`, one for each row, that
  capture the quotients of proportional rows modulo roots of unity, take
  values pairwise different modulo roots of unity, and occur equally often in
  every class of proportional rows (`AlignedMagnitudes`). The magnitudes of
  `F` are such a choice (`alignedMagnitudes_form`), and every such choice is
  `ρ(x) = c φ(ρ_k) ρ_k` with one constant `c` and roots of unity `φ` depending
  on the magnitude `ρ_k` of the row only (`AlignedMagnitudes.scale`).
* *Step 3*: dividing the entries by `ρ(x) ρ'(y)` gives the table
  `A⁰ = A/(ρ ρ')` (`quotientTable`), which has a reduced presentation with
  the bit vectors, indices, Hadamard factor and couplings of `F` and the phases
  of `F` divided by `φ` (`quotientPresentation`), and classes of one size
  (`uniformClasses_quotient`).
* *Steps 4, 5 and 7*: on `A⁰` the declared rigidity tests read the bit vectors
  (`sameWordRows_quotient_iff`), the cube (`adjacentRows_quotient_iff`) and
  the indices (`sameCoreRows_quotient_iff`), and likewise on the columns.
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix
open Classical

variable {l r : ℕ}

/-! ### Step 2: the magnitudes chosen by the procedure -/

/-- **Aligned magnitudes** (Step 2): nonzero numbers `ρ(x)` on the rows whose
quotients on proportional rows are the quotients of the rows modulo roots of
unity, which differ by a root of unity only when equal, and each of which
occurs equally often in every class of proportional rows. -/
structure AlignedMagnitudes (A : Fin l → Fin r → ℂ) (ρ : Fin l → ℂ) : Prop where
  ne_zero : ∀ x, ρ x ≠ 0
  twin : ∀ x x' y, RowsProportional A x x' → IsOfFinOrder (A x y / A x' y / (ρ x / ρ x'))
  reduced : ∀ x x', IsOfFinOrder (ρ x / ρ x') → ρ x = ρ x'
  uniform : ∀ x x' v, (Finset.univ.filter fun z => RowsProportional A z x ∧ ρ z = v).card =
    (Finset.univ.filter fun z => RowsProportional A z x' ∧ ρ z = v).card

/-- `ρ = c φ(μ) μ`: one constant and roots of unity depending on `μ` only. -/
structure MagScale {X : Type} (ρ μ : X → ℂ) where
  c : ℂ
  c_ne_zero : c ≠ 0
  φ : ℂ → ℂ
  φ_torsion : ∀ v, IsOfFinOrder (φ v)
  eq : ∀ x, ρ x = c * φ (μ x) * μ x

/-- The magnitudes themselves, with `c = 1` and `φ = 1`. -/
def MagScale.refl {X : Type} (μ : X → ℂ) : MagScale μ μ where
  c := 1
  c_ne_zero := one_ne_zero
  φ := fun _ => 1
  φ_torsion := fun _ => IsOfFinOrder.one
  eq := fun x => by ring

/-- **Step 3**: the block with the chosen magnitudes divided out. -/
def quotientTable (A : Fin l → Fin r → ℂ) (ρ : Fin l → ℂ) (ρ' : Fin r → ℂ) : Fin l → Fin r → ℂ :=
  fun x y => A x y / (ρ x * ρ' y)

theorem rowsProportional_quotient_iff {A : Fin l → Fin r → ℂ} {ρ : Fin l → ℂ} {ρ' : Fin r → ℂ}
    (hρ : ∀ x, ρ x ≠ 0) (hρ' : ∀ y, ρ' y ≠ 0) (x x' : Fin l) :
    RowsProportional (quotientTable A ρ ρ') x x' ↔ RowsProportional A x x' := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c * ρ x / ρ x', div_ne_zero (mul_ne_zero hc (hρ x)) (hρ x'), fun y => ?_⟩
    have e := h y
    unfold quotientTable at e
    have := hρ x; have := hρ x'; have := hρ' y
    field_simp at e
    field_simp
    linear_combination e
  · rintro ⟨c, hc, h⟩
    refine ⟨c * ρ x' / ρ x, div_ne_zero (mul_ne_zero hc (hρ x')) (hρ x), fun y => ?_⟩
    unfold quotientTable
    rw [h y]
    have := hρ x; have := hρ x'; have := hρ' y
    field_simp

/-! ### The data of a bipartite normal form on the colours -/

namespace BipartiteData

variable {A : Fin l → Fin r → ℂ} (F : BipartiteNormalForm A)

/-- The word, index, magnitude and phase of a row and of a column. -/
abbrev rw (x : Fin l) : Fin F.bits → Bool := colourWord F.rowColour x
abbrev ri (x : Fin l) : Fin F.order := colourIndex F.rowColour x
abbrev rm (x : Fin l) : ℂ := colourMag F.rowColour F.rowMagnitude x
abbrev rp (x : Fin l) : ℂ := colourPhase F.rowColour F.rowPhase x
abbrev cw (y : Fin r) : Fin F.bits → Bool := colourWord F.colColour y
abbrev ci (y : Fin r) : Fin F.order := colourIndex F.colColour y
abbrev cm (y : Fin r) : ℂ := colourMag F.colColour F.colMagnitude y
abbrev cp (y : Fin r) : ℂ := colourPhase F.colColour F.colPhase y

theorem entry_colour (x : Fin l) (y : Fin r) :
    A x y = F.scale * wordFactor F.coupling (rw F x) (cw F y) * F.hadamard (ri F x) (ci F y) *
      rm F x * cm F y * rp F x * cp F y := by
  have e := F.entry (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2
    (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at e
  rw [e, ← wordFactor_decide]
  rfl

theorem rp_torsion (x : Fin l) : IsOfFinOrder (rp F x) := F.rowPhase_root _ _ _
theorem cp_torsion (y : Fin r) : IsOfFinOrder (cp F y) := F.colPhase_root _ _ _
theorem rm_ne_zero (x : Fin l) : rm F x ≠ 0 := F.rowMagnitude_reduced.1 _
theorem cm_ne_zero (y : Fin r) : cm F y ≠ 0 := F.colMagnitude_reduced.1 _

/-- A row with given word, index and twin number. -/
def rowOf (s : Fin F.bits → Bool) (a : Fin F.order) (k : Fin F.rowTwins) : Fin l :=
  F.rowColour.symm (fun j => boolBit (s j), a, k)

def colOf (s : Fin F.bits → Bool) (a : Fin F.order) (k : Fin F.colTwins) : Fin r :=
  F.colColour.symm (fun j => boolBit (s j), a, k)

theorem rw_rowOf (s a k) : rw F (rowOf F s a k) = s := by
  funext j; simp [rowOf, colourWord, decide_boolBit]
theorem ri_rowOf (s a k) : ri F (rowOf F s a k) = a := by simp [rowOf, colourIndex]
theorem cw_colOf (s a k) : cw F (colOf F s a k) = s := by
  funext j; simp [colOf, colourWord, decide_boolBit]
theorem ci_colOf (s a k) : ci F (colOf F s a k) = a := by simp [colOf, colourIndex]

end BipartiteData

open BipartiteData

/-! ### Step 3: the presentation of the quotient -/

section Presentation

variable {A : Fin l → Fin r → ℂ} (F : BipartiteNormalForm A) {ρ : Fin l → ℂ} {ρ' : Fin r → ℂ}

/-- The moment of a class as a linear functional of its profile: each
magnitude `v` weighted by `φ(v)^{-d}`. -/
theorem labelMoment_eq_sum {e m n : ℕ} (word : Fin n → Fin e → Bool)
    (index : Fin n → Fin m) (mag θ : Fin n → ℂ) (φ : ℂ → ℂ) (a : Fin m) (s : Fin e → Bool) (d : ℕ) :
    labelMoment index word (fun x => θ x / φ (mag x)) a s d =
      ∑ v ∈ Finset.univ.image mag, (φ v)⁻¹ ^ d * colourProfile word index mag θ s a d v := by
  unfold labelMoment colourProfile
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (mag x)]
  · by_cases h : index x = a ∧ word x = s
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1, rfl⟩, div_eq_mul_inv, mul_pow, mul_comm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.1, h'.1⟩), mul_zero]
  · intro v _ hv
    rw [ite_eq_right (fun h' => hv h'.2.2.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_image_of_mem mag (Finset.mem_univ x)) h

/-- The moment law of a presentation from the sign law of the profiles. -/
theorem momentLaw_of_colourSignLaw {e m n : ℕ} (word : Fin n → Fin e → Bool) (index : Fin n → Fin m)
    (mag θ : Fin n → ℂ) (φ : ℂ → ℂ) (hS : ColourSignLaw word index mag θ) :
    MomentLaw index word (fun x => θ x / φ (mag x)) := by
  intro d
  obtain ⟨b, hb⟩ := hS d
  refine ⟨b, fun a s => ?_⟩
  rw [labelMoment_eq_sum, labelMoment_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hb]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem fibre_card_rows (a : Fin F.order) (s : Fin F.bits → Bool) :
    (Finset.univ.filter fun x => ri F x = a ∧ rw F x = s).card = F.rowTwins := by
  classical
  rw [← Fintype.card_fin F.rowTwins, ← Finset.card_univ]
  refine Finset.card_bij (fun x _ => (F.rowColour x).2.2) (fun _ _ => Finset.mem_univ _)
    (fun x hx x' hx' e => ?_) (fun k _ => ⟨rowOf F s a k, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    apply F.rowColour.injective
    have h1 : (F.rowColour x).1 = (F.rowColour x').1 := by
      rw [(colourWord_eq_iff _ _ _).mp hx.2, (colourWord_eq_iff _ _ _).mp hx'.2]
    have h2 : (F.rowColour x).2.1 = (F.rowColour x').2.1 := hx.1.trans hx'.1.symm
    exact Prod.ext h1 (Prod.ext h2 e)
  · simp [ri_rowOf, rw_rowOf]
  · simp [rowOf]

theorem fibre_card_cols (a : Fin F.order) (s : Fin F.bits → Bool) :
    (Finset.univ.filter fun y => ci F y = a ∧ cw F y = s).card = F.colTwins := by
  classical
  rw [← Fintype.card_fin F.colTwins, ← Finset.card_univ]
  refine Finset.card_bij (fun y _ => (F.colColour y).2.2) (fun _ _ => Finset.mem_univ _)
    (fun y hy y' hy' e => ?_) (fun k _ => ⟨colOf F s a k, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    apply F.colColour.injective
    have h1 : (F.colColour y).1 = (F.colColour y').1 := by
      rw [(colourWord_eq_iff _ _ _).mp hy.2, (colourWord_eq_iff _ _ _).mp hy'.2]
    have h2 : (F.colColour y).2.1 = (F.colColour y').2.1 := hy.1.trans hy'.1.symm
    exact Prod.ext h1 (Prod.ext h2 e)
  · simp [ci_colOf, cw_colOf]
  · simp [colOf]

variable (R : MagScale ρ (rm F)) (R' : MagScale ρ' (cm F))
include R R'

/-- **Step 3, the presentation of `A⁰ = A/(ρρ')`**: the words, indices,
Hadamard factor and couplings of `F`, the scalar divided by `c c'`, and the
phases of `F` divided by the roots of unity `φ`. -/
def quotientPresentation : GridPresentation (quotientTable A ρ ρ') where
  Core := Fin F.order
  Axis := Fin F.bits
  leftCore := ri F
  leftWord := rw F
  rightCore := ci F
  rightWord := cw F
  left_onto a s := ⟨rowOf F s a ⟨0, F.rowTwins_pos⟩, ri_rowOf F _ _ _, rw_rowOf F _ _ _⟩
  right_onto a s := ⟨colOf F s a ⟨0, F.colTwins_pos⟩, ci_colOf F _ _ _, cw_colOf F _ _ _⟩
  scale := F.scale / (R.c * R'.c)
  scale_ne_zero := div_ne_zero F.scale_ne_zero (mul_ne_zero R.c_ne_zero R'.c_ne_zero)
  leftPhase x := rp F x / R.φ (rm F x)
  rightPhase y := cp F y / R'.φ (cm F y)
  leftPhase_torsion x := tors_div (rp_torsion F x) (R.φ_torsion _)
  rightPhase_torsion y := tors_div (cp_torsion F y) (R'.φ_torsion _)
  core := F.hadamard
  core_torsion := F.hadamard_isRootHadamard.1
  hadamard := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_fin]
    have h := F.hadamard_isRootHadamard.2 a b
    have hs : ∀ a b, star (F.hadamard a b) = (F.hadamard a b)⁻¹ := fun a b =>
      eq_inv_of_mul_eq_one_right (mul_conj_tors (F.hadamard_isRootHadamard.1 a b))
    simp only [← hs] at h
    rw [h]
    split_ifs <;> simp
  axis := F.coupling
  axis_ne_zero := F.coupling_ne_zero
  axis_ne_one j h := F.coupling_pow_four_ne_one j (by rw [h]; norm_num)
  axis_ne_neg_one j h := F.coupling_pow_four_ne_one j (by rw [h]; norm_num)
  entry x y := by
    unfold quotientTable
    rw [entry_colour F x y, R.eq x, R'.eq y]
    have := R.c_ne_zero; have := R'.c_ne_zero
    have := (R.φ_torsion (rm F x)).isUnit.ne_zero
    have := (R'.φ_torsion (cm F y)).isUnit.ne_zero
    have := rm_ne_zero F x; have := cm_ne_zero F y
    field_simp
  leftMoment := momentLaw_of_colourSignLaw _ _ _ _ R.φ ((signLaw_iff _ _ _).mp F.rowSignLaw)
  rightMoment := momentLaw_of_colourSignLaw _ _ _ _ R'.φ ((signLaw_iff _ _ _).mp F.colSignLaw)

theorem quotientPresentation_reduced : (quotientPresentation F R R').Reduced := fun j =>
  ⟨fun h => F.coupling_pow_four_ne_one j (by
      change F.coupling j = Complex.I at h; rw [h, Complex.I_pow_four]),
    fun h => F.coupling_pow_four_ne_one j (by
      change F.coupling j = -Complex.I at h; rw [h, neg_pow, Complex.I_pow_four]; norm_num)⟩

/-- The classes of proportional rows of `A⁰` all have `t` rows, and those of
columns `t'` columns. -/
theorem uniformClasses_quotient : UniformClasses (quotientTable A ρ ρ') := by
  set G := quotientPresentation F R R'
  refine ⟨fun x x' => ?_, fun y y' => ?_⟩
  · rw [G.rowClassSize_eq, G.rowClassSize_eq]
    exact (fibre_card_rows F _ _).trans (fibre_card_rows F _ _).symm
  · rw [G.transpose.rowClassSize_eq, G.transpose.rowClassSize_eq]
    exact (fibre_card_cols F _ _).trans (fibre_card_cols F _ _).symm

omit R' in
theorem rho_ne_zero (x : Fin l) : ρ x ≠ 0 := by
  rw [R.eq x]
  exact mul_ne_zero (mul_ne_zero R.c_ne_zero ((R.φ_torsion _).isUnit.ne_zero))
    (rm_ne_zero F x)

omit R in
theorem rho'_ne_zero (y : Fin r) : ρ' y ≠ 0 := by
  rw [R'.eq y]
  exact mul_ne_zero (mul_ne_zero R'.c_ne_zero ((R'.φ_torsion _).isUnit.ne_zero))
    (cm_ne_zero F y)

/-- **Step 4** on `A⁰`: same bit vector. -/
theorem sameWordRows_quotient_iff (x x' : Fin l) :
    SameWordRows (quotientTable A ρ ρ') x x' ↔ rw F x = rw F x' :=
  (quotientPresentation F R R').sameWordRows_iff (quotientPresentation_reduced F R R')
    (uniformClasses_quotient F R R') x x'

/-- **Step 4** on the columns of `A⁰`. -/
theorem sameWordCols_quotient_iff (y y' : Fin r) :
    SameWordRows (transposeTable (quotientTable A ρ ρ')) y y' ↔ cw F y = cw F y' :=
  (quotientPresentation F R R').sameWordCols_iff (quotientPresentation_reduced F R R')
    (uniformClasses_quotient F R R') y y'

/-- **Step 5** on `A⁰`: adjacent bit vectors. -/
theorem adjacentRows_quotient_iff (x x' : Fin l) :
    AdjacentRows (quotientTable A ρ ρ') x x' ↔ hammingDist (rw F x) (rw F x') = 1 :=
  (quotientPresentation F R R').adjacentRows_iff (quotientPresentation_reduced F R R')
    (uniformClasses_quotient F R R') x x'

/-- **Step 5** on the columns of `A⁰`. -/
theorem adjacentCols_quotient_iff (y y' : Fin r) :
    AdjacentRows (transposeTable (quotientTable A ρ ρ')) y y' ↔
      hammingDist (cw F y) (cw F y') = 1 :=
  (quotientPresentation F R R').transpose.adjacentRows_iff (quotientPresentation_reduced F R R')
    (uniformClasses_quotient F R R').transpose y y'

/-- **Step 7** on `A⁰`: same index. -/
theorem sameCoreRows_quotient_iff (y₀ : Fin r) (x x' : Fin l) :
    SameCoreRows (quotientTable A ρ ρ') y₀ x x' ↔ ri F x = ri F x' :=
  (quotientPresentation F R R').sameCoreRows_iff (quotientPresentation_reduced F R R')
    (uniformClasses_quotient F R R') y₀ x x'

/-- **Step 7** on the columns of `A⁰`. -/
theorem sameCoreCols_quotient_iff (x₀ : Fin l) (y y' : Fin r) :
    SameCoreRows (transposeTable (quotientTable A ρ ρ')) x₀ y y' ↔ ci F y = ci F y' :=
  (quotientPresentation F R R').transpose.sameCoreRows_iff (quotientPresentation_reduced F R R')
    (uniformClasses_quotient F R R').transpose x₀ y y'

end Presentation

/-! ### Step 2: the magnitudes of a form are aligned, and every aligned choice is theirs -/

section Aligned

variable {A : Fin l → Fin r → ℂ} (F : BipartiteNormalForm A)

/-- Two rows of `A` are proportional exactly when they have the same index and the same word. -/
theorem rowsProportional_iff_form (x x' : Fin l) :
    RowsProportional A x x' ↔ ri F x = ri F x' ∧ rw F x = rw F x' := by
  rw [← rowsProportional_quotient_iff (rho_ne_zero F (MagScale.refl (rm F)))
    (rho'_ne_zero F (MagScale.refl (cm F)))]
  exact (quotientPresentation F (MagScale.refl (rm F)) (MagScale.refl (cm F))).rowsProportional_iff
    x x'

/-- The count of a magnitude in a class of rows is the count of twin numbers. -/
theorem card_class_mag (x : Fin l) (v : ℂ) :
    (Finset.univ.filter fun z => RowsProportional A z x ∧ rm F z = v).card =
      (Finset.univ.filter fun k => F.rowMagnitude k = v).card := by
  classical
  refine Finset.card_bij (fun z _ => (F.rowColour z).2.2) (fun z hz => ?_)
    (fun z hz z' hz' e => ?_) (fun k hk => ⟨rowOf F (rw F x) (ri F x) k, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowsProportional_iff_form F] at hz hz'
    apply F.rowColour.injective
    have h1 : (F.rowColour z).1 = (F.rowColour z').1 := by
      rw [(colourWord_eq_iff _ _ _).mp (hz.1.2.trans hz'.1.2.symm)]
      exact boolBit_decide_fun (F.rowColour z').1
    exact Prod.ext h1 (Prod.ext (hz.1.1.trans hz'.1.1.symm) e)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨(rowsProportional_iff_form F _ _).mpr ⟨ri_rowOf F _ _ _, rw_rowOf F _ _ _⟩, ?_⟩
    simpa [rowOf, colourMag] using hk
  · simp [rowOf]

/-- **Step 2, existence**: the magnitudes of a form are aligned. -/
theorem alignedMagnitudes_form : AlignedMagnitudes A (rm F) where
  ne_zero := rm_ne_zero F
  twin x x' y h := by
    rw [rowsProportional_iff_form F] at h
    rw [entry_colour F x y, entry_colour F x' y, h.1, h.2]
    have := rm_ne_zero F x; have := rm_ne_zero F x'
    have := (rp_torsion F x').isUnit.ne_zero
    have := (cp_torsion F y).isUnit.ne_zero
    have := F.scale_ne_zero
    have := wordFactor_ne_zero F.coupling_ne_zero (rw F x') (cw F y)
    have := (F.hadamard_isRootHadamard.1 (ri F x') (ci F y)).isUnit.ne_zero
    have e : F.scale * wordFactor F.coupling (rw F x') (cw F y) * F.hadamard (ri F x') (ci F y) *
        rm F x * cm F y * rp F x * cp F y /
        (F.scale * wordFactor F.coupling (rw F x') (cw F y) * F.hadamard (ri F x') (ci F y) *
          rm F x' * cm F y * rp F x' * cp F y) / (rm F x / rm F x') = rp F x / rp F x' := by
      have := cm_ne_zero F y
      field_simp
    rw [e]
    exact tors_div (rp_torsion F x) (rp_torsion F x')
  reduced x x' h := F.rowMagnitude_reduced.2 _ _ h
  uniform x x' v := by rw [card_class_mag, card_class_mag]

/-- The product of an aligned choice over a class of proportional rows is the
same for every class. -/
theorem AlignedMagnitudes.prod_class {ρ : Fin l → ℂ} (hρ : AlignedMagnitudes A ρ) (x x' : Fin l) :
    ∏ z ∈ Finset.univ.filter (fun z => RowsProportional A z x), ρ z =
      ∏ z ∈ Finset.univ.filter (fun z => RowsProportional A z x'), ρ z := by
  classical
  have fib : ∀ w : Fin l, ∏ z ∈ Finset.univ.filter (fun z => RowsProportional A z w), ρ z =
      ∏ v ∈ Finset.univ.image ρ,
        v ^ (Finset.univ.filter fun z => RowsProportional A z w ∧ ρ z = v).card := by
    intro w
    rw [← Finset.prod_fiberwise_of_maps_to' (g := ρ) (t := Finset.univ.image ρ)
      (fun i _ => Finset.mem_image_of_mem ρ (Finset.mem_univ i)) (fun v => v)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_const, Finset.filter_filter]
  rw [fib, fib]
  exact Finset.prod_congr rfl fun v _ => by rw [hρ.uniform x x' v]

/-- The product over a class of rows as a product over the twin numbers. -/
theorem prod_class_eq (f : Fin l → ℂ) (x : Fin l) :
    ∏ z ∈ Finset.univ.filter (fun z => RowsProportional A z x), f z =
      ∏ k, f (rowOf F (rw F x) (ri F x) k) := by
  classical
  symm
  refine Finset.prod_bij (fun k _ => rowOf F (rw F x) (ri F x) k) (fun k _ => ?_)
    (fun k _ k' _ e => ?_) (fun z hz => ?_) (fun k _ => rfl)
  · simp [rowsProportional_iff_form F, ri_rowOf, rw_rowOf]
  · have := congrArg (fun z => (F.rowColour z).2.2) e
    simpa [rowOf] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowsProportional_iff_form F] at hz
    refine ⟨(F.rowColour z).2.2, Finset.mem_univ _, ?_⟩
    apply F.rowColour.injective
    simp only [rowOf, Equiv.apply_symm_apply]
    refine Prod.ext ?_ (Prod.ext hz.1.symm rfl)
    rw [← hz.2]
    exact boolBit_decide_fun _

theorem isOfFinOrder_prod {n : Type} [Fintype n] (f : n → ℂ) (hf : ∀ i, IsOfFinOrder (f i)) :
    IsOfFinOrder (∏ i, f i) :=
  (CommMonoid.mem_torsion ℂ _).mp (Submonoid.prod_mem _ fun i _ =>
    (CommMonoid.mem_torsion ℂ _).mpr (hf i))

/-- The ratio `u(x) = ρ(x)/ρ_k` of an aligned choice to the magnitudes of the
form. -/
def alignRatio (ρ : Fin l → ℂ) (x : Fin l) : ℂ := ρ x / rm F x

theorem AlignedMagnitudes.ratio_twin {ρ : Fin l → ℂ} (hρ : AlignedMagnitudes A ρ) {x x' : Fin l}
    (h : RowsProportional A x x') : IsOfFinOrder (alignRatio F ρ x / alignRatio F ρ x') := by
  obtain ⟨y⟩ : Nonempty (Fin r) := ⟨colOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.colTwins_pos⟩⟩
  have t := hρ.twin x x' y h
  rw [rowsProportional_iff_form F] at h
  have e : A x y / A x' y / (ρ x / ρ x') =
      (alignRatio F ρ x / alignRatio F ρ x')⁻¹ * (rp F x / rp F x') := by
    rw [entry_colour F x y, entry_colour F x' y, h.1, h.2]
    unfold alignRatio
    have := rm_ne_zero F x; have := rm_ne_zero F x'
    have := (rp_torsion F x').isUnit.ne_zero
    have := (rp_torsion F x).isUnit.ne_zero
    have := (cp_torsion F y).isUnit.ne_zero
    have := F.scale_ne_zero
    have := wordFactor_ne_zero F.coupling_ne_zero (rw F x') (cw F y)
    have := (F.hadamard_isRootHadamard.1 (ri F x') (ci F y)).isUnit.ne_zero
    have := cm_ne_zero F y
    have := hρ.ne_zero x; have := hρ.ne_zero x'
    field_simp
  rw [e] at t
  have t2 : IsOfFinOrder ((alignRatio F ρ x / alignRatio F ρ x')⁻¹) := by
    have := t.mul (tors_inv (tors_div (rp_torsion F x) (rp_torsion F x')))
    rwa [mul_assoc, mul_inv_cancel₀ (div_ne_zero ((rp_torsion F x).isUnit.ne_zero)
      ((rp_torsion F x').isUnit.ne_zero)), mul_one] at this
  simpa using tors_inv t2

/-- **Step 2, uniqueness**: every aligned choice is `ρ(x) = c u(x) ρ_k` with
`u(x)/u(x')` a root of unity for all rows. -/
theorem AlignedMagnitudes.ratio_all {ρ : Fin l → ℂ} (hρ : AlignedMagnitudes A ρ) (x x' : Fin l) :
    IsOfFinOrder (alignRatio F ρ x / alignRatio F ρ x') := by
  classical
  have hu : ∀ z, alignRatio F ρ z ≠ 0 := fun z => div_ne_zero (hρ.ne_zero z) (rm_ne_zero F z)
  -- reduce to the representatives of twin number `0`
  set k₀ : Fin F.rowTwins := ⟨0, F.rowTwins_pos⟩
  have toRep : ∀ z, IsOfFinOrder (alignRatio F ρ z / alignRatio F ρ
    (rowOf F (rw F z) (ri F z) k₀)) :=
    fun z => hρ.ratio_twin F ((rowsProportional_iff_form F _ _).mpr
      ⟨(ri_rowOf F _ _ _).symm, (rw_rowOf F _ _ _).symm⟩)
  -- the product over a class
  have prodC : ∀ z, ∏ k, ρ (rowOf F (rw F z) (ri F z) k) =
      alignRatio F ρ (rowOf F (rw F z) (ri F z) k₀) ^ F.rowTwins *
        (∏ k, alignRatio F ρ (rowOf F (rw F z) (ri F z) k) /
          alignRatio F ρ (rowOf F (rw F z) (ri F z) k₀)) * ∏ k, F.rowMagnitude k := by
    intro z
    set u0 := alignRatio F ρ (rowOf F (rw F z) (ri F z) k₀)
    have hu0 : u0 ≠ 0 := hu _
    have step : ∏ k, ρ (rowOf F (rw F z) (ri F z) k) = ∏ k, (u0 *
        (alignRatio F ρ (rowOf F (rw F z) (ri F z) k) / u0) * F.rowMagnitude k) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have hm : rm F (rowOf F (rw F z) (ri F z) k) = F.rowMagnitude k := by simp [rowOf, colourMag]
      have hk := F.rowMagnitude_reduced.1 k
      unfold alignRatio
      rw [hm]
      field_simp
    rw [step, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have tauT : ∀ z, IsOfFinOrder (∏ k, alignRatio F ρ (rowOf F (rw F z) (ri F z) k) /
      alignRatio F ρ (rowOf F (rw F z) (ri F z) k₀)) := fun z =>
    isOfFinOrder_prod _ fun k => hρ.ratio_twin F ((rowsProportional_iff_form F _ _).mpr
      ⟨by rw [ri_rowOf, ri_rowOf], by rw [rw_rowOf, rw_rowOf]⟩)
  have eqP : ∏ k, ρ (rowOf F (rw F x) (ri F x) k) = ∏ k, ρ (rowOf F (rw F x') (ri F x') k) := by
    rw [← prod_class_eq F ρ x, ← prod_class_eq F ρ x', hρ.prod_class]
  rw [prodC, prodC] at eqP
  have hM : ∏ k, F.rowMagnitude k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
    F.rowMagnitude_reduced.1 k
  set u := alignRatio F ρ (rowOf F (rw F x) (ri F x) k₀)
  set u' := alignRatio F ρ (rowOf F (rw F x') (ri F x') k₀)
  have hpow : (u / u') ^ F.rowTwins =
      (∏ k, alignRatio F ρ (rowOf F (rw F x') (ri F x') k) /
          alignRatio F ρ (rowOf F (rw F x') (ri F x') k₀)) /
        (∏ k, alignRatio F ρ (rowOf F (rw F x) (ri F x) k) /
          alignRatio F ρ (rowOf F (rw F x) (ri F x) k₀)) := by
    have h1 := (tauT x).isUnit.ne_zero
    have h2 := hu (rowOf F (rw F x') (ri F x') k₀)
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ h2) h1]
    apply mul_right_cancel₀ hM
    linear_combination eqP
  have hT : IsOfFinOrder (u / u') :=
    IsOfFinOrder.of_pow (by rw [hpow]; exact tors_div (tauT x') (tauT x)) F.rowTwins_pos.ne'
  have e : alignRatio F ρ x / alignRatio F ρ x' =
      (alignRatio F ρ x / u) * (u / u') / (alignRatio F ρ x' / u') := by
    have h1 := hu x'
    have h2 : u ≠ 0 := hu _
    have h3 : u' ≠ 0 := hu _
    field_simp
  rw [e]
  exact tors_div ((toRep x).mul hT) (toRep x')

open Classical in
/-- **Step 2, the shape of an aligned choice**: `ρ(x) = c φ(ρ_k) ρ_k`. -/
def AlignedMagnitudes.scale {ρ : Fin l → ℂ} (hρ : AlignedMagnitudes A ρ) : MagScale ρ (rm F) where
  c := alignRatio F ρ (rowOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩)
  c_ne_zero := div_ne_zero (hρ.ne_zero _) (rm_ne_zero F _)
  φ v := if h : ∃ z, rm F z = v then alignRatio F ρ h.choose /
      alignRatio F ρ (rowOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩) else 1
  φ_torsion v := by
    split_ifs
    · exact hρ.ratio_all F _ _
    · exact IsOfFinOrder.one
  eq x := by
    have hex : ∃ z, rm F z = rm F x := ⟨x, rfl⟩
    rw [dite_eq_left hex]
    set z := hex.choose
    have hz : rm F z = rm F x := hex.choose_spec
    have same : ρ z = ρ x := by
      apply hρ.reduced
      have e : ρ z / ρ x = alignRatio F ρ z / alignRatio F ρ x := by
        unfold alignRatio; rw [hz]; have := rm_ne_zero F x; field_simp
      rw [e]; exact hρ.ratio_all F z x
    have hc := div_ne_zero (hρ.ne_zero (rowOf F (fun _ => false) ⟨0, F.order_pos⟩
      ⟨0, F.rowTwins_pos⟩))
      (rm_ne_zero F (rowOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩))
    have hb1 := hρ.ne_zero (rowOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩)
    have hb2 := rm_ne_zero F (rowOf F (fun _ => false) ⟨0, F.order_pos⟩ ⟨0, F.rowTwins_pos⟩)
    unfold alignRatio at hc ⊢
    rw [hz, same]
    have := rm_ne_zero F x
    field_simp

end Aligned

end SymPlGH.Paper.Procedure
