module

public import SymPlGH.Paper.ProcedurePurifiedExponents
public import SymPlGH.Paper.Choices.Adjacency

@[expose] public section

attribute [local simp] Function.swap

/-!
# Step 4 on a presented table: `N` is a product over the bits

Let `K` be a table with a reduced presentation (scalar `λ`, couplings `κ_j`,
root-of-unity phases and Hadamard factor, words `s(x)`, `u(y)`) whose classes
have one size on each side. Then
`|K(x, y)| = |λ| ∏_j |κ_j|^{[s_j(x) ≠ u_j(y)]}` and
`U(x, y) = C ∏_j β_j^{[s_j(x) ≠ u_j(y)]}` with `β_j = c_j(1)/c_j(0)`
(Section 40), both tables of the form `C ∏_j t_j^{[s_j ≠ u_j]}`
(`IsWordTable`). For such tables the exponent of Step 4 is additive over the
bits: `l(v(x, y)) = l(v_0) + ∑_{j : s_j(x) ≠ u_j(y)} w_j`
(`ExponentData.exponent_eq_sum`), with `w_j` the exponent of a position whose
words differ in the bit `j` alone, minus that of a position whose words agree.

**`w_j ≠ 0` when the couplings are roots of unity times positive rationals**
(`ExponentData.bitWeight_ne_zero`), as they are on a purified block: if
`w_j = 0` then `|κ_j|` and `β_j` are roots of unity; a positive rational of
absolute value a root of unity is `1`, so `κ_j` is a root of unity, and then
`β_j` is not (`axis_visible`). This is the one place where the purification
is used. Hence `N = 2^{l(v)}` has the form `c ∏_j ν_j^{[s_j ≠ u_j]}` with
`0 < ν_j = 2^{w_j} ≠ 1` (`ExponentData.is_cube_product`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate

variable {l r : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-! ### Tables that are products over the bits -/

/-- The table is `T(x, y) = C ∏_j t_j^{[s_j(x) ≠ u_j(y)]}` with `C ≠ 0`. -/
structure IsWordTable (T : Fin l → Fin r → ℂ) (s : Fin l → E → Bool) (u : Fin r → E → Bool) (C : ℂ)
    (t : E → ℂ) : Prop where
  C_ne_zero : C ≠ 0
  t_ne_zero : ∀ j, t j ≠ 0
  entry : ∀ x y, T x y = C * ∏ j, (if s x j = u y j then 1 else t j)

section WordTable

variable {T : Fin l → Fin r → ℂ} {s : Fin l → E → Bool} {u : Fin r → E → Bool} {C : ℂ} {t : E → ℂ}

omit [DecidableEq E] in
theorem IsWordTable.ne_zero (h : IsWordTable T s u C t) (x : Fin l) (y : Fin r) : T x y ≠ 0 := by
  rw [h.entry]
  exact mul_ne_zero h.C_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    · exact one_ne_zero
    · exact h.t_ne_zero j)

/-- The bits where the two words differ. -/
def diffBits (a b : E → Bool) : Finset E := Finset.univ.filter fun j => a j ≠ b j

omit [DecidableEq E] in
theorem prod_ite_eq_prod_diffBits {M : Type} [CommMonoid M] (a b : E → Bool) (f : E → M) :
    ∏ j, (if a j = b j then 1 else f j) = ∏ j ∈ diffBits a b, f j := by
  unfold diffBits
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : a j = b j <;> simp [h]

omit [DecidableEq E] in
theorem IsWordTable.div_base (h : IsWordTable T s u C t) {x₀ : Fin l} {y₀ : Fin r}
    (h₀ : s x₀ = u y₀)
    (x : Fin l) (y : Fin r) : T x y / T x₀ y₀ = ∏ j ∈ diffBits (s x) (u y), t j := by
  rw [h.entry x₀ y₀, h₀, Finset.prod_eq_one fun j _ => ite_eq_left rfl, mul_one, h.entry,
    mul_div_cancel_left₀ _ h.C_ne_zero, prod_ite_eq_prod_diffBits]

theorem diffBits_flipBit (a : E → Bool) (j : E) : diffBits (flipBit a j) a = {j} := by
  ext i
  unfold diffBits
  by_cases h : i = j
  · subst h; simp [flipBit_self]
  · simp [flipBit_of_ne _ h, h]

theorem IsWordTable.div_flip (h : IsWordTable T s u C t) {x₀ : Fin l} {y₀ : Fin r}
    (h₀ : s x₀ = u y₀)
    {x : Fin l} {j : E} (hx : s x = flipBit (s x₀) j) : T x y₀ / T x₀ y₀ = t j := by
  rw [h.div_base h₀, hx, ← h₀, diffBits_flipBit, Finset.prod_singleton]

/-- The exponent table of the relation `T(x, y)/T(x₀, y₀) = ∏_{j ∈ D} T(x_j, y₀)/T(x₀, y₀)`. -/
def bitRelation (x₀ : Fin l) (y₀ : Fin r) (xs : E → Fin l) (D : Finset E) (x : Fin l) (y : Fin r) :
    Fin l → Fin r → ℤ :=
  (unitVector x y - unitVector x₀ y₀) - ∑ j ∈ D, (unitVector (xs j) y₀ - unitVector x₀ y₀)

/-- The relation holds exactly in a word table. -/
theorem IsWordTable.entryProduct_bitRelation (h : IsWordTable T s u C t) {x₀ : Fin l} {y₀ : Fin r}
    (h₀ : s x₀ = u y₀) {xs : E → Fin l} (hxs : ∀ j, s (xs j) = flipBit (s x₀) j)
    (x : Fin l) (y : Fin r) :
    entryProduct T (bitRelation x₀ y₀ xs (diffBits (s x) (u y)) x y) = 1 := by
  have hT := h.ne_zero
  unfold bitRelation
  rw [entryProduct_sub hT, entryProduct_sub hT, entryProduct_finset_sum hT, entryProduct_unitVector,
    entryProduct_unitVector, h.div_base h₀]
  have hj : ∀ j, entryProduct T (unitVector (xs j) y₀ - unitVector x₀ y₀) = t j := fun j => by
    rw [entryProduct_sub hT, entryProduct_unitVector, entryProduct_unitVector,
      h.div_flip h₀ (hxs j)]
  rw [Finset.prod_congr rfl fun j _ => hj j]
  exact div_self (Finset.prod_ne_zero_iff.mpr fun j _ => h.t_ne_zero j)

omit [Fintype E] [DecidableEq E] in
theorem pairing_bitRelation (x₀ : Fin l) (y₀ : Fin r) (xs : E → Fin l) (D : Finset E) (x : Fin l)
    (y : Fin r) (n : Fin l → Fin r → ℤ) :
    pairing (bitRelation x₀ y₀ xs D x y) n = (n x y - n x₀ y₀) - ∑ j ∈ D,
      (n (xs j) y₀ - n x₀ y₀) := by
  unfold bitRelation
  rw [pairing_sub, pairing_sub, pairing_sum, pairing_unitVector, pairing_unitVector]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [pairing_sub, pairing_unitVector, pairing_unitVector]

end WordTable

/-! ### The two tables of a presentation -/

section Presented

variable {K : Fin l → Fin r → ℂ} (G : GridPresentation K)

/-- `|K| = |λ| ∏_j |κ_j|^{[s_j ≠ u_j]}`. -/
theorem isWordTable_abs :
    IsWordTable (absTable K) G.leftWord G.rightWord (‖G.scale‖ : ℂ) fun j => (‖G.axis j‖ : ℂ) where
  C_ne_zero := by exact_mod_cast norm_ne_zero_iff.mpr G.scale_ne_zero
  t_ne_zero j := by exact_mod_cast norm_ne_zero_iff.mpr (G.axis_ne_zero j)
  entry x y := by
    unfold absTable
    rw [G.entry, norm_mul, norm_mul, norm_mul, norm_mul, norm_tors (G.leftPhase_torsion x),
      norm_tors (G.rightPhase_torsion y), norm_tors (G.core_torsion _ _), wordFactor, norm_prod]
    push_cast
    simp only [mul_one]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp

/-- `U = C ∏_j β_j^{[s_j ≠ u_j]}`, `β_j = c_j(1)/c_j(0)` (Section 40). -/
theorem isWordTable_path (hU : UniformClasses K) (x₀ : Fin l) (y₀ : Fin r) :
    IsWordTable (pathRatio K) G.leftWord G.rightWord
      ((G.pathScalar (rowClassSize K x₀) (rowClassSize (transposeTable K) y₀)) *
        ∏ j, cubicFactor (G.axis j) false false) fun j => flipRatio (G.axis j) where
  C_ne_zero := by
    obtain ⟨lf, rf⟩ := G.fibres_of_uniform hU x₀ y₀
    exact mul_ne_zero (G.pathScalar_ne_zero lf rf x₀ y₀)
      (Finset.prod_ne_zero_iff.mpr fun j _ => cubicFactor_ne_zero _ _ _)
  t_ne_zero j := div_ne_zero (cubicFactor_ne_zero _ _ _) (cubicFactor_ne_zero _ _ _)
  entry x y := by
    obtain ⟨lf, rf⟩ := G.fibres_of_uniform hU x₀ y₀
    rw [G.pathRatio_eq lf rf x y, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    unfold GridPresentation.pathWord prodTable
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    have h0 := cubicFactor_ne_zero (G.axis j) false false
    by_cases e : G.leftWord x j = G.rightWord y j
    · rw [e, ite_eq_left rfl, mul_one]
      cases G.rightWord y j <;> rfl
    · rw [ite_eq_right e]
      unfold flipRatio
      rw [mul_div_cancel₀ _ h0]
      revert e
      cases G.leftWord x j <;> cases G.rightWord y j <;> intro e <;>
        first | exact absurd rfl e | rfl

end Presented

/-! ### The exponent is additive over the bits -/

section Additive

variable {K : Fin l → Fin r → ℂ} (Ed : ExponentData K) {s : Fin l → E → Bool} {u : Fin r → E → Bool}
  {CV CU : ℂ} {tV tU : E → ℂ}

/-- **The exponent of Step 4 is additive over the bits.** -/
theorem ExponentData.exponent_eq_sum (hV : IsWordTable (absTable K) s u CV tV)
    (hP : IsWordTable (pathRatio K) s u CU tU) {x₀ : Fin l} {y₀ : Fin r} (h₀ : s x₀ = u y₀)
    {xs : E → Fin l} (hxs : ∀ j, s (xs j) = flipBit (s x₀) j) (x : Fin l) (y : Fin r) :
    Ed.exponent x y =
      Ed.exponent x₀ y₀ + ∑ j ∈ diffBits (s x) (u y),
        (Ed.exponent (xs j) y₀ - Ed.exponent x₀ y₀) := by
  have e := Ed.pairing_eq_zero (bitRelation x₀ y₀ xs (diffBits (s x) (u y)) x y)
    (by rw [hV.entryProduct_bitRelation h₀ hxs]; exact IsOfFinOrder.one)
    (by rw [hP.entryProduct_bitRelation h₀ hxs]; exact IsOfFinOrder.one)
  rw [pairing_bitRelation] at e
  linarith

/-- A positive rational that is a root of unity is `1`. -/
theorem rat_eq_one_of_torsion {q : ℚ} (hq : 0 < q) (h : IsOfFinOrder ((q : ℝ) : ℂ)) : q = 1 := by
  have := norm_tors h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hq)] at this
  exact_mod_cast this

/-- **`w_j ≠ 0`** for a coupling that is a root of unity times a positive
rational, at a presentation of `K` with no coupling `±i`. -/
theorem ExponentData.bitWeight_ne_zero (G : GridPresentation K) (red : G.Reduced)
    (hU : UniformClasses K)
    (Ed : ExponentData K) {x₀ : Fin l} {y₀ : Fin r}
    (h₀ : G.leftWord x₀ = G.rightWord y₀) {j : G.Axis}
    {x : Fin l} (hx : G.leftWord x = flipBit (G.leftWord x₀) j)
    (hpur : ∃ (τ : ℂ) (q : ℚ), IsOfFinOrder τ ∧ 0 < q ∧ G.axis j = τ * q) :
    Ed.exponent x y₀ ≠ Ed.exponent x₀ y₀ := by
  intro he
  have hK : ∀ x y, K x y ≠ 0 := G.table_ne_zero
  have hP : ∀ x y, pathRatio K x y ≠ 0 := G.pathRatio_ne_zero hU
  obtain ⟨h1, h2⟩ := (Ed.exponent_eq_iff hK hP x y₀ x₀ y₀).mp he
  rw [(isWordTable_abs G).div_flip h₀ hx] at h1
  rw [(isWordTable_path G hU x₀ y₀).div_flip h₀ hx] at h2
  obtain ⟨τ, q, hτ, hq, hκ⟩ := hpur
  have hnorm : ‖G.axis j‖ = (q : ℝ) := by
    rw [hκ, norm_mul, norm_tors hτ, one_mul]
    have : ((q : ℂ)) = ((q : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hq)]
  rw [hnorm] at h1
  have q1 := rat_eq_one_of_torsion hq h1
  have hκτ : G.axis j = τ := by rw [hκ, q1]; simp
  exact axis_visible (G.axis_ne_one j) (G.axis_ne_neg_one j) (red j).1 (red j).2 one_ne_zero
    ⟨by rw [pow_one, hκτ]; exact hτ, by rw [pow_one]; exact h2⟩

end Additive

/-! ### `N` is a product over the bits -/

theorem two_zpow_sum {ι : Type} (S : Finset ι) (f : ι → ℤ) :
    (2 : ℝ) ^ (∑ i ∈ S, f i) = ∏ i ∈ S, (2 : ℝ) ^ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ two_ne_zero, ih]

/-- **The table `N` of Step 4 on a purified presentation**:
`N = c ∏_j ν_j^{[s_j ≠ u_j]}` with `c > 0` and `0 < ν_j ≠ 1`, when every
coupling is a root of unity times a positive rational. -/
theorem ExponentData.is_cube_product [NeZero r] {K : Fin l → Fin r → ℂ} (G : GridPresentation K)
    (red : G.Reduced)
    (hU : UniformClasses K) (Ed : ExponentData K)
    (hpur : ∀ j, ∃ (τ : ℂ) (q : ℚ), IsOfFinOrder τ ∧ 0 < q ∧ G.axis j = τ * q) :
    ∃ (c : ℝ) (ν : G.Axis → ℝ), IsCubeProduct Ed.table G.leftWord G.rightWord c ν := by
  set y₀ : Fin r := 0
  obtain ⟨x₀, -, hx₀⟩ := G.left_onto (G.rightCore y₀) (G.rightWord y₀)
  have h₀ : G.leftWord x₀ = G.rightWord y₀ := hx₀
  have hxs : ∀ j, ∃ x, G.leftWord x = flipBit (G.leftWord x₀) j := fun j =>
    let ⟨x, _, hx⟩ := G.left_onto (G.rightCore y₀) (flipBit (G.leftWord x₀) j); ⟨x, hx⟩
  choose xs hxs using hxs
  set n₀ := Ed.exponent x₀ y₀
  set w : G.Axis → ℤ := fun j => Ed.exponent (xs j) y₀ - n₀
  refine ⟨(2 : ℝ) ^ n₀, fun j => (2 : ℝ) ^ w j,
    ⟨by positivity, fun j => by positivity, fun j => ?_, ?_⟩⟩
  · intro h1
    have hw : w j = 0 := by
      exact zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
        (show (2 : ℝ) ^ w j = (2 : ℝ) ^ (0 : ℤ) by rw [h1, zpow_zero])
    exact Ed.bitWeight_ne_zero G red hU h₀ (hxs j) (hpur j) (by simp only [w] at hw; linarith)
  · intro x y
    unfold ExponentData.table
    rw [Ed.exponent_eq_sum (isWordTable_abs G) (isWordTable_path G hU x₀ y₀) h₀ hxs x y,
      zpow_add₀ two_ne_zero, two_zpow_sum]
    unfold bitProduct
    rw [prod_ite_eq_prod_diffBits]

end SymPlGH.Paper.Procedure
