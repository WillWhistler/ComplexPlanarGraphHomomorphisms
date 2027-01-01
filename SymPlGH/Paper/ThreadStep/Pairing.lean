module

public import SymPlGH.Hardness.Sorted.ThreadTensor

/-!
# One step of a thread: four edges at a column vertex

A column vertex with four edges that form two pairs, each of an edge and a
conjugate edge, is summed over the indices of one class of columns. If the
first pair goes to two rows with the same summand, the sum vanishes unless
the second pair also goes to two rows with one summand and the two pairs have
the same coupling `κ^(s₁ + s₂) = κ^(s₃ + s₄)`. The statement is made with the
entries of the Hadamard factor themselves (`kev`), for every way of grouping
the four edges of a part into two such pairs, and in particular for the two
pairs of the new column vertex `c*` of a step.

Here a row label is `(g, s)`, a summand `g` and a bit vector `s`, and
`κ^δ = ∏_{δ_t = 1} κ_t` (`kappaPow`); the table `cubeT` is `I ⊗ ⊗_t W(κ_t)`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadStep

open Finset SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} (R : RatioCube lab ρ K)

/-- The coupling `κ^δ = ∏_{t : δ_t = 1} κ_t` of a bit vector `δ`. -/
def kappaPow (ρ : Fin e → ℝ) (δ : Fin e → Bool) : ℝ := ∏ t, if δ t then ρ t else 1

/-- The sum `s₁ + s₂` of two bit vectors. -/
def bitAdd (s₁ s₂ : Fin e → Bool) : Fin e → Bool := fun t => xor (s₁ t) (s₂ t)

theorem frameTable_eq_kappaPow (s₁ s₂ : Fin e → Bool) :
    frameTable ρ s₁ s₂ = kappaPow ρ (bitAdd s₁ s₂) := by
  unfold frameTable kappaPow bitAdd
  refine Finset.prod_congr rfl fun t _ => ?_
  cases s₁ t <;> cases s₂ t <;> simp

theorem kappaPow_ne_zero (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (δ : Fin e → Bool) : kappaPow ρ δ ≠ 0 := by
  unfold kappaPow
  refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
  split_ifs
  · exact (hρ t).1.ne'
  · exact one_ne_zero

/-- The summand of a row with full index `L r`. -/
def summand (L : ℕ → ι) (r : ℕ) : Fin k := (lbl (lab := lab) L r).1

/-- The bit vector of a row with full index `L r`. -/
def bits (L : ℕ → ι) (r : ℕ) : Fin e → Bool := (lbl (lab := lab) L r).2

/-- The sum over a class of the product of four `K`-edges, with the
`U`-factors taken out. -/
theorem sum_kev_four (L : ℕ → ι) (j : R.J) (x y z w : Edge) :
    ∑ c ∈ cols R j, kev K L c x * kev K L c y * kev K L c z * kev K L c w =
      (uev R L j x * uev R L j y * uev R L j z * uev R L j w) *
        ∑ c ∈ cols R j, ev R (lbl (lab := lab) L) j c x * ev R (lbl (lab := lab) L) j c y *
          ev R (lbl (lab := lab) L) j c z * ev R (lbl (lab := lab) L) j c w := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [kev_eq R L hc]
  ring

/-- **Four edges at a column vertex** (one step, part (ii)). Let a column
vertex have four edges, summed over the indices of one class `j` of columns,
that form two pairs of an edge and a conjugate edge: `x, y` to the rows
`b₁, b₂` and `z, w` to the rows `b₃, b₄`. If `b₁` and `b₂` have the same
summand, the sum of the product of the four entries vanishes unless `b₃` and
`b₄` have the same summand and `κ^(s(b₁) + s(b₂)) = κ^(s(b₃) + s(b₄))`. -/
theorem sum_four_edges_eq_zero (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (L : ℕ → ι) (j : R.J)
    {x y z w : Edge} (hxy : x.2 ≠ y.2) (hzw : z.2 ≠ w.2)
    (hsum : summand (lab := lab) L x.1 = summand (lab := lab) L y.1)
    (hne : ¬ (summand (lab := lab) L z.1 = summand (lab := lab) L w.1 ∧
      kappaPow ρ (bitAdd (bits (lab := lab) L x.1) (bits (lab := lab) L y.1)) =
        kappaPow ρ (bitAdd (bits (lab := lab) L z.1) (bits (lab := lab) L w.1)))) :
    ∑ c ∈ cols R j, kev K L c x * kev K L c y * kev K L c z * kev K L c w = 0 := by
  rw [sum_kev_four]
  refine mul_eq_zero_of_right _ ?_
  -- the pair values differ
  have hpv : pairVal ρ (lbl (lab := lab) L) (x.1, y.1) ≠ pairVal ρ (lbl (lab := lab) L) (z.1, w.1) := by
    simp only [pairVal, cubeT]
    change (if summand (lab := lab) L x.1 = summand (lab := lab) L y.1 then _ else _) ≠
      (if summand (lab := lab) L z.1 = summand (lab := lab) L w.1 then _ else _)
    simp only [hsum, ↓reduceIte]
    by_cases hzw' : summand (lab := lab) L z.1 = summand (lab := lab) L w.1
    · simp only [hzw', ↓reduceIte]
      intro h
      apply hne
      refine ⟨hzw', ?_⟩
      have h' := Complex.ofReal_injective h
      simpa [frameTable_eq_kappaPow, bits] using h'
    · simp only [hzw', ↓reduceIte]
      have := kappaPow_ne_zero hρ (bitAdd (bits (lab := lab) L x.1) (bits (lab := lab) L y.1))
      rw [← frameTable_eq_kappaPow] at this
      exact_mod_cast this
  by_contra hv
  apply hpv
  refine pairVal_eq_of_part (R := R) (cl := fun _ : Unit => j)
    (p := Part.empty () false x y z w) ?_ (Or.inl ⟨hxy, hzw, rfl, rfl⟩)
  simpa [partVal] using hv

/-- **Both pairings of the four edges of a part** (one step, part (ii)):
the vertex function `partK` of a column part with four edges vanishes for
every grouping `x, y | z, w` of its four edges into two pairs of an edge and
a conjugate edge, unless the condition of `sum_four_edges_eq_zero` holds. -/
theorem partK_empty_eq_zero (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (L : ℕ → ι) (cl : κ → R.J)
    {col : κ} {fz : Bool} {e₁ e₂ e₃ e₄ x y z w : Edge}
    (hperm : [x, y, z, w].Perm [e₁, e₂, e₃, e₄]) (hxy : x.2 ≠ y.2) (hzw : z.2 ≠ w.2)
    (hsum : summand (lab := lab) L x.1 = summand (lab := lab) L y.1)
    (hne : ¬ (summand (lab := lab) L z.1 = summand (lab := lab) L w.1 ∧
      kappaPow ρ (bitAdd (bits (lab := lab) L x.1) (bits (lab := lab) L y.1)) =
        kappaPow ρ (bitAdd (bits (lab := lab) L z.1) (bits (lab := lab) L w.1)))) :
    partK R L cl (.empty col fz e₁ e₂ e₃ e₄) = 0 := by
  have h0 := sum_four_edges_eq_zero R hρ L (cl col) hxy hzw hsum hne
  rw [← h0]
  simp only [partK]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := (hperm.map (kev K L c)).prod_eq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
  linear_combination -this

/-- **The two pairs of the new column vertex** (one step, part (ii), the
case of `c*`): at a step at the corner of the edges `f` (to `a'`) and `t` (to
`a`) with the rows `r`, `r'`, the column vertex `c*` has the pairs `t, A` (to
`a` and `r`) and `A', f` (to `r'` and `a'`). If `a` and `r` have the same
summand, its vertex function vanishes unless `r'` and `a'` have the same
summand and `κ^(s(a) + s(r)) = κ^(s(r') + s(a'))`. -/
theorem partK_cstar_eq_zero (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (L : ℕ → ι) (cl : κ → R.J)
    {col : κ} {fz : Bool} {f t : Edge} {r r' : ℕ}
    (hsum : summand (lab := lab) L t.1 = summand (lab := lab) L r)
    (hne : ¬ (summand (lab := lab) L r' = summand (lab := lab) L f.1 ∧
      kappaPow ρ (bitAdd (bits (lab := lab) L t.1) (bits (lab := lab) L r)) =
        kappaPow ρ (bitAdd (bits (lab := lab) L r') (bits (lab := lab) L f.1)))) :
    partK R L cl (.empty col fz t (r, !t.2) (r', !f.2) f) = 0 :=
  partK_empty_eq_zero R hρ L cl (List.Perm.refl _) (by cases t.2 <;> simp)
    (by cases f.2 <;> simp) hsum hne

end SymPlGH.Paper.ThreadStep
