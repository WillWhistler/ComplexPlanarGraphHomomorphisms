module

public import SymPlGH.Paper.AllGraphs.HadamardGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gadget `K_{4,4}` on the twinned double

For the twinned double `M(H)` of a real Hadamard matrix `H` (the bipartite
double of `H^± = H ⊗ (1 -1; -1 1)`), the value of the gadget `K_{4,4}` with two
terminals on one side is `Σ_{x,y} S(a,b,x,y)⁴`, with
`S(a,b,x,y) = Σ_c M(a,c) M(b,c) M(x,c) M(y,c)`. At terminal colours on the shore
`false` with indices `i`, `j`, the four twin signs at each colour `c` cancel and
`S = 2 (±1) T(i,j,x,y)` when `x`, `y` lie on the same shore, `0` otherwise; so the
value is `64 Σ_{x,y} T(i,j,x,y)⁴`. Exchanging the shores turns `M(H)` into
`M(Hᵀ)`. If `H` fails the group condition, this gives two colours `a`, `b` on one
shore at which the value has a positive diagonal entry, a positive entry at
`(a, b)` and a nonzero `2 × 2` minor.
-/

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Paper.Example SymPlGH.Paper.RealHadamard
open scoped BigOperators

variable {q : ℕ}

/-- `S(a,b,x,y) = Σ_c M(a,c) M(b,c) M(x,c) M(y,c)` for the twinned double `M = M(H)`. -/
def twinnedFourSum (H : Matrix (Fin q) (Fin q) ℤ) (a b x y : Colour q) : ℤ :=
  ∑ c, twinnedDouble H a c * twinnedDouble H b c * twinnedDouble H x c * twinnedDouble H y c

/-- The value of the gadget `K_{4,4}` on the twinned double at terminal colours
`a`, `b`: `Σ_{x,y} S(a,b,x,y)⁴`. -/
def twinnedK44 (H : Matrix (Fin q) (Fin q) ℤ) (a b : Colour q) : ℤ :=
  ∑ x, ∑ y, twinnedFourSum H a b x y ^ 4

theorem twinnedFourSum_false (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) (t t' : Bool)
    (x y : Colour q) :
    twinnedFourSum H (false, i, t) (false, j, t') x y =
      if x.1 = false ∧ y.1 = false then
        2 * (-1) ^ (t.toNat + t'.toNat + x.2.2.toNat + y.2.2.toNat) * fourRowSum H i j x.2.1 y.2.1
      else 0 := by
  obtain ⟨sx, ix, tx⟩ := x
  obtain ⟨sy, iy, ty⟩ := y
  unfold twinnedFourSum fourRowSum
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases sx <;> cases sy <;> simp [twinnedDouble, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem twinnedFourSum_false_pow (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) (t t' : Bool)
    (x y : Colour q) :
    twinnedFourSum H (false, i, t) (false, j, t') x y ^ 4 =
      if x.1 = false ∧ y.1 = false then 16 * fourRowSum H i j x.2.1 y.2.1 ^ 4 else 0 := by
  rw [twinnedFourSum_false]
  split_ifs
  · rw [mul_pow, mul_pow, ← pow_mul,
      Even.neg_one_pow ⟨(t.toNat + t'.toNat + x.2.2.toNat + y.2.2.toNat) * 2, by ring⟩]
    ring
  · simp

/-- At terminal colours on the shore `false`, the gadget value is
`64 Σ_{x,y} T(i,j,x,y)⁴`. -/
theorem twinnedK44_false (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) (t t' : Bool) :
    twinnedK44 H (false, i, t) (false, j, t') = 64 * fourRowMoment H i j := by
  unfold twinnedK44 fourRowMoment
  simp only [twinnedFourSum_false_pow]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Exchanging the shores of colours. -/
def shoreFlip : Colour q ≃ Colour q where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem twinnedDouble_shoreFlip (H : Matrix (Fin q) (Fin q) ℤ) (x y : Colour q) :
    twinnedDouble H (shoreFlip x) (shoreFlip y) = twinnedDouble H.transpose x y := by
  obtain ⟨sx, ix, tx⟩ := x
  obtain ⟨sy, iy, ty⟩ := y
  cases sx <;> cases sy <;> simp [twinnedDouble, shoreFlip, Matrix.transpose_apply]

theorem twinnedFourSum_shoreFlip (H : Matrix (Fin q) (Fin q) ℤ) (a b x y : Colour q) :
    twinnedFourSum H (shoreFlip a) (shoreFlip b) (shoreFlip x) (shoreFlip y) =
      twinnedFourSum H.transpose a b x y := by
  unfold twinnedFourSum
  rw [← shoreFlip.sum_comp]
  simp only [twinnedDouble_shoreFlip]

theorem twinnedK44_shoreFlip (H : Matrix (Fin q) (Fin q) ℤ) (a b : Colour q) :
    twinnedK44 H (shoreFlip a) (shoreFlip b) = twinnedK44 H.transpose a b := by
  unfold twinnedK44
  rw [← shoreFlip.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← shoreFlip.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twinnedFourSum_shoreFlip]

theorem twinnedK44_comm (H : Matrix (Fin q) (Fin q) ℤ) (a b : Colour q) :
    twinnedK44 H a b = twinnedK44 H b a := by
  unfold twinnedK44 twinnedFourSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem twinnedK44_nonneg (H : Matrix (Fin q) (Fin q) ℤ) (a b : Colour q) :
    0 ≤ twinnedK44 H a b :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity

theorem isRealHadamard_transpose {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) :
    IsRealHadamard H.transpose where
  entry a b := hH.entry b a
  mul_transpose := by rw [Matrix.transpose_transpose]; exact hH.transpose_mul

/-- A real Hadamard matrix failing the row half of the group condition gives
two indices whose four-row moment lies strictly between `0` and `q⁵`. -/
theorem exists_fourRowMoment_lt {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hgc : ¬ ∀ l l', rowProducts H l = rowProducts H l') :
    ∃ i j, 0 < fourRowMoment H i j ∧ fourRowMoment H i j < (q : ℤ) ^ 5 := by
  obtain ⟨i, j, x, hw⟩ := exists_triple_of_not_rowProducts hH hgc
  exact ⟨i, j, fourRowMoment_pos hH i j, fourRowMoment_lt hH i j x hw⟩

theorem twinnedK44_minor_false {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hgc : ¬ ∀ l l', rowProducts H l = rowProducts H l') :
    ∃ a b : Colour q, 0 < twinnedK44 H a a ∧ 0 < twinnedK44 H a b ∧
      twinnedK44 H a a * twinnedK44 H b b - twinnedK44 H a b * twinnedK44 H b a ≠ 0 := by
  obtain ⟨i, j, hpos, hlt⟩ := exists_fourRowMoment_lt hH hgc
  have hq : 0 < q := Fin.pos i
  refine ⟨(false, i, false), (false, j, false), ?_, ?_, ?_⟩
  · rw [twinnedK44_false, fourRowMoment_self hH]
    positivity
  · rw [twinnedK44_false]
    positivity
  · rw [twinnedK44_comm H (false, j, false) (false, i, false), twinnedK44_false, twinnedK44_false,
      twinnedK44_false, fourRowMoment_self hH, fourRowMoment_self hH]
    have hq5 : (0 : ℤ) < (q : ℤ) ^ 5 := by positivity
    nlinarith

/-- **The gadget value of a real Hadamard matrix failing the group condition.**
There are colours `a`, `b` of the twinned double at which the value of the
gadget `K_{4,4}` has a positive diagonal entry at `a`, a positive entry at
`(a, b)`, and a nonzero minor on `{a, b}`. -/
theorem exists_twinnedK44_minor {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hgc : ¬ GroupCondition H) :
    ∃ a b : Colour q, 0 < twinnedK44 H a a ∧ 0 < twinnedK44 H a b ∧
      twinnedK44 H a a * twinnedK44 H b b - twinnedK44 H a b * twinnedK44 H b a ≠ 0 := by
  by_cases hrow : ∀ l l', rowProducts H l = rowProducts H l'
  · have hcol : ¬ ∀ l l', rowProducts H.transpose l = rowProducts H.transpose l' :=
      fun hcol => hgc ⟨hrow, hcol⟩
    obtain ⟨a, b, h1, h2, h3⟩ := twinnedK44_minor_false (isRealHadamard_transpose hH) hcol
    refine ⟨shoreFlip a, shoreFlip b, ?_, ?_, ?_⟩ <;>
      simpa only [twinnedK44_shoreFlip]
  · exact twinnedK44_minor_false hH hrow

end SymPlGH.Paper.AllGraphs
