module

public import SymPlGH.Problem.MinimalStarCubeCharts

/-!
# Restriction fibres on the subgroup sides of a cube

When two columns agree on one subgroup side, their ratio is
constant on its affine row span. The other cube sides can vary
through the spanning shifted rows and give the same restriction
fibres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FlatStarCube

open scoped Classical
open SymPlGH.TwoSorted.CharacterRows

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Finite G]
variable {H : Matrix (Fin q) (Fin q) ℂ} {Q : FlatStarCube H}
variable {coord : Fin q ↪ G} (column : Fin q → AddChar G ℂ)

private theorem ratio_ne_zero (χ : AddChar G ℂ) (x : G) : χ x ≠ 0 :=
  norm_ne_zero_iff.mp ((χ.norm_apply x).trans_ne one_ne_zero)

private theorem ratio_mul_column (j k : Fin q) (x : G) :
    (column j - column k) x * column k x = column j x := by
  rw [AddChar.sub_apply', div_mul_cancel₀ _ (ratio_ne_zero (column k) x)]

private theorem ratio_eq_of_mem_span (j k : Fin q) {I : Type*} (rows : I → G) (x : G) (s : ℂ)
    (constant : ∀ i, (column j - column k) (rows i) = s)
    (inside : values column x ∈ span column rows) : (column j - column k) x = s := by
  let difference : (Fin q → ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.proj j - s • LinearMap.proj k
  have contain : span column rows ≤ LinearMap.ker difference := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change column j (rows i) - s * column k (rows i) = 0
    rw [← constant i, ratio_mul_column column j k, sub_self]
  have eq := LinearMap.mem_ker.mp (contain inside)
  change column j x - s * column k x = 0 at eq
  exact mul_right_cancel₀ (ratio_ne_zero (column k) x)
    ((ratio_mul_column column j k x).trans (sub_eq_zero.mp eq))

variable (entry : ∀ i j, H i j = column j (coord i))
variable (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
variable (torsion : ∀ i j, H i j ^ period = 1)
variable (first : SubgroupSide coord Q.first) (mid : SubgroupSide coord Q.middle)
variable (last : SubgroupSide coord Q.last)

include entry hadamard period odd torsion

private theorem ratio_one_on_first_middle_of_last (ambientPeriod : ∀ g : G, period • g = 0)
    (j k : Fin q) (agrees : ∀ v : last.subgroup, (column j - column k) v.val = 1) :
    (∀ v : first.subgroup, (column j - column k) v.val = 1) ∧
      (∀ v : mid.subgroup, (column j - column k) v.val = 1) := by
  let ratio := column j - column k
  have constant (c : {c // c ∈ Q.last}) : ratio (coord c.val) = ratio (coord last.base) := by
    obtain ⟨v, eq⟩ := (last.covers c.val).mp c.property
    first | rw [← eq, last.translated, AddChar.map_add_eq_mul, agrees, mul_one] | (rw [← eq, last.translated, AddChar.map_add_eq_mul, agrees]; dsimp only; rw [mul_one])
  have onSum (a b : Fin q) (aIn : a ∈ Q.first) (bIn : b ∈ Q.middle) :
      ratio (-coord a + 2 • coord b) = ratio (coord last.base) := by
    apply ratio_eq_of_mem_span column j k (fun c : {c // c ∈ Q.last} => coord c.val) _
      (ratio (coord last.base)) constant
    rw [← Q.span_doubledMiddle_eq_last coord column entry hadamard period odd torsion a aIn]
    exact values_mem_span column (fun c : {c // c ∈ Q.middle} => -coord a + 2 • coord c.val) ⟨b, bIn⟩
  let base := -coord first.base + 2 • coord mid.base
  have baseRead : ratio base = ratio (coord last.base) :=
    onSum first.base mid.base first.baseIn mid.baseIn
  constructor
  · intro v
    have firstRowIn := (first.covers (first.row v)).mpr ⟨v, rfl⟩
    have read := onSum (first.row v) mid.base firstRowIn mid.baseIn
    have sum : -coord (first.row v) + 2 • coord mid.base = base + -v.val := by
      rw [first.translated]
      unfold base
      abel
    rw [sum, AddChar.map_add_eq_mul, ← baseRead] at read
    have inverse : ratio (-v.val) = 1 :=
      mul_left_cancel₀ (ratio_ne_zero ratio base) (read.trans (mul_one _).symm)
    simpa only [AddChar.map_neg_eq_inv, inv_eq_one] using inverse
  · intro v
    have midRowIn := (mid.covers (mid.row v)).mpr ⟨v, rfl⟩
    have read := onSum first.base (mid.row v) first.baseIn midRowIn
    have sum : -coord first.base + 2 • coord (mid.row v) = base + 2 • v.val := by
      rw [mid.translated, nsmul_add]
      unfold base
      abel
    rw [sum, AddChar.map_add_eq_mul, ← baseRead] at read
    have double : ratio (2 • v.val) = 1 :=
      mul_left_cancel₀ (ratio_ne_zero ratio base) (read.trans (mul_one _).symm)
    have square : ratio v.val ^ 2 = 1 := by
      simpa only [AddChar.map_nsmul_eq_pow] using double
    have power : ratio v.val ^ period = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, ambientPeriod, AddChar.map_zero_eq_one]
    obtain ⟨n, periodValue⟩ := odd
    rw [periodValue, pow_add, pow_mul, square, one_pow, pow_one, one_mul] at power
    exact power

include first in
private theorem ratio_one_on_last_of_middle (j k : Fin q)
    (agrees : ∀ v : mid.subgroup, (column j - column k) v.val = 1) :
    ∀ v : last.subgroup, (column j - column k) v.val = 1 := by
  let ratio := column j - column k
  let base := -coord first.base + 2 • coord mid.base
  have constant (b : {i // i ∈ Q.middle}) : ratio (-coord first.base + 2 • coord b.val) = ratio base := by
    obtain ⟨v, eq⟩ := (mid.covers b.val).mp b.property
    have sum : -coord first.base + 2 • coord (mid.row v) = base + 2 • v.val := by
      rw [mid.translated, nsmul_add]
      unfold base
      abel
    first | rw [← eq, sum, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, agrees, one_pow, mul_one] | (rw [← eq, sum, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, agrees]; dsimp only; rw [one_pow, mul_one])
  have lastConstant (c : {i // i ∈ Q.last}) : ratio (coord c.val) = ratio base := by
    apply ratio_eq_of_mem_span column j k
      (fun b : {i // i ∈ Q.middle} => -coord first.base + 2 • coord b.val) _ (ratio base) constant
    rw [Q.span_doubledMiddle_eq_last coord column entry hadamard period odd torsion first.base first.baseIn]
    exact values_mem_span column (fun d : {i // i ∈ Q.last} => coord d.val) c
  intro v
  have cIn := (last.covers (last.row v)).mpr ⟨v, rfl⟩
  have read := lastConstant ⟨last.row v, cIn⟩
  have baseRead := lastConstant ⟨last.base, last.baseIn⟩
  change ratio (coord (last.row v)) = _ at read
  rw [last.translated, AddChar.map_add_eq_mul, ← baseRead] at read
  exact mul_left_cancel₀ (ratio_ne_zero ratio (coord last.base)) (read.trans (mul_one _).symm)

/-- The same pairs of columns agree on each of the three subgroup
sides. -/
theorem columnRatios_trivialOn_sides_iff (ambientPeriod : ∀ g : G, period • g = 0) (j k : Fin q) :
    ((∀ v : first.subgroup, (column j - column k) v.val = 1) ↔
      (∀ v : last.subgroup, (column j - column k) v.val = 1)) ∧
    ((∀ v : mid.subgroup, (column j - column k) v.val = 1) ↔
      (∀ v : last.subgroup, (column j - column k) v.val = 1)) := by
  have fromLast := ratio_one_on_first_middle_of_last column entry hadamard period odd torsion
    first mid last ambientPeriod j k
  refine ⟨⟨?_, fun agrees => (fromLast agrees).1⟩,
    ⟨ratio_one_on_last_of_middle column entry hadamard period odd torsion first mid last j k,
      fun agrees => (fromLast agrees).2⟩⟩
  intro agrees
  exact (ratio_one_on_first_middle_of_last (Q := Q.swapOuter) column entry hadamard period odd torsion
    last mid first ambientPeriod j k agrees).1

end SymPlGH.TwoSorted.FlatStarCube
