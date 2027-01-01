module

public import SymPlGH.Paper.OrderEight.GroupTypeComparison
public import SymPlGH.Paper.OrderEightFamily.Defs

/-!
# Bicharacters of a finite abelian group of exponent dividing four, by generators

The comparison of Section 50.6 runs over the finite abelian groups `Ξ` in which `4a = 0` for all
`a`. Every bicharacter `b` of such a group takes fourth roots of unity as values,
`b(a, a') = i^(β(a, a'))`, and it is fixed by its values on pairs of generators. A *model* is a
group with a list of generators `e₁, …, e_r`, coefficients `a = ∑ cᵢ(a) eᵢ`, orders `oᵢ eᵢ = 0`,
and a numbering of the unordered pairs of generators. A parameter `p` assigns an exponent to each
unordered pair, and its exponent form is `β_p(a, a') = ∑ᵢⱼ cᵢ(a) cⱼ(a') p(i, j)`.

`bicharacterEquiv`: the nondegenerate symmetric bicharacters of a valid model correspond exactly
to the parameters `p` that are admissible (`oᵢ p(i, j) = 0`), whose form is additive, and whose
form is nondegenerate. The last two conditions are finite checks.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

open SymPlGH.Paper.OrderEight

/-! ### Fourth roots of unity

`cpow k = i^k` for `k ∈ ℤ/4` and the four fourth roots of unity `IsFourthRoot` are those of
`OrderEightFamily`. -/

export SymPlGH.Paper.OrderEightFamily (cpow IsFourthRoot)

theorem I_pow_mod (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem cpow_add (a b : ZMod 4) : cpow (a + b) = cpow a * cpow b := by
  rw [cpow, cpow, cpow, ZMod.val_add, I_pow_mod, pow_add]

theorem cpow_zero' : cpow 0 = 1 := by simp [cpow]
theorem cpow_one' : cpow 1 = Complex.I := by show Complex.I ^ 1 = Complex.I; exact pow_one _
theorem cpow_two' : cpow 2 = -1 := by show Complex.I ^ 2 = -1; exact Complex.I_sq
theorem cpow_three' : cpow 3 = -Complex.I := by
  show Complex.I ^ 3 = -Complex.I; rw [pow_succ, Complex.I_sq]; ring

theorem eq_zero_of_cpow_eq_one {k : ZMod 4} (h : cpow k = 1) : k = 0 := by
  fin_cases k
  · rfl
  · exfalso; rw [show (⟨1, by decide⟩ : Fin 4) = (1 : ZMod 4) from rfl, cpow_one'] at h
    have := congrArg Complex.re h
    simp at this
  · exfalso; rw [show (⟨2, by decide⟩ : Fin 4) = (2 : ZMod 4) from rfl, cpow_two'] at h
    norm_num at h
  · exfalso; rw [show (⟨3, by decide⟩ : Fin 4) = (3 : ZMod 4) from rfl, cpow_three'] at h
    have := congrArg Complex.re h
    simp at this

theorem cpow_injective : Function.Injective cpow := by
  intro a b h
  have hb : cpow b ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h1 : cpow (a - b) = 1 := by
    have := cpow_add b (a - b)
    rw [add_sub_cancel, h] at this
    exact (mul_eq_left₀ hb).mp this.symm
  exact sub_eq_zero.mp (eq_zero_of_cpow_eq_one h1)

theorem cpow_ne_zero (k : ZMod 4) : cpow k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

theorem cpow_natCast_mul (d : ℕ) (a : ZMod 4) : cpow ((d : ZMod 4) * a) = cpow a ^ d := by
  induction d with
  | zero => simp [cpow]
  | succ d ih => rw [Nat.cast_succ, add_mul, one_mul, cpow_add, ih, pow_succ]

theorem cpow_pow_four (a : ZMod 4) : cpow a ^ 4 = 1 := by
  rw [← cpow_natCast_mul, show ((4 : ℕ) : ZMod 4) = 0 from rfl, zero_mul]
  simp [cpow]

theorem exists_cpow_of_isFourthRoot {z : ℂ} (hz : IsFourthRoot z) : ∃ k, cpow k = z := by
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨0, cpow_zero'⟩
  · exact ⟨2, cpow_two'⟩
  · exact ⟨1, cpow_one'⟩
  · exact ⟨3, cpow_three'⟩

/-- The matrix of order eight is `i^(exponent)`. -/
theorem orderEightComplex_eq_cpow (a b : Fin 8) : orderEightComplex a b = cpow (exponent a b) := by
  rw [orderEightComplex, show orderEight a b = ipow (exponent a b) from rfl, ipow, map_pow,
    toComplex_gaussI, cpow]

theorem isFourthRoot_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : IsFourthRoot z := by
  have h : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hz - (z ^ 2 - 1) * hI
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))

open Classical in
/-- The exponent of a fourth root of unity. -/
noncomputable def logI (z : ℂ) : ZMod 4 :=
  if h : ∃ k, cpow k = z then h.choose else 0

theorem cpow_logI {z : ℂ} (hz : z ^ 4 = 1) : cpow (logI z) = z := by
  have h : ∃ k, cpow k = z := exists_cpow_of_isFourthRoot (isFourthRoot_of_pow_four hz)
  unfold logI
  split
  · exact Classical.choose_spec (p := fun k => cpow k = z) _
  · contradiction

theorem logI_cpow (k : ZMod 4) : logI (cpow k) = k :=
  cpow_injective (cpow_logI (cpow_pow_four k))

theorem cpow_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 4) :
    cpow (∑ i ∈ s, f i) = ∏ i ∈ s, cpow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cpow_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, cpow_add, ih]

/-! ### Models -/

/-- A finite abelian group with generators, coefficients, orders of the generators, a numbering
of the unordered pairs of generators and a numbering of its elements. -/
structure Model where
  G : Type
  [addCommGroup : AddCommGroup G]
  [fintype : Fintype G]
  [decEq : DecidableEq G]
  r : ℕ
  gen : Fin r → G
  coef : G → Fin r → ℕ
  ord : Fin r → ℕ
  P : ℕ
  idx : Fin r → Fin r → Fin P
  pr : Fin P → Fin r × Fin r
  N : ℕ
  enum : Fin N ≃ G

attribute [instance] Model.addCommGroup Model.fintype Model.decEq

/-- The conditions on a model, all finite checks. -/
structure Model.Valid (X : Model) : Prop where
  span : ∀ g : X.G, g = ∑ i, X.coef g i • X.gen i
  coef_gen : ∀ i j, X.coef (X.gen i) j = if i = j then 1 else 0
  four : ∀ g : X.G, 4 • g = 0
  coef_add : ∀ (g g' : X.G) (i : Fin X.r),
    X.coef (g + g') i % X.ord i = (X.coef g i + X.coef g' i) % X.ord i
  ord_gen : ∀ i, X.ord i • X.gen i = 0
  idx_symm : ∀ i j, X.idx i j = X.idx j i
  idx_pr : ∀ t, X.idx (X.pr t).1 (X.pr t).2 = t
  pr_idx : ∀ i j, X.pr (X.idx i j) = (i, j) ∨ X.pr (X.idx i j) = (j, i)

variable (X : Model)

/-- The exponent form `β_p(a, a') = ∑ᵢⱼ cᵢ(a) cⱼ(a') p(i, j)` of a parameter. -/
def form (p : Fin X.P → ZMod 4) (g h : X.G) : ZMod 4 :=
  ∑ i, ∑ j, (X.coef g i : ZMod 4) * (X.coef h j : ZMod 4) * p (X.idx i j)

/-- The bicharacter `i^(β_p)` of a parameter. -/
noncomputable def bichar (p : Fin X.P → ZMod 4) (g h : X.G) : ℂ := cpow (form X p g h)

/-- A parameter is **admissible** if `oᵢ p(i, j) = 0` and `oⱼ p(i, j) = 0` for every pair. -/
def Admissible (p : Fin X.P → ZMod 4) : Prop :=
  ∀ t, ((X.ord (X.pr t).1 : ℕ) : ZMod 4) * p t = 0 ∧ ((X.ord (X.pr t).2 : ℕ) : ZMod 4) * p t = 0

/-- A parameter is **good** if it is admissible and its form is nondegenerate: every nonzero
element pairs nontrivially with some generator. -/
def Good (p : Fin X.P → ZMod 4) : Prop :=
  Admissible X p ∧ ∀ g, g ≠ 0 → ∃ j, form X p g (X.gen j) ≠ 0

instance (p : Fin X.P → ZMod 4) : Decidable (Good X p) := by
  unfold Good Admissible; infer_instance

variable {X}

theorem form_symm (hX : X.Valid) (p : Fin X.P → ZMod 4) (g h : X.G) :
    form X p g h = form X p h g := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hX.idx_symm]
  ring

theorem form_gen (hX : X.Valid) (p : Fin X.P → ZMod 4) (i j : Fin X.r) :
    form X p (X.gen i) (X.gen j) = p (X.idx i j) := by
  unfold form
  simp only [hX.coef_gen]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [Ne.symm hi']
  · simp

theorem natCast_mul_eq_mod {o a : ℕ} {q : ZMod 4} (h : (o : ZMod 4) * q = 0) :
    (a : ZMod 4) * q = ((a % o : ℕ) : ZMod 4) * q := by
  conv_lhs => rw [← Nat.mod_add_div a o]
  push_cast
  linear_combination ((a / o : ℕ) : ZMod 4) * h

theorem admissible_idx (hX : X.Valid) {p : Fin X.P → ZMod 4} (hp : Admissible X p) (i j : Fin X.r) :
    ((X.ord i : ℕ) : ZMod 4) * p (X.idx i j) = 0 := by
  rcases hX.pr_idx i j with h | h
  · have := (hp (X.idx i j)).1; rwa [h] at this
  · have := (hp (X.idx i j)).2; rwa [h] at this

/-- The form of an admissible parameter is additive in the first argument. -/
theorem form_add_left (hX : X.Valid) {p : Fin X.P → ZMod 4} (hp : Admissible X p) (g g' h : X.G) :
    form X p (g + g') h = form X p g h + form X p g' h := by
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : ((X.ord i : ℕ) : ZMod 4) * ((X.coef h j : ZMod 4) * p (X.idx i j)) = 0 := by
    rw [mul_left_comm, admissible_idx hX hp, mul_zero]
  rw [mul_assoc, mul_assoc, mul_assoc, natCast_mul_eq_mod hq, hX.coef_add,
    ← natCast_mul_eq_mod hq]
  push_cast
  ring

theorem form_eq_sum_gen_right (hX : X.Valid) (p : Fin X.P → ZMod 4) (g h : X.G) :
    form X p g h = ∑ j, (X.coef h j : ZMod 4) * form X p g (X.gen j) := by
  have hg : ∀ j, form X p g (X.gen j) = ∑ i, (X.coef g i : ZMod 4) * p (X.idx i j) := by
    intro j
    unfold form
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hX.coef_gen]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · simp
  simp_rw [hg, Finset.mul_sum]
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The bicharacter of a good parameter is a nondegenerate symmetric bicharacter. -/
theorem isNondegenerateSymmetricBicharacter_bichar (hX : X.Valid) {p : Fin X.P → ZMod 4}
    (hp : Good X p) : IsNondegenerateSymmetricBicharacter (bichar X p) where
  map_add_left g g' h := by rw [bichar, form_add_left hX hp.1, cpow_add]; rfl
  symm g h := by rw [bichar, bichar, form_symm hX]
  ne_zero _ _ := cpow_ne_zero _
  nondegenerate g hg := by
    by_contra hne
    obtain ⟨j, hj⟩ := hp.2 g hne
    exact hj (cpow_injective ((hg (X.gen j)).trans cpow_zero'.symm))

/-! ### Every bicharacter comes from a parameter -/

section FromBicharacter

variable {b : X.G → X.G → ℂ} (hb : IsNondegenerateSymmetricBicharacter b)
include hb

theorem bichar_zero_left (h : X.G) : b 0 h = 1 := by
  have h2 := hb.map_add_left 0 0 h
  rw [add_zero] at h2
  have hne := hb.ne_zero 0 h
  have : b 0 h * (b 0 h - 1) = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hne
  · linear_combination h'

theorem bichar_nsmul_left (n : ℕ) (g h : X.G) : b (n • g) h = b g h ^ n := by
  induction n with
  | zero => simp [bichar_zero_left hb]
  | succ n ih => rw [succ_nsmul, hb.map_add_left, ih, pow_succ]

theorem bichar_sum_left {ι : Type} (s : Finset ι) (f : ι → X.G) (h : X.G) :
    b (∑ i ∈ s, f i) h = ∏ i ∈ s, b (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bichar_zero_left hb]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hb.map_add_left, ih]

theorem bichar_pow_four (hX : X.Valid) (g h : X.G) : b g h ^ 4 = 1 := by
  rw [← bichar_nsmul_left hb, hX.four, bichar_zero_left hb]

/-- The parameter of a bicharacter: the exponents of its values on pairs of generators. -/
noncomputable def paramOf (b : X.G → X.G → ℂ) (t : Fin X.P) : ZMod 4 :=
  logI (b (X.gen (X.pr t).1) (X.gen (X.pr t).2))

omit hb in
theorem paramOf_idx_apply (hX : X.Valid) (hb : IsNondegenerateSymmetricBicharacter b)
    (i j : Fin X.r) : cpow (paramOf b (X.idx i j)) = b (X.gen i) (X.gen j) := by
  rw [paramOf, cpow_logI (bichar_pow_four hb hX _ _)]
  rcases hX.pr_idx i j with h | h <;> rw [h]
  exact hb.symm _ _

theorem bichar_factor (hX : X.Valid) (g h : X.G) :
    b g h = ∏ i, ∏ j, b (X.gen i) (X.gen j) ^ (X.coef g i * X.coef h j) := by
  have hh : ∀ i, b (X.gen i) h = ∏ j, b (X.gen i) (X.gen j) ^ X.coef h j := by
    intro i
    rw [hb.symm]
    conv_lhs => rw [hX.span h]
    rw [bichar_sum_left hb]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [bichar_nsmul_left hb, hb.symm]
  conv_lhs => rw [hX.span g]
  rw [bichar_sum_left hb]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bichar_nsmul_left hb, hh, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm (X.coef h j)]

theorem eq_bichar_paramOf (hX : X.Valid) : b = bichar X (paramOf b) := by
  funext g h
  rw [bichar_factor hb hX, bichar, form, cpow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cpow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show ((X.coef g i : ℕ) : ZMod 4) * ((X.coef h j : ℕ) : ZMod 4) * paramOf b (X.idx i j) =
      ((X.coef g i * X.coef h j : ℕ) : ZMod 4) * paramOf b (X.idx i j) by push_cast; ring,
    cpow_natCast_mul, paramOf_idx_apply hX hb]

theorem good_paramOf (hX : X.Valid) : Good X (paramOf b) := by
  have hβ : ∀ g h, cpow (form X (paramOf b) g h) = b g h := fun g h => by
    rw [← bichar, ← eq_bichar_paramOf hb hX]
  refine ⟨fun t => ⟨?_, ?_⟩, fun g hg => ?_⟩
  · apply cpow_injective
    rw [cpow_natCast_mul, paramOf, cpow_logI (bichar_pow_four hb hX _ _),
      ← bichar_nsmul_left hb, hX.ord_gen, bichar_zero_left hb, cpow_zero']
  · apply cpow_injective
    rw [cpow_natCast_mul, paramOf, cpow_logI (bichar_pow_four hb hX _ _), hb.symm,
      ← bichar_nsmul_left hb, hX.ord_gen, bichar_zero_left hb, cpow_zero']
  · by_contra hc
    push Not at hc
    refine hg (hb.nondegenerate g fun h => ?_)
    rw [← hβ, form_eq_sum_gen_right hX]
    simp [hc, cpow_zero']

end FromBicharacter

theorem paramOf_bichar (hX : X.Valid) (p : Fin X.P → ZMod 4) : paramOf (bichar X p) = p := by
  funext t
  rw [paramOf, bichar, logI_cpow, form_gen hX, hX.idx_pr]

/-- **The bicharacters of a model**: the nondegenerate symmetric bicharacters of the group
correspond to the good parameters. -/
noncomputable def bicharacterEquiv (hX : X.Valid) :
    {b : X.G → X.G → ℂ // IsNondegenerateSymmetricBicharacter b} ≃
      {p : Fin X.P → ZMod 4 // Good X p} where
  toFun b := ⟨paramOf b.1, good_paramOf b.2 hX⟩
  invFun p := ⟨bichar X p.1, isNondegenerateSymmetricBicharacter_bichar hX p.2⟩
  left_inv b := Subtype.ext (eq_bichar_paramOf b.2 hX).symm
  right_inv p := Subtype.ext (paramOf_bichar hX p.1)

theorem natCard_bicharacters (hX : X.Valid) :
    Nat.card {b : X.G → X.G → ℂ // IsNondegenerateSymmetricBicharacter b} =
      (Finset.univ.filter (Good X)).card := by
  rw [Nat.card_congr (bicharacterEquiv hX), Nat.card_eq_fintype_card, Fintype.card_subtype]

end SymPlGH.Paper.Comparison
