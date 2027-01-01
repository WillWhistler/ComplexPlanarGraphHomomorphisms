module

public import SymPlGH.Paper.AllGraphs.GadgetSubstitution
public import SymPlGH.Paper.RealHadamard.Defs

/-!
# The gadget `K_{4,4}` on the twinned double of a real Hadamard matrix

The gadget is the complete bipartite graph `K_{4,4}` with two terminals on one
side. For any matrix `A` its gadget matrix is
`Σ_{x,y} (Σ_c A(a,c) A(b,c) A(x,c) A(y,c))⁴`: the two inner vertices `x`, `y`
on the side of the terminals and the four vertices of the other side are summed.
It is nonnegative and symmetric whenever `A` is real.

For the twinned double of a real Hadamard matrix `H` of order `q`, every vertex
of the gadget has degree four, so the twin signs cancel; for terminal colours
on the shore `false` with indices `i`, `j` the value is `64 Σ_{x,y} T(i,j,x,y)⁴`
with `T(i,j,x,y) = Σ_l H(i,l) H(j,l) H(x,l) H(y,l)`. At `i = j` this is `64 q⁵`.
For `i ≠ j` it is less than `64 q⁵` as soon as some entrywise product
`H_i ∘ H_j ∘ H_x` of three rows is not `±` a row, by the Parseval identity
`Σ_y T(i,j,x,y)² = q²` and `|T| ≤ q`. This happens exactly when the row half of
the group condition of Goldberg, Grohe, Jerrum and Thurley fails. Then the
gadget matrix has a positive diagonal and a nonzero `2 × 2` minor in one
connected support component.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Problem.GraphMatrix SymPlGH.Paper.Example SymPlGH.Paper.RealHadamard
open scoped BigOperators

/-! ## The gadget -/

/-- The complete bipartite graph `K_{4,4}`: the vertices `castAdd 4 l` form one
side, which contains the terminals `0` and `1`; the vertices `natAdd 4 r` form
the other side. -/
def k44 : List (Fin (6 + 2) × Fin (6 + 2)) :=
  (List.ofFn fun l : Fin 4 => List.ofFn fun r : Fin 4 =>
    ((Fin.castAdd 4 l : Fin (4 + 4)), (Fin.natAdd 4 r : Fin (4 + 4)))).flatten

theorem sum_fun_succ {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (g : (Fin (n + 1) → α) → M) :
    ∑ f, g f = ∑ a, ∑ f : Fin n → α, g (Fin.cons a f) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem k44_edgeWeight {R : Type*} [CommMonoid R] {d : ℕ} (A : Fin d → Fin d → R)
    (a b x y : Fin d) (c : Fin 4 → Fin d) :
    edgeWeight A k44 (Fin.cons a (Fin.cons b (Fin.cons x (Fin.cons y c)))) =
      ∏ l : Fin 4, ∏ r : Fin 4, A (![a, b, x, y] l) (c r) := by
  set τ : Fin (6 + 2) → Fin d := Fin.cons a (Fin.cons b (Fin.cons x (Fin.cons y c))) with hτ
  have hL : ∀ l : Fin 4, τ (Fin.castAdd 4 l : Fin (4 + 4)) = ![a, b, x, y] l := by
    intro l; fin_cases l <;> rfl
  have hR : ∀ r : Fin 4, τ (Fin.natAdd 4 r : Fin (4 + 4)) = c r := by
    intro r; fin_cases r <;> rfl
  simp only [edgeWeight, k44, List.map_flatten, List.prod_flatten, List.map_ofFn,
    List.prod_ofFn, Function.comp_def, hL, hR]

/-- **The gadget `K_{4,4}`.** With two terminals on one side, its gadget matrix
is `Σ_{x,y} (Σ_c A(a,c) A(b,c) A(x,c) A(y,c))⁴`. -/
theorem k44_gadgetMatrix {R : Type*} [CommSemiring R] {d : ℕ} (A : Fin d → Fin d → R)
    (a b : Fin d) :
    gadgetMatrix A k44 a b = ∑ x, ∑ y, (∑ c, A a c * A b c * A x c * A y c) ^ 4 := by
  unfold gadgetMatrix
  rw [sum_fun_succ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_fun_succ]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [k44_edgeWeight]
  rw [Finset.sum_congr rfl fun c _ => Finset.prod_comm]
  rw [← Fintype.prod_sum (fun (_ : Fin 4) (c' : Fin d) => ∏ l : Fin 4, A (![a, b, x, y] l) c')]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rfl

/-! ## Four-row sums of a real Hadamard matrix -/

section Hadamard

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- `T(i,j,x,y) = Σ_l H(i,l) H(j,l) H(x,l) H(y,l)`. -/
def fourRowSum (H : Matrix (Fin q) (Fin q) ℤ) (i j x y : Fin q) : ℤ :=
  ∑ l, H i l * H j l * H x l * H y l

/-- `Σ_{x,y} T(i,j,x,y)⁴`. -/
def fourRowMoment (H : Matrix (Fin q) (Fin q) ℤ) (i j : Fin q) : ℤ :=
  ∑ x, ∑ y, fourRowSum H i j x y ^ 4

theorem fourRowSum_self (hH : IsRealHadamard H) (i x y : Fin q) :
    fourRowSum H i i x y = if x = y then (q : ℤ) else 0 := by
  rw [← hH.sum_row x y]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hH.mul_self i l, one_mul]

theorem fourRowMoment_self (hH : IsRealHadamard H) (i : Fin q) :
    fourRowMoment H i i = (q : ℤ) ^ 5 := by
  unfold fourRowMoment
  simp only [fourRowSum_self hH, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem entry_sq (hH : IsRealHadamard H) (a b : Fin q) : H a b ^ 2 = 1 := by
  rw [sq, hH.mul_self]

/-- The Parseval identity: `Σ_y T(i,j,x,y)² = q²`. -/
theorem sum_fourRowSum_sq (hH : IsRealHadamard H) (i j x : Fin q) :
    ∑ y, fourRowSum H i j x y ^ 2 = (q : ℤ) ^ 2 := by
  set w : Fin q → ℤ := fun l => H i l * H j l * H x l
  have hw : ∀ l, w l * w l = 1 := fun l => by
    simp only [w]
    have h1 := hH.mul_self i l
    have h2 := hH.mul_self j l
    have h3 := hH.mul_self x l
    linear_combination (H j l * H j l * H x l * H x l) * h1 + (H x l * H x l) * h2 + h3
  have hT : ∀ y, fourRowSum H i j x y = ∑ l, w l * H y l := fun y => rfl
  calc ∑ y, fourRowSum H i j x y ^ 2
      = ∑ y, ∑ l, ∑ l', w l * w l' * (H y l * H y l') := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hT, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        ring
    _ = ∑ l, ∑ l', w l * w l' * ∑ y, H y l * H y l' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ l, (q : ℤ) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hH.sum_col, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          hw, one_mul]
    _ = (q : ℤ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem abs_fourRowSum_le (hH : IsRealHadamard H) (i j x y : Fin q) :
    |fourRowSum H i j x y| ≤ q := by
  unfold fourRowSum
  calc |∑ l, H i l * H j l * H x l * H y l| ≤ ∑ l, |H i l * H j l * H x l * H y l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _l : Fin q, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [abs_mul]
        have hab : ∀ a b, |H a b| = 1 := fun a b => by
          rcases hH.entry a b with h | h <;> simp [h]
        simp [hab]
    _ = q := by simp

/-- If `T(i,j,x,y) = ± q`, the product `H_i ∘ H_j ∘ H_x` is `± H_y`. -/
theorem eq_row_of_fourRowSum (hH : IsRealHadamard H) (i j x y : Fin q)
    (hT : fourRowSum H i j x y = q ∨ fourRowSum H i j x y = -q) :
    (fun l => H i l * H j l * H x l) = (fun l => H y l) ∨
      (fun l => H i l * H j l * H x l) = (fun l => -H y l) := by
  have hle : ∀ l, H i l * H j l * H x l * H y l ≤ 1 ∧ -1 ≤ H i l * H j l * H x l * H y l :=
    fun l => by
      rcases hH.entry i l with h1 | h1 <;> rcases hH.entry j l with h2 | h2 <;>
        rcases hH.entry x l with h3 | h3 <;> rcases hH.entry y l with h4 | h4 <;>
        simp [h1, h2, h3, h4]
  have recover : ∀ l s, H i l * H j l * H x l * H y l = s → H i l * H j l * H x l = s * H y l :=
    fun l s hs => by
      have h := hH.mul_self y l
      linear_combination (H y l) * hs - (H i l * H j l * H x l) * h
  rcases hT with hT | hT
  · left
    have hsum : ∑ l, (1 - H i l * H j l * H x l * H y l) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [show (∑ l, H i l * H j l * H x l * H y l) = fourRowSum H i j x y from rfl, hT]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by linarith [(hle l).1])).mp hsum
    funext l
    have := recover l 1 (by linarith [hzero l (Finset.mem_univ l)])
    simpa using this
  · right
    have hsum : ∑ l, (1 + H i l * H j l * H x l * H y l) = 0 := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [show (∑ l, H i l * H j l * H x l * H y l) = fourRowSum H i j x y from rfl, hT]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by linarith [(hle l).2])).mp hsum
    funext l
    have := recover l (-1) (by linarith [hzero l (Finset.mem_univ l)])
    simpa using this

theorem sum_fourRowSum_pow_four_le (hH : IsRealHadamard H) (i j x : Fin q) :
    ∑ y, fourRowSum H i j x y ^ 4 ≤ (q : ℤ) ^ 4 := by
  have hsq : ∀ y, fourRowSum H i j x y ^ 2 ≤ (q : ℤ) ^ 2 := fun y =>
    sq_le_sq' (abs_le.mp (abs_fourRowSum_le hH i j x y)).1
      (abs_le.mp (abs_fourRowSum_le hH i j x y)).2
  calc ∑ y, fourRowSum H i j x y ^ 4 ≤ ∑ y, (q : ℤ) ^ 2 * fourRowSum H i j x y ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [show fourRowSum H i j x y ^ 4 = fourRowSum H i j x y ^ 2 * fourRowSum H i j x y ^ 2
          by ring]
        exact mul_le_mul_of_nonneg_right (hsq y) (sq_nonneg _)
    _ = (q : ℤ) ^ 4 := by
        rw [← Finset.mul_sum, sum_fourRowSum_sq hH]
        ring

/-- If `H_i ∘ H_j ∘ H_x` is not `±` a row, then `Σ_y T(i,j,x,y)⁴ < q⁴`. -/
theorem sum_fourRowSum_pow_four_lt (hH : IsRealHadamard H) (i j x : Fin q)
    (hw : ∀ y, (fun l => H i l * H j l * H x l) ≠ (fun l => H y l) ∧
      (fun l => H i l * H j l * H x l) ≠ (fun l => -H y l)) :
    ∑ y, fourRowSum H i j x y ^ 4 < (q : ℤ) ^ 4 := by
  have hq : 0 < q := Fin.pos i
  have hlt : ∀ y, fourRowSum H i j x y ^ 2 < (q : ℤ) ^ 2 := by
    intro y
    have habs := abs_le.mp (abs_fourRowSum_le hH i j x y)
    have hne : fourRowSum H i j x y ≠ q ∧ fourRowSum H i j x y ≠ -q := by
      constructor
      · intro h
        rcases eq_row_of_fourRowSum hH i j x y (Or.inl h) with h' | h'
        · exact (hw y).1 h'
        · exact (hw y).2 h'
      · intro h
        rcases eq_row_of_fourRowSum hH i j x y (Or.inr h) with h' | h'
        · exact (hw y).1 h'
        · exact (hw y).2 h'
    have h1 : -(q : ℤ) < fourRowSum H i j x y := lt_of_le_of_ne habs.1 (Ne.symm hne.2)
    have h2 : fourRowSum H i j x y < q := lt_of_le_of_ne habs.2 hne.1
    nlinarith
  have hsome : ∃ y, fourRowSum H i j x y ≠ 0 := by
    by_contra h
    push Not at h
    have := sum_fourRowSum_sq hH i j x
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    have hq' : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
    omega
  obtain ⟨y₀, hy₀⟩ := hsome
  calc ∑ y, fourRowSum H i j x y ^ 4 < ∑ y, (q : ℤ) ^ 2 * fourRowSum H i j x y ^ 2 := by
        apply Finset.sum_lt_sum
        · intro y _
          rw [show fourRowSum H i j x y ^ 4 =
            fourRowSum H i j x y ^ 2 * fourRowSum H i j x y ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (hlt y).le (sq_nonneg _)
        · refine ⟨y₀, Finset.mem_univ _, ?_⟩
          rw [show fourRowSum H i j x y₀ ^ 4 =
            fourRowSum H i j x y₀ ^ 2 * fourRowSum H i j x y₀ ^ 2 by ring]
          exact mul_lt_mul_of_pos_right (hlt y₀) (by positivity)
    _ = (q : ℤ) ^ 4 := by
        rw [← Finset.mul_sum, sum_fourRowSum_sq hH]
        ring

theorem fourRowMoment_lt (hH : IsRealHadamard H) (i j x : Fin q)
    (hw : ∀ y, (fun l => H i l * H j l * H x l) ≠ (fun l => H y l) ∧
      (fun l => H i l * H j l * H x l) ≠ (fun l => -H y l)) :
    fourRowMoment H i j < (q : ℤ) ^ 5 := by
  unfold fourRowMoment
  calc ∑ x', ∑ y, fourRowSum H i j x' y ^ 4 < ∑ _x' : Fin q, (q : ℤ) ^ 4 :=
        Finset.sum_lt_sum (fun x' _ => sum_fourRowSum_pow_four_le hH i j x')
          ⟨x, Finset.mem_univ _, sum_fourRowSum_pow_four_lt hH i j x hw⟩
    _ = (q : ℤ) ^ 5 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem fourRowMoment_pos (hH : IsRealHadamard H) (i j : Fin q) :
    0 < fourRowMoment H i j := by
  have hq : 0 < q := Fin.pos i
  have hT : fourRowSum H i j i j = q := by
    unfold fourRowSum
    have : ∀ l, H i l * H j l * H i l * H j l = 1 := fun l => by
      have h1 := hH.mul_self i l
      have h2 := hH.mul_self j l
      linear_combination (H j l * H j l) * h1 + h2
    simp [this]
  unfold fourRowMoment
  have hinner : ∀ x, 0 ≤ ∑ y, fourRowSum H i j x y ^ 4 := fun x =>
    Finset.sum_nonneg fun y _ => by positivity
  calc (0 : ℤ) < (q : ℤ) ^ 4 := by positivity
    _ = fourRowSum H i j i j ^ 4 := by rw [hT]
    _ ≤ ∑ y, fourRowSum H i j i y ^ 4 :=
        Finset.single_le_sum (f := fun y => fourRowSum H i j i y ^ 4)
          (fun y _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ x, ∑ y, fourRowSum H i j x y ^ 4 :=
        Finset.single_le_sum (f := fun x => ∑ y, fourRowSum H i j x y ^ 4)
          (fun x _ => hinner x) (Finset.mem_univ i)

/-- If the row half of the group condition fails, some product `H_i ∘ H_j ∘ H_x`
of three rows is not `±` a row. -/
theorem exists_triple_of_not_rowProducts (hH : IsRealHadamard H)
    (hgc : ¬ ∀ l l', rowProducts H l = rowProducts H l') :
    ∃ i j x, ∀ y, (fun c => H i c * H j c * H x c) ≠ (fun c => H y c) ∧
      (fun c => H i c * H j c * H x c) ≠ (fun c => -H y c) := by
  by_contra hall
  push Not at hall
  apply hgc
  have sub : ∀ l l', rowProducts H l ⊆ rowProducts H l' := by
    intro l l' v hv
    obtain ⟨i, hv⟩ := hv
    obtain ⟨y, hy⟩ := hall i l l'
    have key : ∀ c, H i c * H l c = (H i c * H l c * H l' c) * H l' c := fun c => by
      have := hH.mul_self l' c
      linear_combination (-(H i c * H l c)) * this
    refine ⟨y, ?_⟩
    by_cases h1 : (fun c => H i c * H l c * H l' c) = (fun c => H y c)
    · rcases hv with hv | hv
      · left; funext c; rw [congrFun hv c, key c, congrFun h1 c]
      · right; funext c; rw [congrFun hv c, key c, congrFun h1 c]
    · have h2 := hy h1
      rcases hv with hv | hv
      · right; funext c; rw [congrFun hv c, key c, congrFun h2 c]; ring
      · left; funext c; rw [congrFun hv c, key c, congrFun h2 c]; ring
  exact fun l l' => Set.Subset.antisymm (sub l l') (sub l' l)

end Hadamard

end SymPlGH.Paper.AllGraphs
