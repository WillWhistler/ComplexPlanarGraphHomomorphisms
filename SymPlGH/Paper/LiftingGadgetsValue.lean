module

public import SymPlGH.Paper.LiftingGadgetsPiece

/-!
# The value of the piece of one occurrence (Lemma 11.5)

With the Hadamard factor `H = χ ⊗ C` and the moments in product form
`μ_{(α,x)}(d) = c_d g_d(α) f_d(x)` (on each side), the values of `g_d` being `0` and `N_odd`th roots of
unity and those of `f_d` being `0` and `2^t`th roots of unity, and with `J ≡ 1 (mod 2^t)`,
`J ≡ 0 (mod N_odd)`: the piece of one occurrence (`exists_occurrencePiece`) has at the index `b` of its
root the value `K f_d(x_b)` with a number `K` (`occurrencePiece_value`): the link ties the coordinate
`x` of the hub to that of the root and leaves `α` free, the second path contributes a constant, and
the `J` new vertices give `μ_d^J = c_d^J [g_d ≠ 0] f_d`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- The coordinates of the indices of a side. -/
def idxOf {q m n : ℕ} (row column : Fin q ≃ Fin m × Fin n) (s : Fin 2) : Fin q ≃ Fin m × Fin n :=
  if s = 0 then row else column

/-- The odd factor read from a side to the other. -/
def chiSide {m : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (s : Fin 2) (a a' : Fin m) : Qbar :=
  if s = 0 then χ a a' else χ a' a

/-- The two-power factor read from a side to the other. -/
def cSide {n : ℕ} (Cm : Matrix (Fin n) (Fin n) Qbar) (s : Fin 2) (x y : Fin n) : Qbar :=
  if s = 0 then Cm x y else Cm y x

theorem idxOf_swapSide {q m n : ℕ} (row column : Fin q ≃ Fin m × Fin n) (s : Fin 2) :
    idxOf row column (swapSide s) = if s = 0 then column else row := by
  unfold idxOf swapSide
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> simp

theorem cSide_orthogonal {n : ℕ} {Cm : Matrix (Fin n) (Fin n) Qbar} (hadC : IsButsonHadamard Cm)
    (s : Fin 2) (x x' : Fin n) :
    ∑ y, cSide Cm s x y * (cSide Cm s x' y)⁻¹ = if x = x' then (n : Qbar) else 0 := by
  unfold cSide
  by_cases hs : s = 0
  · simp only [hs, ite_true]; exact hadC.2 x x'
  · simp only [hs, ite_false]
    rw [Finset.sum_congr rfl fun y _ => mul_comm (Cm y x) _, hadC.columns x' x]
    by_cases h : x = x'
    · subst h; simp
    · simp [h, Ne.symm h]

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

theorem readSides_split {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (s : Fin 2) (a a' : Fin m) (x y : Fin n) :
    readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x))
        ((idxOf row column (swapSide s)).symm (a', y)) = chiSide χ s a a' * cSide Cm s x y := by
  rw [readSides_swapSide, idxOf_swapSide]
  unfold idxOf chiSide cSide
  by_cases hs : s = 0
  · simp only [hs, ite_true, tensor, Equiv.apply_symm_apply]
  · simp only [hs, ite_false, tensor, Equiv.apply_symm_apply]

/-- **The value of the piece of one occurrence.** -/
theorem occurrencePiece_value {N : ℕ} (hN : T.IsPeriod N) {oddPeriod t : ℕ}
    (period : N = oddPeriod * 2 ^ t) {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
    (Cm : Matrix (Fin n) (Fin n) Qbar) (row column : Fin T.order ≃ Fin m × Fin n)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (χroot : ∀ a b, χ a b ^ oddPeriod = 1) (hadC : IsButsonHadamard Cm)
    (innerRoots : ∀ x y, Cm x y ^ (2 ^ t : ℕ) = 1)
    (cs : Fin 2 → ℕ → Qbar) (gs : Fin 2 → ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (prod : ∀ s d a x, T.sideMoment s ((idxOf row column s).symm (a, x)) d = cs s d * gs s d a * f s d x)
    (groot : ∀ s d a, gs s d a = 0 ∨ gs s d a ^ oddPeriod = 1)
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    {J : ℕ} (hJ2 : J % 2 ^ t = 1) (hJo : oddPeriod ∣ J) (s : Fin 2) {d : ℕ} (hd : 1 ≤ d)
    (P : RootedPiece s)
    (hP : ∀ b, P.occurrenceValue T b = (T.sideSize s : Qbar) * ∑ c : Fin T.order,
        ((∑ w, (T.sideSize (swapSide s) : Qbar) * readSides T.core s (swapSide s) c w ^ J *
            readSides T.core s (swapSide s) b w ^ ((N - 1) * J)) *
          ∑ w, (T.sideSize (swapSide s) : Qbar) * readSides T.core s (swapSide s) c w ^ (J * (d + N - 1)) *
            readSides T.core s (swapSide s) b w ^ ((N - 1) * (J * (d + N - 1)))) *
          (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d * T.sideMoment s c d) ^ J) :
    ∀ b, P.occurrenceValue T b = (T.sideSize s : Qbar) * ((T.sideSize (swapSide s) : Qbar) * m * n) *
      ((T.sideSize (swapSide s) : Qbar) * T.order) *
      (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d) ^ J * cs s d ^ J *
      ((Finset.univ.filter fun a => gs s d a ≠ 0).card : Qbar) * f s d ((idxOf row column s) b).2 := by
  have Npos := hN.pos
  have J1 : 1 ≤ J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · subst h
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht; simp at hJ2
      · rw [Nat.zero_mod] at hJ2; exact absurd hJ2 (by omega)
    · exact h
  -- powers of the two factors
  have χJ : ∀ s a a', chiSide χ s a a' ^ J = 1 := fun s a a' => by
    obtain ⟨k, hk⟩ := hJo
    unfold chiSide; split_ifs <;> rw [hk, pow_mul, χroot, one_pow]
  have cpow : ∀ s x y (e : ℕ), cSide Cm s x y ^ e = cSide Cm s x y ^ (e % 2 ^ t) := fun s x y e => by
    have h : cSide Cm s x y ^ (2 ^ t : ℕ) = 1 := by unfold cSide; split_ifs <;> exact innerRoots _ _
    exact _root_.pow_eq_pow_mod e h
  have cJ : ∀ s x y, cSide Cm s x y ^ J = cSide Cm s x y := fun s x y => by
    rw [cpow, hJ2, pow_one]
  have cne : ∀ s x y, cSide Cm s x y ≠ 0 := fun s x y h => by
    have h2 : cSide Cm s x y ^ (2 ^ t : ℕ) = 1 := by unfold cSide; split_ifs <;> exact innerRoots _ _
    rw [h, zero_pow (by positivity)] at h2; exact zero_ne_one h2
  have cN : ∀ s x y, cSide Cm s x y ^ N = 1 := fun s x y => by
    have h2 : cSide Cm s x y ^ (2 ^ t : ℕ) = 1 := by unfold cSide; split_ifs <;> exact innerRoots _ _
    rw [period, mul_comm, pow_mul, h2, one_pow]
  have cPred : ∀ s x y, cSide Cm s x y ^ (N - 1) = (cSide Cm s x y)⁻¹ := fun s x y =>
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel Npos, cN])
  have RJ : ∀ a a' x y, readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x))
      ((idxOf row column (swapSide s)).symm (a', y)) ^ J = cSide Cm s x y := fun a a' x y => by
    rw [T.readSides_split χ Cm row column tensor, mul_pow, χJ, one_mul, cJ]
  -- sums over the indices of a side as sums over the coordinates
  have sumIdx : ∀ (s' : Fin 2) (F : Fin T.order → Qbar),
      ∑ w, F w = ∑ a : Fin m, ∑ y : Fin n, F ((idxOf row column s').symm (a, y)) := fun s' F => by
    rw [← (idxOf row column s').symm.sum_comp, Fintype.sum_prod_type]
  -- the link and the second path
  have link : ∀ a x a₀ x₀, (∑ w, (T.sideSize (swapSide s) : Qbar) *
      readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x)) w ^ J *
      readSides T.core s (swapSide s) ((idxOf row column s).symm (a₀, x₀)) w ^ ((N - 1) * J)) =
      (T.sideSize (swapSide s) : Qbar) * m * (if x = x₀ then (n : Qbar) else 0) := by
    intro a x a₀ x₀
    rw [sumIdx (swapSide s)]
    simp only [mul_comm (N - 1) J, pow_mul, RJ, cPred]
    rw [← cSide_orthogonal hadC s x x₀, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.mul_sum]
    ring_nf
  have second : ∀ a a₀ x, (∑ w, (T.sideSize (swapSide s) : Qbar) *
      readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x)) w ^ (J * (d + N - 1)) *
      readSides T.core s (swapSide s) ((idxOf row column s).symm (a₀, x)) w ^ ((N - 1) * (J * (d + N - 1)))) =
      (T.sideSize (swapSide s) : Qbar) * T.order := by
    intro a a₀ x
    have one : ∀ w, readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x)) w ^ (J * (d + N - 1)) *
        readSides T.core s (swapSide s) ((idxOf row column s).symm (a₀, x)) w ^ ((N - 1) * (J * (d + N - 1))) = 1 := by
      intro w
      obtain ⟨a', y⟩ := (idxOf row column (swapSide s)) w
      have hw : w = (idxOf row column (swapSide s)).symm ((idxOf row column (swapSide s)) w) := by simp
      rw [hw]
      generalize (idxOf row column (swapSide s)) w = p
      obtain ⟨a', y⟩ := p
      rw [pow_mul, RJ, show (N - 1) * (J * (d + N - 1)) = J * ((N - 1) * (d + N - 1)) by ring, pow_mul, RJ,
        ← pow_add]
      rw [show d + N - 1 + (N - 1) * (d + N - 1) = N * (d + N - 1) by
        rcases N with _ | N; · omega
        have e : d + (N + 1) - 1 = d + N := by omega
        rw [e]; simp only [Nat.add_sub_cancel]; ring, pow_mul, cN, one_pow]
    simp only [mul_assoc, one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the new vertices
  have momJ : ∀ a x, T.sideMoment s ((idxOf row column s).symm (a, x)) d ^ J =
      cs s d ^ J * (if gs s d a ≠ 0 then 1 else 0) * f s d x := by
    intro a x
    rw [prod, mul_pow, mul_pow]
    congr 1
    · congr 1
      rcases groot s d a with h | h
      · rw [h, zero_pow (by omega)]; simp
      · have No0 : 0 < oddPeriod := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at period; omega)
        have hne : gs s d a ≠ 0 := fun h0 => by rw [h0, zero_pow No0.ne'] at h; exact zero_ne_one h
        obtain ⟨k, hk⟩ := hJo
        rw [hk, pow_mul, h, one_pow, ite_eq_left hne]
    · rcases froot s d x with h | h
      · rw [h, zero_pow (by omega)]
      · rw [_root_.pow_eq_pow_mod J h, hJ2, pow_one]
  have aux : ∀ a₀ x₀, P.occurrenceValue T ((idxOf row column s).symm (a₀, x₀)) =
      (T.sideSize s : Qbar) * ((T.sideSize (swapSide s) : Qbar) * m * n) *
      ((T.sideSize (swapSide s) : Qbar) * T.order) *
      (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d) ^ J * cs s d ^ J *
      ((Finset.univ.filter fun a => gs s d a ≠ 0).card : Qbar) * f s d x₀ := by
    intro a₀ x₀
    rw [hP, sumIdx s]
    have term : ∀ a x,
        ((∑ w, (T.sideSize (swapSide s) : Qbar) *
            readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x)) w ^ J *
            readSides T.core s (swapSide s) ((idxOf row column s).symm (a₀, x₀)) w ^ ((N - 1) * J)) *
          ∑ w, (T.sideSize (swapSide s) : Qbar) *
            readSides T.core s (swapSide s) ((idxOf row column s).symm (a, x)) w ^ (J * (d + N - 1)) *
            readSides T.core s (swapSide s) ((idxOf row column s).symm (a₀, x₀)) w ^
              ((N - 1) * (J * (d + N - 1)))) *
          (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d *
            T.sideMoment s ((idxOf row column s).symm (a, x)) d) ^ J =
        if x = x₀ then ((T.sideSize (swapSide s) : Qbar) * m * n) *
          ((T.sideSize (swapSide s) : Qbar) * T.order) *
          (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d) ^ J * cs s d ^ J *
          (if gs s d a ≠ 0 then 1 else 0) * f s d x₀ else 0 := by
      intro a x
      by_cases hx : x = x₀
      · subst hx
        rw [link, second, mul_pow, momJ, ite_eq_left rfl, ite_eq_left rfl]
        ring
      · rw [link, ite_eq_right hx, ite_eq_right hx]
        ring
    simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.mul_sum]
    have cnt : ∑ a : Fin m, (if gs s d a ≠ 0 then (1 : Qbar) else 0) =
        ((Finset.univ.filter fun a => gs s d a ≠ 0).card : Qbar) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    rw [← cnt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  intro b
  have hb : b = (idxOf row column s).symm ((idxOf row column s) b) := by simp
  conv_lhs => rw [hb]
  exact aux _ _

end TwinnedHadamardBlock

end SymPlGH.Paper
