module

public import SymPlGH.Hardness.Sorted.Matchgate
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# (Lemma 27.13): the comparison signature is a limit of frame drawings

Lemma 27.13, for one group, on one-bit signatures
`F : Finset (Fin n) → ℂ` (the Walsh transform of a frame drawing on `n`
legs restricted to one bit). The realizable signatures (`Realizable`)
are generated from the vacuum (`n` free variables) by the single-leg
operation `D_i(s) = diag(1, s)` (`dOp`), the adjacent pair operation
`I + t X_i X_{i+1}` (`pOp`) and scalars.

* `shear_mem`: the closure is stable under the three shears of Lemma 27.13 at an
  adjacent pair, limits of `pOp` conjugated by `D_i(s^{±1}) D_{i+1}(s^{±1})`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open Filter Topology
open scoped symmDiff

variable {n : ℕ}

/-- The vacuum `[S = ∅]`. -/
def vac : Finset (Fin n) → ℂ := fun S => if S = ∅ then 1 else 0

/-- `D_i(s) = diag(1, s)` on the leg `i`. -/
def dOp (i : Fin n) (s : ℂ) (F : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => (if i ∈ S then s else 1) * F S

/-- `I + t X_i X_j` on two legs. -/
def pOp (i j : Fin n) (t : ℂ) (F : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => F S + t * F (S ∆ {i, j})

/-- **The realizable one-bit signatures** of frame drawings Lemma 27.13. -/
inductive Realizable : (Finset (Fin n) → ℂ) → Prop
  | vac : Realizable vac
  | dOp (i : Fin n) (s : ℂ) {F} : Realizable F → Realizable (dOp i s F)
  | pOp (i j : Fin n) (hij : i.val + 1 = j.val) (t : ℂ) {F} : Realizable F → Realizable (pOp i j t F)
  | smul (c : ℂ) {F} : Realizable F → Realizable (c • F)

/-- The diagonal operation is continuous. -/
theorem continuous_dOp (i : Fin n) (s : ℂ) : Continuous (dOp i s) := by
  unfold dOp; fun_prop

/-- The pair operation is continuous. -/
theorem continuous_pOp (i j : Fin n) (t : ℂ) : Continuous (pOp i j t) := by
  unfold pOp; fun_prop

/-- The closure of the realizable signatures is closed under diagonal operations. -/
theorem dOp_mem_closure (i : Fin n) (s : ℂ) {F : Finset (Fin n) → ℂ}
    (hF : F ∈ closure {G | Realizable G}) : dOp i s F ∈ closure {G | Realizable G} :=
  map_mem_closure (continuous_dOp i s) hF fun _ hG => Realizable.dOp i s hG

/-- The closure of the realizable signatures is closed under pair operations on adjacent legs. -/
theorem pOp_mem_closure (i j : Fin n) (hij : i.val + 1 = j.val) (t : ℂ)
    {F : Finset (Fin n) → ℂ} (hF : F ∈ closure {G | Realizable G}) :
    pOp i j t F ∈ closure {G | Realizable G} :=
  map_mem_closure (continuous_pOp i j t) hF fun _ hG => Realizable.pOp i j hij t hG
/-- The closure of the realizable signatures is closed under scalar multiplication. -/
theorem smul_mem_closure (c : ℂ) {F : Finset (Fin n) → ℂ}
    (hF : F ∈ closure {G | Realizable G}) : c • F ∈ closure {G | Realizable G} :=
  map_mem_closure (continuous_const_smul c) hF fun _ hG => Realizable.smul c hG


/-- The exponent of `s` picked up by a flip at the pair `i, j` under the
conjugation by `D_i(s^α) D_j(s^β)`. -/
def flipExp (i j : Fin n) (α β : ℤ) (S : Finset (Fin n)) : ℤ :=
  α * ((if i ∈ S then 1 else 0) - (if i ∈ S ∆ {i, j} then 1 else 0)) +
    β * ((if j ∈ S then 1 else 0) - (if j ∈ S ∆ {i, j} then 1 else 0))

/-- `pOp` conjugated by `D_i(s^α) D_j(s^β)`. -/
theorem conj_pOp (i j : Fin n) (hij : i ≠ j) (α β : ℤ) {s : ℂ} (hs : s ≠ 0) (t : ℂ)
    (F : Finset (Fin n) → ℂ) :
    dOp i (s ^ α) (dOp j (s ^ β) (pOp i j t (dOp i (s ^ (-α)) (dOp j (s ^ (-β)) F)))) =
      fun S => F S + t * s ^ flipExp i j α β S * F (S ∆ {i, j}) := by
  funext S
  simp only [dOp, pOp, flipExp]
  have hi : i ∈ S ∆ {i, j} ↔ i ∉ S := by simp [Finset.mem_symmDiff, hij]
  have hj : j ∈ S ∆ {i, j} ↔ j ∉ S := by simp [Finset.mem_symmDiff, hij.symm]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;>
    simp only [h1, h2, hi, hj, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
    simp only [zpow_neg, zpow_add₀ hs, zpow_sub₀ hs, zpow_one, zpow_zero, mul_one, one_mul,
      Int.cast_one, Int.cast_zero, sub_zero, zero_sub, mul_zero, add_zero, zero_add, mul_neg,
      neg_zero] <;>
    field_simp

/-- The flip exponent takes only the values `-2, 0, 2`. -/
theorem flipExp_cases (i j : Fin n) (hij : i ≠ j) {α β : ℤ} (hα : α = 1 ∨ α = -1)
    (hβ : β = 1 ∨ β = -1) (S : Finset (Fin n)) :
    flipExp i j α β S = 2 ∨ flipExp i j α β S ≤ 0 := by
  have hi : i ∈ S ∆ {i, j} ↔ i ∉ S := by simp [Finset.mem_symmDiff, hij]
  have hj : j ∈ S ∆ {i, j} ↔ j ∉ S := by simp [Finset.mem_symmDiff, hij.symm]
  unfold flipExp
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;>
    simp only [h1, h2, hi, hj, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> simp

/-- Negative powers of `N + 1` tend to zero. -/
theorem tendsto_natCast_zpow_neg {m : ℤ} (hm : m < 0) :
    Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_zpow_atTop_zero hm).comp h1
  have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
  simp only [Complex.ofReal_zero] at h3
  refine h3.congr fun N => ?_
  simp [Function.comp, Complex.ofReal_zpow]

/-- The shear of Lemma 27.13 selected by the exponents `α, β`. -/
def shearOp (i j : Fin n) (α β : ℤ) (a : ℂ) (F : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => F S + (if flipExp i j α β S = 2 then a * F (S ∆ {i, j}) else 0)

/-- **The shears of Lemma 27.13 are limits of conjugated pair operations.** -/
theorem shear_mem (i j : Fin n) (hij : i.val + 1 = j.val) {α β : ℤ} (hα : α = 1 ∨ α = -1)
    (hβ : β = 1 ∨ β = -1) (a : ℂ) {F : Finset (Fin n) → ℂ}
    (hF : F ∈ closure {G | Realizable G}) : shearOp i j α β a F ∈ closure {G | Realizable G} := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  set s : ℕ → ℂ := fun N => ((N + 1 : ℕ) : ℂ)
  have hs : ∀ N, s N ≠ 0 := fun N => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  let G : ℕ → Finset (Fin n) → ℂ := fun N =>
    dOp i (s N ^ α) (dOp j (s N ^ β) (pOp i j (a / s N ^ 2)
      (dOp i (s N ^ (-α)) (dOp j (s N ^ (-β)) F))))
  have hG : ∀ N, G N ∈ closure {G | Realizable G} := fun N =>
    dOp_mem_closure _ _ (dOp_mem_closure _ _ (pOp_mem_closure i j hij _
      (dOp_mem_closure _ _ (dOp_mem_closure _ _ hF))))
  have hGeq : ∀ N, G N = fun S => F S + a * s N ^ (flipExp i j α β S - 2) * F (S ∆ {i, j}) :=
    fun N => by
      simp only [G]
      rw [conj_pOp i j hne α β (hs N)]
      funext S
      rw [zpow_sub₀ (hs N), div_eq_mul_inv, ← zpow_natCast (s N) 2]
      ring
  have hlim : Tendsto G atTop (𝓝 (shearOp i j α β a F)) := by
    rw [tendsto_pi_nhds]
    intro S
    simp only [hGeq, shearOp]
    rcases flipExp_cases i j hne hα hβ S with h | h
    · simp only [h, sub_self, zpow_zero, mul_one, ↓reduceIte]
      exact tendsto_const_nhds
    · have hlt : flipExp i j α β S - 2 < 0 := by omega
      have hk : flipExp i j α β S ≠ 2 := by omega
      simp only [hk, ↓reduceIte, add_zero]
      have := ((tendsto_natCast_zpow_neg hlt).const_mul a).mul_const (F (S ∆ {i, j}))
      simp only [mul_zero, zero_mul] at this
      have h2 := (tendsto_const_nhds (x := F S)).add this
      rw [add_zero] at h2
      exact h2
  have := mem_closure_of_tendsto hlim (Eventually.of_forall hG)
  rwa [closure_closure] at this

/-- **The exterior action of the adjacent transposition** `(i j)`:
`e_j ∧ e_i = - e_i ∧ e_j` on the sets containing both legs, and the two
legs exchanged on the sets containing one. -/
def tOp (i j : Fin n) (F : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => if i ∈ S ∧ j ∈ S then -F S else if i ∉ S ∧ j ∉ S then F S else F (S ∆ {i, j})

/-- The transposition operation is a composite of shears and a diagonal operation. -/
theorem tOp_eq (i j : Fin n) (hij : i ≠ j) (F : Finset (Fin n) → ℂ) :
    tOp i j F = dOp i (-1) (shearOp i j (-1) 1 1 (shearOp i j 1 (-1) (-1)
      (shearOp i j (-1) 1 1 F))) := by
  have hi : ∀ S : Finset (Fin n), i ∈ S ∆ {i, j} ↔ i ∉ S := fun S => by
    simp [Finset.mem_symmDiff, hij]
  have hj : ∀ S : Finset (Fin n), j ∈ S ∆ {i, j} ↔ j ∉ S := fun S => by
    simp [Finset.mem_symmDiff, hij.symm]
  have hss : ∀ S : Finset (Fin n), (S ∆ {i, j}) ∆ {i, j} = S := fun S => by
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  funext S
  simp only [tOp, dOp, shearOp, flipExp, hss]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;>
    simp [h1, h2, hi, hj]

/-- The closure of the realizable signatures is closed under transposition of adjacent legs. -/
theorem tOp_mem_closure (i j : Fin n) (hij : i.val + 1 = j.val) {F : Finset (Fin n) → ℂ}
    (hF : F ∈ closure {G | Realizable G}) : tOp i j F ∈ closure {G | Realizable G} := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  rw [tOp_eq i j hne]
  exact dOp_mem_closure _ _ (shear_mem i j hij (Or.inr rfl) (Or.inl rfl) _
    (shear_mem i j hij (Or.inl rfl) (Or.inr rfl) _
      (shear_mem i j hij (Or.inr rfl) (Or.inl rfl) _ hF)))

/-- The transposition operation is an involution. -/
theorem tOp_tOp (i j : Fin n) (hij : i ≠ j) (F : Finset (Fin n) → ℂ) : tOp i j (tOp i j F) = F := by
  have hi : ∀ S : Finset (Fin n), i ∈ S ∆ {i, j} ↔ i ∉ S := fun S => by
    simp [Finset.mem_symmDiff, hij]
  have hj : ∀ S : Finset (Fin n), j ∈ S ∆ {i, j} ↔ j ∉ S := fun S => by
    simp [Finset.mem_symmDiff, hij.symm]
  have hss : ∀ S : Finset (Fin n), (S ∆ {i, j}) ∆ {i, j} = S := fun S => by
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  funext S
  simp only [tOp]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2, hi, hj, hss]

/-! ### Exterior multiplication -/

/-- The sign of `e_i ∧ e_j ∧ e_S = ± e_{S ∪ {i,j}}`. -/
def sgn2 (i j : Fin n) (S : Finset (Fin n)) : ℂ :=
  (-1) ^ ((S.filter (· < i)).card + (S.filter (· < j)).card)

/-- Left exterior multiplication by `e_i ∧ e_j`, on coefficients. -/
def wOp (i j : Fin n) (F : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => if i ∈ S ∧ j ∈ S then sgn2 i j (S \ {i, j}) * F (S \ {i, j}) else 0

/-- Left exterior multiplication by `1 + a e_i ∧ e_j`. -/
def lOp (i j : Fin n) (a : ℂ) (F : Finset (Fin n) → ℂ) : Finset (Fin n) → ℂ :=
  fun S => F S + a * wOp i j F S

/-- Inserting `m` increases the count of elements below `b` by one exactly when `m < b`. -/
theorem card_filter_insert_lt {Y : Finset (Fin n)} {m : Fin n} (hm : m ∉ Y) (b : Fin n) :
    ((insert m Y).filter (· < b)).card = (Y.filter (· < b)).card + if m < b then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hm (Finset.mem_filter.mp h').1)]
  · rfl

/-- For `k = j + 1` and `j ∉ X`, the elements of `X` below `k` and below `j` agree. -/
theorem card_filter_succ {X : Finset (Fin n)} {j k : Fin n} (hjk : j.val + 1 = k.val) (hj : j ∉ X) :
    (X.filter (· < k)).card = (X.filter (· < j)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxk⟩
    refine ⟨hx, ?_⟩
    have : x ≠ j := fun h => hj (h ▸ hx)
    have hxk' : x.val < k.val := hxk
    have : x.val ≠ j.val := fun h => this (Fin.ext h)
    show x.val < j.val
    omega
  · rintro ⟨hx, hxj⟩
    refine ⟨hx, ?_⟩
    have hxj' : x.val < j.val := hxj
    show x.val < k.val
    omega

/-- At an adjacent pair, `1 + a e_i ∧ e_{i+1}` is the shear `I + a|11⟩⟨00|`. -/
theorem lOp_adj (i j : Fin n) (hij : i.val + 1 = j.val) (a : ℂ) (F : Finset (Fin n) → ℂ) :
    lOp i j a F = shearOp i j 1 1 a F := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hi : ∀ S : Finset (Fin n), i ∈ S ∆ {i, j} ↔ i ∉ S := fun S => by
    simp [Finset.mem_symmDiff, hne]
  have hj : ∀ S : Finset (Fin n), j ∈ S ∆ {i, j} ↔ j ∉ S := fun S => by
    simp [Finset.mem_symmDiff, hne.symm]
  funext S
  simp only [lOp, wOp, shearOp, flipExp]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S
  · have hsd : S ∆ {i, j} = S \ {i, j} := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨h, h'⟩
        · rcases h with rfl | rfl <;> contradiction
      · rintro ⟨h, h'⟩; exact Or.inl ⟨h, h'⟩
    have hsg : sgn2 i j (S \ {i, j}) = 1 := by
      unfold sgn2
      rw [card_filter_succ hij (by simp), ← two_mul, pow_mul]
      simp
    simp [h1, h2, hi, hj, hsd, hsg]
  all_goals simp [h1, h2, hi, hj]

/-- **Conjugating `e_i ∧ e_j` by the transposition `(j, j+1)`** gives
`e_i ∧ e_{j+1}`. -/
theorem tOp_wOp (i j k : Fin n) (hij : i < j) (hjk : j.val + 1 = k.val)
    (F : Finset (Fin n) → ℂ) : tOp j k (wOp i j (tOp j k F)) = wOp i k F := by
  have hij' : i.val < j.val := hij
  have hne1 : i ≠ j := fun h => by rw [h] at hij'; omega
  have hne2 : i ≠ k := fun h => by rw [h] at hij'; omega
  have hne3 : j ≠ k := fun h => by rw [h] at hjk; omega
  have hki : ¬ k < i := fun h => by have : k.val < i.val := h; omega
  have hkj : ¬ k < j := fun h => by have : k.val < j.val := h; omega
  have hji : ¬ j < i := fun h => by have : j.val < i.val := h; omega
  have hjk' : j < k := by show j.val < k.val; omega
  funext S
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> by_cases h3 : k ∈ S
  · -- all three
    set X := S \ {i, j, k} with hXdef
    have hX : j ∉ X ∧ k ∉ X := by simp [X]
    have e1 : S \ {i, j} = insert k X := by
      rw [hXdef]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hn⟩
        by_cases hxk : x = k
        · exact Or.inl hxk
        · exact Or.inr ⟨hx, by (first | (clear * -; tauto) | tauto)⟩
      · rintro (rfl | ⟨hx, hn⟩)
        · exact ⟨h3, by (first | (clear * -; tauto) | tauto)⟩
        · exact ⟨hx, by (first | (clear * -; tauto) | tauto)⟩
    have e2 : S \ {i, k} = insert j X := by
      rw [hXdef]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hn⟩
        by_cases hxj : x = j
        · exact Or.inl hxj
        · exact Or.inr ⟨hx, by (first | (clear * -; tauto) | tauto)⟩
      · rintro (rfl | ⟨hx, hn⟩)
        · exact ⟨h2, by (first | (clear * -; tauto) | tauto)⟩
        · exact ⟨hx, by (first | (clear * -; tauto) | tauto)⟩
    have e3 : (insert k X) ∆ {j, k} = insert j X := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxj : x = j
      · subst hxj; simp [hX.1, hne3]
      · by_cases hxk : x = k
        · subst hxk; simp [hne3.symm, hX.2]
        · simp [hxj, hxk]
    have hkX : k ∉ X := hX.2
    have hjX : j ∉ X := hX.1
    simp only [tOp, wOp, h1, h2, h3, and_self, ↓reduceIte, e1, e2, Finset.mem_insert,
      hne3, hjX, or_false, true_or, false_or, not_true_eq_false, and_true, true_and]
    simp only [hne3.symm, false_or, hjX, not_false_eq_true, true_and, ↓reduceIte, e3]
    unfold sgn2
    rw [card_filter_insert_lt hkX, card_filter_insert_lt hkX, card_filter_insert_lt hjX,
      card_filter_insert_lt hjX, card_filter_succ hjk hjX]
    simp only [hki, hkj, hji, hjk', ↓reduceIte, add_zero, pow_add, pow_one]
    ring
  · simp [tOp, wOp, h1, h2, h3, Finset.mem_symmDiff, hne3, hne3.symm]
  · -- i, k but not j
    have e1 : (S ∆ {j, k}) \ {i, j} = S \ {i, k} := by
      ext x
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxk : x = k <;>
        simp_all [Finset.mem_symmDiff]
    have hjm : j ∈ S ∆ {j, k} := by simp [Finset.mem_symmDiff, h2]
    have him : i ∈ S ∆ {j, k} := by simp [Finset.mem_symmDiff, h1, hne1, hne2]
    have hjn : j ∉ S \ {i, k} := by simp [h2]
    have hkn : k ∉ S \ {i, k} := by simp
    simp only [tOp, wOp, h1, h2, h3, him, hjm, e1, hjn, hkn, and_self, and_true, true_and,
      not_true_eq_false, not_false_eq_true, false_and, and_false, ↓reduceIte]
    unfold sgn2
    rw [card_filter_succ hjk hjn]
  · simp [tOp, wOp, h1, h2, h3, Finset.mem_symmDiff, hne1, hne2]
  all_goals simp [tOp, wOp, h1, h2, h3, Finset.mem_symmDiff, hne1, hne2]

/-- The transposition operation is linear. -/
theorem tOp_lin (i j : Fin n) (G H : Finset (Fin n) → ℂ) (a : ℂ) :
    tOp i j (fun S => G S + a * H S) = fun S => tOp i j G S + a * tOp i j H S := by
  funext S
  simp only [tOp]
  split_ifs <;> ring

/-- The long pair operation from `i` to `k` is the conjugate of that from `i` to `j` by the
    adjacent transposition. -/
theorem lOp_conj (i j k : Fin n) (hij : i < j) (hjk : j.val + 1 = k.val) (a : ℂ)
    (F : Finset (Fin n) → ℂ) : lOp i k a F = tOp j k (lOp i j a (tOp j k F)) := by
  have hne : j ≠ k := fun h => by rw [h] at hjk; omega
  show (fun S => F S + a * wOp i k F S) =
    tOp j k (fun S => tOp j k F S + a * wOp i j (tOp j k F) S)
  rw [tOp_lin, tOp_tOp j k hne, tOp_wOp i j k hij hjk]

/-- **(Lemma 27.13)**: the closure is stable under `1 + a e_i ∧ e_j` for all
`i < j`. -/
theorem lOp_mem_closure (a : ℂ) {F : Finset (Fin n) → ℂ}
    (hF : F ∈ closure {G | Realizable G}) :
    ∀ (d : ℕ) (i j : Fin n), j.val = i.val + 1 + d → lOp i j a F ∈ closure {G | Realizable G}
  | 0, i, j, h => by
    rw [lOp_adj i j (by omega)]
    exact shear_mem i j (by omega) (Or.inl rfl) (Or.inl rfl) a hF
  | d + 1, i, k, h => by
    let j : Fin n := ⟨k.val - 1, by omega⟩
    have hij : i < j := by show i.val < k.val - 1; omega
    have hjk : j.val + 1 = k.val := by show k.val - 1 + 1 = k.val; omega
    rw [lOp_conj i j k hij hjk]
    refine tOp_mem_closure j k hjk ?_
    exact lOp_mem_closure_aux a (tOp_mem_closure j k hjk hF) d i j (by show k.val - 1 = _; omega)
where
  lOp_mem_closure_aux (a : ℂ) {G : Finset (Fin n) → ℂ} (hG : G ∈ closure {G | Realizable G})
      (d : ℕ) (i j : Fin n) (h : j.val = i.val + 1 + d) : lOp i j a G ∈ closure {G | Realizable G} :=
    lOp_mem_closure a hG d i j h

/-! ### Realizable signatures are matchgates -/

open SymPlGH.Bridge

/-- The vacuum signature is a matchgate signature. -/
theorem vac_matchgate : CaiFuMatchgateIdentities (vac : Finset (Fin n) → ℂ) := by
  intro a b
  refine Finset.sum_eq_zero fun p hp => ?_
  by_cases ha : a ∆ {p} = ∅
  · by_cases hb : b ∆ {p} = ∅
    · exfalso
      have h1 : a = {p} := by
        have e : a = (a ∆ {p}) ∆ {p} := by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
        rw [e, ha]
        ext x; simp [Finset.mem_symmDiff]
      have h2 : b = {p} := by
        have e : b = (b ∆ {p}) ∆ {p} := by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
        rw [e, hb]
        ext x; simp [Finset.mem_symmDiff]
      rw [h1, h2, symmDiff_self] at hp
      simp at hp
    · simp [vac, hb]
  · simp [vac, ha]

/-- Diagonal operations preserve matchgate signatures. -/
theorem dOp_matchgate (i : Fin n) (s : ℂ) {F : Finset (Fin n) → ℂ}
    (hF : CaiFuMatchgateIdentities F) : CaiFuMatchgateIdentities (dOp i s F) := by
  intro a b
  have c : ∀ S : Finset (Fin n), (if i ∈ S then s else 1) = s ^ (if i ∈ S then 1 else 0) :=
    fun S => by split_ifs <;> simp
  have hterm : ∀ p ∈ a ∆ b, (if i ∈ a ∆ {p} then s else 1) * (if i ∈ b ∆ {p} then s else 1) =
      (if i ∈ a then s else 1) * (if i ∈ b then s else 1) := by
    intro p hp
    by_cases hpi : p = i
    · subst hpi
      rcases Finset.mem_symmDiff.mp hp with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;>
        simp [Finset.mem_symmDiff, ha, hb, mul_comm]
    · have h1 : (i ∈ a ∆ {p}) ↔ i ∈ a := by simp [Finset.mem_symmDiff, Ne.symm hpi]
      have h2 : (i ∈ b ∆ {p}) ↔ i ∈ b := by simp [Finset.mem_symmDiff, Ne.symm hpi]
      simp only [h1, h2]
  have := hF a b
  calc (∑ p ∈ a ∆ b, (-1 : ℂ) ^ ((a ∆ b).filter (· < p)).card *
        dOp i s F (a ∆ {p}) * dOp i s F (b ∆ {p}))
      = ((if i ∈ a then s else 1) * (if i ∈ b then s else 1)) *
          ∑ p ∈ a ∆ b, (-1 : ℂ) ^ ((a ∆ b).filter (· < p)).card * F (a ∆ {p}) * F (b ∆ {p}) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [dOp]
        rw [← hterm p hp]
        ring
    _ = 0 := by rw [this, mul_zero]

/-- Scalar multiples of matchgate signatures are matchgate signatures. -/
theorem smul_matchgate (c : ℂ) {F : Finset (Fin n) → ℂ} (hF : CaiFuMatchgateIdentities F) :
    CaiFuMatchgateIdentities (c • F) := by
  intro a b
  have := hF a b
  calc (∑ p ∈ a ∆ b, (-1 : ℂ) ^ ((a ∆ b).filter (· < p)).card * (c • F) (a ∆ {p}) *
        (c • F) (b ∆ {p}))
      = c ^ 2 * ∑ p ∈ a ∆ b, (-1 : ℂ) ^ ((a ∆ b).filter (· < p)).card * F (a ∆ {p}) *
          F (b ∆ {p}) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = 0 := by rw [this, mul_zero]

/-- Every realizable signature is a matchgate signature. -/
theorem realizable_matchgate {F : Finset (Fin n) → ℂ} (h : Realizable F) :
    CaiFuMatchgateIdentities F := by
  induction h with
  | vac => exact vac_matchgate
  | dOp i s _ ih => exact dOp_matchgate i s ih
  | pOp i j hij t _ ih => exact caiFuMatchgateIdentities_pairFlip (j := i) (j' := j) hij ih t
  | smul c _ ih => exact smul_matchgate c ih

/-- The matchgate signatures form a closed set. -/
theorem isClosed_matchgate :
    IsClosed {F : Finset (Fin n) → ℂ | CaiFuMatchgateIdentities F} := by
  have : {F : Finset (Fin n) → ℂ | CaiFuMatchgateIdentities F} =
      ⋂ a : Finset (Fin n), ⋂ b : Finset (Fin n), {F | (∑ p ∈ a ∆ b,
        (-1 : ℂ) ^ ((a ∆ b).filter (· < p)).card * F (a ∆ {p}) * F (b ∆ {p})) = 0} := by
    ext F; simp [CaiFuMatchgateIdentities]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) continuous_const

/-- Every limit of realizable signatures is a matchgate signature. -/
theorem closure_matchgate {F : Finset (Fin n) → ℂ} (hF : F ∈ closure {G | Realizable G}) :
    CaiFuMatchgateIdentities F :=
  closure_minimal (fun _ hG => realizable_matchgate hG) isClosed_matchgate hF

/-! ### The Pfaffian product -/

/-- The pairs `i < j`. -/
def pairList (n : ℕ) : List (Fin n × Fin n) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).toList

/-- `∏_{i<j} (1 + a_{ij} e_i ∧ e_j)` applied to the vacuum Lemma 27.13. -/
def pfProd (L : List (Fin n × Fin n)) (a : Fin n → Fin n → ℂ) : Finset (Fin n) → ℂ :=
  L.foldr (fun p F => lOp p.1 p.2 (a p.1 p.2) F) vac

/-- Every Pfaffian product of pair operations lies in the closure of the realizable signatures. -/
theorem pfProd_mem (a : Fin n → Fin n → ℂ) :
    ∀ L : List (Fin n × Fin n), (∀ p ∈ L, p.1 < p.2) → pfProd L a ∈ closure {G | Realizable G}
  | [], _ => subset_closure Realizable.vac
  | p :: L, h => by
    have ih := pfProd_mem a L fun q hq => h q (by simp [hq])
    have hp := h p (by simp)
    exact lOp_mem_closure (a p.1 p.2) ih (p.2.val - p.1.val - 1) p.1 p.2
      (by have : p.1.val < p.2.val := hp; omega)

/-- The long pair operation keeps the value at the empty set. -/
theorem lOp_empty (p q : Fin n) (b : ℂ) (F : Finset (Fin n) → ℂ) : lOp p q b F ∅ = F ∅ := by
  simp [lOp, wOp]

/-- The long pair operation adds `b F(∅)` at its own pair and keeps the other pair values. -/
theorem lOp_pair {p q i j : Fin n} (hpq : p < q) (hij : i < j) (b : ℂ) (F : Finset (Fin n) → ℂ) :
    lOp p q b F {i, j} = F {i, j} + (if p = i ∧ q = j then b * F ∅ else 0) := by
  have hne : i ≠ j := ne_of_lt hij
  simp only [lOp, wOp, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : p = i ∧ q = j
  · obtain ⟨rfl, rfl⟩ := h
    have : ({p, q} : Finset (Fin n)) \ {p, q} = ∅ := by simp
    simp [this, sgn2]
  · have h' : ¬ ((p = i ∨ p = j) ∧ (q = i ∨ q = j)) := by
      rintro ⟨hp, hq⟩
      apply h
      have hpq' : p.val < q.val := hpq
      have hij' : i.val < j.val := hij
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · omega
      · exact ⟨rfl, rfl⟩
      · omega
      · omega
    simp [h, h']

/-- A Pfaffian product of distinct pairs is one at the empty set and `a i j` at each listed pair,
    zero at other pairs. -/
theorem pfProd_values (a : Fin n → Fin n → ℂ) :
    ∀ L : List (Fin n × Fin n), L.Nodup → (∀ p ∈ L, p.1 < p.2) →
      pfProd L a ∅ = 1 ∧ ∀ i j, i < j → pfProd L a {i, j} = if (i, j) ∈ L then a i j else 0
  | [], _, _ => ⟨by simp [pfProd, vac], fun i j hij => by
      simp [pfProd, vac, Finset.insert_ne_empty]⟩
  | p :: L, hnd, h => by
    obtain ⟨h0, h1⟩ := pfProd_values a L (List.nodup_cons.mp hnd).2 fun q hq => h q (by simp [hq])
    have hp := h p (by simp)
    refine ⟨?_, fun i j hij => ?_⟩
    · simp only [pfProd, List.foldr_cons] at h0 ⊢
      rw [lOp_empty]; exact h0
    · simp only [pfProd, List.foldr_cons] at h0 h1 ⊢
      rw [lOp_pair hp hij, h1 i j hij, h0]
      by_cases he : p = (i, j)
      · subst he
        have : (i, j) ∉ L := (List.nodup_cons.mp hnd).1
        simp [this]
      · have : ¬ (p.1 = i ∧ p.2 = j) := fun h' => he (Prod.ext h'.1 h'.2)
        simp only [this, ↓reduceIte, add_zero, List.mem_cons]
        by_cases hm : (i, j) ∈ L
        · simp [hm]
        · simp [hm, Ne.symm he]

/-- **(Lemma 27.13).** Every even matchgate `ψ` with `ψ(∅) = 1` lies in the
closure of the realizable signatures. -/
theorem matchgate_mem_closure_core {ψ : Finset (Fin n) → ℂ} (hψ : CaiFuMatchgateIdentities ψ)
    (h0 : ψ ∅ = 1) : ψ ∈ closure {G | Realizable G} := by
  let a : Fin n → Fin n → ℂ := fun i j => ψ {i, j}
  let L := pairList n
  have hL : L.Nodup := Finset.nodup_toList _
  have hLp : ∀ p ∈ L, p.1 < p.2 := fun p hp => by
    simpa [L, pairList] using hp
  have hmemL : ∀ i j : Fin n, i < j → (i, j) ∈ L := fun i j hij => by simp [L, pairList, hij]
  have hF := pfProd_mem a L hLp
  obtain ⟨hF0, hF2⟩ := pfProd_values a L hL hLp
  have heq : pfProd L a = ψ := by
    refine caiFuMatchgateIdentities_eq_of_pivot _ _ (closure_matchgate hF) hψ ∅
      (by rw [hF0]; exact one_ne_zero) (by rw [hF0, h0]) fun i j hne => ?_
    have hs : (∅ ∆ {i}) ∆ {j} = ({i, j} : Finset (Fin n)) := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.notMem_empty, false_and,
        not_false_eq_true, and_true, false_or, Finset.mem_insert]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [h]
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, fun h => hne h⟩
        · exact Or.inr ⟨rfl, fun h => hne h.symm⟩
    rw [hs]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hF2 i j h, ite_eq_left_of_eq_true _ _ (eq_true (hmemL i j h))]
    · rw [Finset.pair_comm, hF2 j i h, ite_eq_left_of_eq_true _ _ (eq_true (hmemL j i h))]
  rw [← heq]
  exact hF

end SymPlGH.Hardness.Sorted.Cycles
