module

public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed
public import SymPlGH.Hardness.Ordinary.Chart.Isotropic

/-!
# One Ising product for all outer labels (Lemma 34.6)

At an extremal pump of a host that is not `#P`-hard the pump is, in the bijection of Theorem
34.5, a positive multiple of a direct sum over the outer labels `g` of `I ⊗ W_g ⊗ J`, with an
Ising product `W_g` whose couplings depend only on `g` (`pumpForm_of_commonActive`). The couplings
of the different outer labels are the same numbers, counted with multiplicity: the row sums of the
entrywise powers of the pump are one number by the unary test, the row sum of the `n`-th power on
the outer part `g` is a fixed multiple of `∏_t (1 + κ_{g,t}^n)`, and these products for all `n`
determine the multiset of the couplings. A permutation of the bits in each outer part then makes
the couplings equal bit by bit.

* `multiset_eq_of_prod_one_add_pow`: a multiset of numbers in `(0, 1)` is determined by the
  products `∏ (1 + a^n)`, `n ≥ 1`.
* `oneIsingProduct`: Lemma 34.6 with couplings that do not depend on the outer label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OneIsingProduct

open scoped BigOperators

/-! ### A multiset in `(0, 1)` from the products `∏ (1 + a^n)` -/

section Multisets

/-- The number of sub-multisets of `A` with product `z`. -/
def subCount (A : Multiset ℝ) (z : ℝ) : ℕ := (A.powerset.map Multiset.prod).count z

theorem subCount_cons {x : ℝ} (hx : x ≠ 0) (A : Multiset ℝ) (z : ℝ) :
    subCount (x ::ₘ A) z = subCount A z + subCount A (z / x) := by
  unfold subCount
  rw [Multiset.powerset_cons, Multiset.map_add, Multiset.count_add, Multiset.map_map]
  congr 1
  have e : (Multiset.prod ∘ Multiset.cons x) = (fun y => x * y) ∘ Multiset.prod := by
    funext t
    simp
  rw [e, ← Multiset.map_map]
  have hz : z = x * (z / x) := by field_simp
  conv_lhs => rw [hz]
  exact Multiset.count_map_eq_count' _ _ (mul_right_injective₀ hx) _

theorem prod_pos_le_one {A : Multiset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1) :
    0 < A.prod ∧ A.prod ≤ 1 := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have ha := hA a (Multiset.mem_cons_self a A)
    obtain ⟨h1, h2⟩ := ih fun b hb => hA b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.prod_cons]
    exact ⟨mul_pos ha.1 h1, by nlinarith⟩

theorem prod_le_of_mem {A : Multiset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1) {y : ℝ} (hy : y ∈ A) :
    A.prod ≤ y := by
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.prod_cons]
  have hy' := hA y (Multiset.mem_cons_self y B)
  obtain ⟨h1, h2⟩ := prod_pos_le_one fun b hb => hA b (Multiset.mem_cons_of_mem hb)
  nlinarith

theorem mem_of_subCount_pos {A : Multiset ℝ} {z : ℝ} (h : 0 < subCount A z) :
    ∃ t ≤ A, t.prod = z := by
  have hm := Multiset.count_pos.mp h
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hm
  exact ⟨t, Multiset.mem_powerset.mp ht, rfl⟩

theorem subCount_eq_zero {A : Multiset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1) {z : ℝ}
    (hz : z ≤ 0 ∨ 1 < z) : subCount A z = 0 := by
  by_contra h
  obtain ⟨t, ht, rfl⟩ := mem_of_subCount_pos (Nat.pos_of_ne_zero h)
  have := prod_pos_le_one fun a ha => hA a (Multiset.mem_of_le ht ha)
  rcases hz with hz | hz <;> linarith [this.1, this.2]

theorem subCount_mem_pos {A : Multiset ℝ} {y : ℝ} (hy : y ∈ A) : 0 < subCount A y := by
  unfold subCount
  apply Multiset.count_pos.mpr
  refine Multiset.mem_map.mpr ⟨{y}, Multiset.mem_powerset.mpr ?_, by simp⟩
  exact Multiset.singleton_le.mpr hy

/-- An element of a sub-multiset with product `z < 1`. -/
theorem exists_ge_of_subCount_pos {A : Multiset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1) {z : ℝ}
    (hz : z < 1) (h : 0 < subCount A z) : ∃ y ∈ A, z ≤ y := by
  obtain ⟨t, ht, rfl⟩ := mem_of_subCount_pos h
  have htA : ∀ a ∈ t, 0 < a ∧ a < 1 := fun a ha => hA a (Multiset.mem_of_le ht ha)
  rcases Multiset.empty_or_exists_mem t with h0 | ⟨y, hy⟩
  · subst h0
    simp at hz
  · exact ⟨y, Multiset.mem_of_le ht hy, prod_le_of_mem htA hy⟩

/-- Cancellation of `f(z) + f(z/x)` for counts supported in `(0, 1]`. -/
theorem eq_of_add_div {f g : ℝ → ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hf : ∀ z, z ≤ 0 ∨ 1 < z → f z = 0) (hg : ∀ z, z ≤ 0 ∨ 1 < z → g z = 0)
    (h : ∀ z, f z + f (z / x) = g z + g (z / x)) (z : ℝ) : f z = g z := by
  let D : ℝ → ℤ := fun w => (f w : ℤ) - g w
  have hD : ∀ w, D w = - D (w / x) := by
    intro w
    have := h w
    simp only [D]
    omega
  have hk : ∀ k : ℕ, ∀ w, D w = (-1) ^ k * D (w / x ^ k) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [ih w, hD (w / x ^ k), pow_succ, div_div]
      ring
  rcases le_or_gt z 0 with hz | hz
  · rw [hf z (Or.inl hz), hg z (Or.inl hz)]
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one hz hx1
  have hbig : 1 < z / x ^ k := by
    rw [lt_div_iff₀ (pow_pos hx0 k)]
    linarith
  have h0 : D (z / x ^ k) = 0 := by
    simp only [D, hf _ (Or.inr hbig), hg _ (Or.inr hbig)]
    simp
  have := hk k z
  rw [h0, mul_zero] at this
  simp only [D] at this
  omega

/-- **The sub-multiset products determine a multiset in `(0, 1)`.** -/
theorem eq_of_subCount_eq : ∀ (n : ℕ) (A B : Multiset ℝ), A.card = n →
    (∀ a ∈ A, 0 < a ∧ a < 1) → (∀ b ∈ B, 0 < b ∧ b < 1) →
    (∀ z, subCount A z = subCount B z) → A = B := by
  intro n
  induction n with
  | zero =>
    intro A B hn hA hB h
    have hA0 : A = 0 := Multiset.card_eq_zero.mp hn
    subst hA0
    rcases Multiset.empty_or_exists_mem B with h0 | ⟨y, hy⟩
    · exact h0.symm
    · exfalso
      have hpos := subCount_mem_pos hy
      rw [← h y] at hpos
      have hy' := hB y hy
      simp [subCount, hy'.2.ne] at hpos
  | succ n ih =>
    intro A B hn hA hB h
    have hne : A ≠ 0 := by
      intro h0
      rw [h0] at hn
      simp at hn
    obtain ⟨x, hxA, hxmax⟩ := A.toFinset.exists_max_image id
      (Multiset.toFinset_nonempty.mpr hne)
    rw [Multiset.mem_toFinset] at hxA
    simp only [id, Multiset.mem_toFinset] at hxmax
    have hx := hA x hxA
    have hxB : x ∈ B := by
      have h1 := subCount_mem_pos hxA
      rw [h x] at h1
      obtain ⟨y, hyB, hxy⟩ := exists_ge_of_subCount_pos hB hx.2 h1
      have h2 := subCount_mem_pos hyB
      rw [← h y] at h2
      obtain ⟨w, hwA, hyw⟩ := exists_ge_of_subCount_pos hA (hB y hyB).2 h2
      have := hxmax w hwA
      have hxy' : x = y := le_antisymm hxy (hyw.trans this)
      rw [hxy']
      exact hyB
    obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem hxA
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hxB
    have hA' : ∀ a ∈ A', 0 < a ∧ a < 1 := fun a ha => hA a (Multiset.mem_cons_of_mem ha)
    have hB' : ∀ b ∈ B', 0 < b ∧ b < 1 := fun b hb => hB b (Multiset.mem_cons_of_mem hb)
    have hcancel : ∀ z, subCount A' z = subCount B' z := by
      apply eq_of_add_div hx.1 hx.2 (fun z hz => subCount_eq_zero hA' hz)
        (fun z hz => subCount_eq_zero hB' hz)
      intro z
      have := h z
      rwa [subCount_cons hx.1.ne', subCount_cons hx.1.ne'] at this
    rw [ih A' B' (by simpa using hn) hA' hB' hcancel]

theorem prod_one_add_pow (A : Multiset ℝ) (m : ℕ) :
    (A.map fun a => 1 + a ^ m).prod = ((A.powerset.map Multiset.prod).map fun y => y ^ m).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.powerset_cons, Multiset.map_add,
      Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map, add_mul, one_mul]
    congr 1
    rw [← Multiset.sum_map_mul_left, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [mul_pow]

theorem sum_map_eq_sum_count (U : Multiset ℝ) (S : Finset ℝ) (hS : U.toFinset ⊆ S) (f : ℝ → ℝ) :
    (U.map f).sum = ∑ μ ∈ S, (U.count μ : ℝ) * f μ := by
  rw [Finset.sum_multiset_map_count]
  simp_rw [nsmul_eq_mul]
  apply Finset.sum_subset hS
  intro μ _ hμ
  rw [Multiset.mem_toFinset] at hμ
  simp [Multiset.count_eq_zero.mpr hμ]

/-- Equal power sums of two multisets of positive numbers give equal counts. -/
theorem count_eq_of_powerSums {U V : Multiset ℝ} (hU : ∀ y ∈ U, 0 < y) (hV : ∀ y ∈ V, 0 < y)
    (h : ∀ m : ℕ, (U.map fun y => y ^ (m + 1)).sum = (V.map fun y => y ^ (m + 1)).sum) (z : ℝ) :
    U.count z = V.count z := by
  classical
  let S := (U + V).toFinset
  have hUS : U.toFinset ⊆ S := fun μ hμ => by
    simp only [S, Multiset.mem_toFinset, Multiset.mem_add] at hμ ⊢; exact Or.inl hμ
  have hVS : V.toFinset ⊆ S := fun μ hμ => by
    simp only [S, Multiset.mem_toFinset, Multiset.mem_add] at hμ ⊢; exact Or.inr hμ
  let d : ℝ → ℝ := fun μ => ((U.count μ : ℝ) - V.count μ) * μ
  have hd : ∀ m : ℕ, ∑ μ ∈ S, d μ * μ ^ m = 0 := by
    intro m
    have e := h m
    rw [sum_map_eq_sum_count U S hUS, sum_map_eq_sum_count V S hVS, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at e
    rw [← e]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [d]
    ring
  by_cases hz : z ∈ S
  · have h0 := SymPlGH.Hardness.Ordinary.Chart.eq_zero_of_powerSums S d hd z hz
    have hzpos : 0 < z := by
      simp only [S, Multiset.mem_toFinset, Multiset.mem_add] at hz
      rcases hz with hz | hz
      · exact hU z hz
      · exact hV z hz
    have : (U.count z : ℝ) - V.count z = 0 := (mul_eq_zero.mp h0).resolve_right hzpos.ne'
    exact_mod_cast sub_eq_zero.mp this
  · simp only [S, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hz
    rw [Multiset.count_eq_zero.mpr hz.1, Multiset.count_eq_zero.mpr hz.2]

/-- **A multiset of numbers in `(0, 1)` is determined by the products `∏ (1 + a^n)`, `n ≥ 1`.** -/
theorem multiset_eq_of_prod_one_add_pow {A B : Multiset ℝ} (hA : ∀ a ∈ A, 0 < a ∧ a < 1)
    (hB : ∀ b ∈ B, 0 < b ∧ b < 1)
    (h : ∀ m : ℕ, (A.map fun a => 1 + a ^ (m + 1)).prod = (B.map fun b => 1 + b ^ (m + 1)).prod) :
    A = B := by
  refine eq_of_subCount_eq _ A B rfl hA hB fun z => ?_
  apply count_eq_of_powerSums
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
    exact (prod_pos_le_one fun a ha => hA a (Multiset.mem_of_le (Multiset.mem_powerset.mp ht) ha)).1
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
    exact (prod_pos_le_one fun a ha => hB a (Multiset.mem_of_le (Multiset.mem_powerset.mp ht) ha)).1
  · intro m
    rw [← prod_one_add_pow, ← prod_one_add_pow]
    exact h m

end Multisets

/-! ### The pump -/

section Pump

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart

/-- The row sum of an entrywise power of a matrix of block form: on the outer part `g` it is
`scale^(m+1) · h · ∏_c (1 + ρ_{g,c}^(m+1))`. -/
theorem rowSum_pow_of_blockForm {n h s e : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (label : Fin n ≃ Fin h × Fin s × Cube e × Fin h) (ρ : Fin h → Fin e → ℝ) (scale : ℝ)
    (form : ∀ u v, X u v = scale *
      (if (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 then
        ∏ c, (if (label u).2.2.1 c = (label v).2.2.1 c then 1 else ρ (label u).1 c) else 0))
    (m : ℕ) (u : Fin n) :
    ∑ v, X u v ^ (m + 1) = scale ^ (m + 1) * h * ∏ c, (1 + ρ (label u).1 c ^ (m + 1)) := by
  have key : ∀ w : Fin h × Fin s × Cube e × Fin h, X u (label.symm w) ^ (m + 1) =
      if (label u).1 = w.1 ∧ (label u).2.1 = w.2.1 then scale ^ (m + 1) *
        ∏ c, (if (label u).2.2.1 c = w.2.2.1 c then 1 else ρ (label u).1 c ^ (m + 1)) else 0 := by
    intro w
    rw [form, Equiv.apply_symm_apply]
    split_ifs
    · rw [mul_pow, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      split_ifs <;> simp
    · simp
  rw [← Equiv.sum_comp label.symm]
  simp_rw [key]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (label u).1 (fun g' _ hg' =>
      Finset.sum_eq_zero fun r _ => by simp [Ne.symm hg']) (by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (label u).2.1 (fun p' _ hp' =>
      Finset.sum_eq_zero fun r _ => by simp [Ne.symm hp']) (by simp)]
  simp only [and_self, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  have hconst : ∀ x : Cube e, (∑ _a : Fin h, scale ^ (m + 1) *
      ∏ c, (if (label u).2.2.1 c = x c then 1 else ρ (label u).1 c ^ (m + 1))) =
      (h : ℝ) * (scale ^ (m + 1) *
        ∏ c, (if (label u).2.2.1 c = x c then 1 else ρ (label u).1 c ^ (m + 1))) := by
    intro x
    simp
  rw [Finset.sum_congr rfl fun x _ => hconst x, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun c (b : ZMod 2) =>
      if (label u).2.2.1 c = b then (1 : ℝ) else ρ (label u).1 c ^ (m + 1))]
  simp only [IsingOn.sum_if_eq]
  ring

theorem multiset_count_univ {e : ℕ} (f : Fin e → ℝ) (z : ℝ) :
    ((Finset.univ : Finset (Fin e)).val.map f).count z = Fintype.card {c // f c = z} := by
  rw [Multiset.count_map, Fintype.card_subtype]
  rw [← Finset.filter_val, Finset.card_val]
  congr 1
  ext c
  simp [eq_comm]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **One Ising product for all outer labels** (Lemma 34.6, with the couplings the same for all
outer labels). If the problem is not `#P`-hard and the Hadamard part has unit diagonal, let `X` be
an extremal pump and `F` its bijection of Theorem 34.5 (outer label `g`, residual label `p`, bit
vector `s`, hidden label `k`). Then:

* the pump is `c · [g = g'] [p = p'] ∏_t κ_{g,t}^[s_t ≠ s'_t]` with couplings `κ_{g,t}` strictly
  between `0` and `1` and algebraic, and the couplings `κ_{g,1}, …, κ_{g,e}`, counted with
  multiplicity, are the same for all outer labels `g`;
* so the bits of each outer part `g` can be renumbered by a permutation `σ g` so that
  `κ_{g,t} = κ_t` for all `g`:
  `X((g,p,s,k),(g',p',s',k')) = c · [g = g'] [p = p'] ∏_t κ_t^[s_{σ_g t} ≠ s'_{σ_g t}]`. -/
theorem oneIsingProduct_core (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : IsExtremalPump P L X) (F : FactorForm P L X) :
    (∃ κ : Fin F.h → Fin F.e → ℝ, (∀ g t, 0 < κ g t) ∧ (∀ g t, κ g t < 1) ∧
      (∀ g t, IsAlgebraic ℚ (κ g t)) ∧
      (∀ g g', (Finset.univ : Finset (Fin F.e)).val.map (κ g) =
        (Finset.univ : Finset (Fin F.e)).val.map (κ g')) ∧
      ∀ u v, X u v = F.scale *
        (if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
          ∏ t, (if (F.label u).2.2.1 t = (F.label v).2.2.1 t then 1 else κ (F.label u).1 t)
        else 0)) ∧
    ∃ (σ : Fin F.h → Equiv.Perm (Fin F.e)) (κ : Fin F.e → ℝ),
      (∀ t, 0 < κ t) ∧ (∀ t, κ t < 1) ∧ (∀ t, IsAlgebraic ℚ (κ t)) ∧
      ∀ u v, X u v = F.scale *
        (if (F.label u).1 = (F.label v).1 ∧ (F.label u).2.1 = (F.label v).2.1 then
          ∏ t, (if (F.label u).2.2.1 (σ (F.label u).1 t) = (F.label v).2.2.1 (σ (F.label u).1 t)
            then 1 else κ t)
        else 0) := by
  obtain ⟨ρ, hρ0, hρ1, hρa, form⟩ :=
    F.pumpForm_of_commonActive (commonActiveTheorem P L hdiag nh X hX F)
  have hh : 0 < F.h := by have := F.two_le_h; omega
  let g₀ : Fin F.h := ⟨0, hh⟩
  let p₀ : Fin F.s := ⟨0, F.s_pos⟩
  let a₀ : Fin F.h := ⟨0, hh⟩
  let row : Fin F.h → Fin L.order := fun g => F.label.symm (g, p₀, 0, a₀)
  have hXc : ClassActual P L X := ClassActualPump.classActual hX.1
  have nn : ∀ a b, 0 ≤ X a b := hX.1.1.1
  have hdpos : ∀ a, 0 < X a a := by
    intro a
    rw [form]
    simp [F.scale_pos]
  have hprod : ∀ g (m : ℕ), ∏ c, (1 + ρ g c ^ (m + 1)) = ∏ c, (1 + ρ g₀ c ^ (m + 1)) := by
    intro g m
    have e := classActual_rowMoments_eq nh hXc nn hdpos (m + 1) (Nat.succ_pos m) (row g) (row g₀)
    rw [rowSum_pow_of_blockForm X F.label ρ F.scale form,
      rowSum_pow_of_blockForm X F.label ρ F.scale form] at e
    simp only [row, Equiv.apply_symm_apply] at e
    have hne : F.scale ^ (m + 1) * (F.h : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ F.scale_pos.ne') (by exact_mod_cast hh.ne')
    exact mul_left_cancel₀ hne e
  have hms : ∀ g, (Finset.univ : Finset (Fin F.e)).val.map (ρ g) =
      (Finset.univ : Finset (Fin F.e)).val.map (ρ g₀) := by
    intro g
    refine multiset_eq_of_prod_one_add_pow ?_ ?_ fun m => ?_
    · intro a ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ha
      exact ⟨hρ0 g c, hρ1 g c⟩
    · intro a ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ha
      exact ⟨hρ0 g₀ c, hρ1 g₀ c⟩
    · rw [Multiset.map_map, Multiset.map_map]
      exact hprod g m
  have hcard : ∀ g z, Fintype.card {c // ρ g₀ c = z} = Fintype.card {c // ρ g c = z} := by
    intro g z
    rw [← multiset_count_univ, ← multiset_count_univ, hms g]
  let σ : Fin F.h → Equiv.Perm (Fin F.e) := fun g =>
    Equiv.ofFiberEquiv (fun z => Fintype.equivOfCardEq (hcard g z))
  have hσ : ∀ g t, ρ g (σ g t) = ρ g₀ t := fun g t => Equiv.ofFiberEquiv_map _ t
  refine ⟨⟨ρ, hρ0, hρ1, hρa, fun g g' => (hms g).trans (hms g').symm, form⟩,
    σ, ρ g₀, hρ0 g₀, hρ1 g₀, hρa g₀, fun u v => ?_⟩
  rw [form u v]
  split_ifs
  · congr 1
    rw [← Equiv.prod_comp (σ (F.label u).1)]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hσ]
  · rfl

end Pump

end SymPlGH.Paper.OneIsingProduct
