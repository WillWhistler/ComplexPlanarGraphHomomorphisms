module

public import SymPlGH.Structure.Grid.Ising

/-!
# Walsh characters, tensor binaries and one common character

Section 23, the algebra at every datum: a binary observation, and one cap that separates neighbouring
characters.

* `spanTable α β` is the tensor product of the local binaries `α_j I₂ + β_j J₂`,
  the form that Lemma 21.5, with the trace assertion, gives for a binary of
  nonzero trace. `spanTable_walsh` shows that it is diagonal in the Walsh basis
  with eigenvalue `∏_j μ_j(h_j)`, so its nonzero Walsh support is a product set
  (`walshEigen_ne_zero_iff`).
* `rankOne_character`: a rank-one table `f(s) g(u)` of this form with `g ≠ 0`
  has `f` proportional to one character. This is a step of Section 23 (Lemma 23.1),
  proved directly from one nonzero Walsh coefficient of `g`.
* `common_of_tensor_of_cap`: if a sum of characters with nonvanishing weights is
  of tensor form, and a cap value separating neighbouring characters is constant
  on the characters that occur, then only one character occurs (Section 23).
* `capProduct_separates`: the cap `∏_j (1 + (-1)^{h_j} r_j)` with `0 < r_j < 1`
  separates neighbouring characters.

Words are `Fin e → Fin 2`; characters are indexed by `Fin e → Bool` and are
`signCharacter` of `SymPlGH.Structure.Grid`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Characters

open SymPlGH.Structure.Grid
open scoped BigOperators

/-- The words of the grid `𝔽₂^e`. -/
abbrev Word (e : ℕ) := Fin e → Fin 2

section Field

variable {K : Type} [Field K]

/-- The character `χ_h(s) = (-1)^{h·s}`. -/
abbrev chi {e : ℕ} (h : Fin e → Bool) (s : Word e) : K := signCharacter h s

/-- The spin of zero is one. -/
@[simp] theorem spin_zero : (spin 0 : K) = 1 := by simp [spin]
/-- The spin of one is minus one. -/
@[simp] theorem spin_one : (spin 1 : K) = -1 := by simp [spin]

/-- Every Walsh character is 1 at zero. -/
@[simp] theorem chi_zero {e : ℕ} (h : Fin e → Bool) : (chi h 0 : K) = 1 :=
  signCharacter_zero h

private theorem local_orth (b b' : Bool) :
    ∑ c : Fin 2, (spin c : K) ^ (if b then 1 else 0) * spin c ^ (if b' then 1 else 0) =
      if b = b' then 2 else 0 := by
  cases b <;> cases b' <;> norm_num [Fin.sum_univ_two]

private theorem local_dual (c c' : Fin 2) :
    ∑ b : Bool, (spin c : K) ^ (if b then 1 else 0) * spin c' ^ (if b then 1 else 0) =
      if c = c' then 2 else 0 := by
  fin_cases c <;> fin_cases c' <;> norm_num

private theorem prod_ite_two {ι : Type} [Fintype ι] [DecidableEq ι] {γ : Type}
    (x y : ι → γ) [DecidableEq γ] :
    (∏ i, (if x i = y i then (2 : K) else 0)) = if x = y then 2 ^ Fintype.card ι else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const]
  · simp only [hxy, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Orthogonality of the characters. -/
theorem sum_chi_mul {e : ℕ} (h h' : Fin e → Bool) :
    ∑ s : Word e, (chi h s : K) * chi h' s = if h = h' then 2 ^ e else 0 := by
  classical
  simp only [chi, signCharacter, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun ν (c : Fin 2) =>
    (spin c : K) ^ (if h ν then 1 else 0) * spin c ^ (if h' ν then 1 else 0))]
  simp_rw [local_orth]
  rw [prod_ite_two, Fintype.card_fin]

/-- The dual orthogonality, summing over the characters. -/
theorem sum_chi_dual {e : ℕ} (s u : Word e) :
    ∑ h : Fin e → Bool, (chi h s : K) * chi h u = if s = u then 2 ^ e else 0 := by
  classical
  simp only [chi, signCharacter, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun ν (b : Bool) =>
    (spin (s ν) : K) ^ (if b then 1 else 0) * spin (u ν) ^ (if b then 1 else 0))]
  simp_rw [local_dual]
  rw [prod_ite_two, Fintype.card_fin]

/-- The Walsh coefficient `ĝ(h) = ∑_u g(u) χ_h(u)`. -/
def walsh {e : ℕ} (g : Word e → K) (h : Fin e → Bool) : K := ∑ u, g u * chi h u

/-- Walsh inversion: summing the Walsh transform against the characters recovers `2 ^ e` times the
    original function. -/
theorem walsh_inversion {e : ℕ} (g : Word e → K) (s : Word e) :
    ∑ h, walsh g h * chi h s = 2 ^ e * g s := by
  classical
  unfold walsh
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_chi_dual]
  simp [mul_comm]

/-- A function with vanishing Walsh coefficients is zero. -/
theorem eq_zero_of_walsh [CharZero K] {e : ℕ} (g : Word e → K) (hg : ∀ h, walsh g h = 0) :
    g = 0 := by
  funext s
  have hinv := walsh_inversion g s
  simp only [hg, zero_mul, Finset.sum_const_zero] at hinv
  have h2 : (2 : K) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  exact (mul_eq_zero.mp hinv.symm).resolve_left h2

/-- The tensor product of the local binaries `α_j I₂ + β_j J₂`. -/
def spanTable {e : ℕ} (α β : Fin e → K) (s u : Word e) : K :=
  ∏ j, ((if s j = u j then α j else 0) + β j)

/-- The local Walsh eigenvalue of `α I₂ + β J₂`. -/
def localEigen (α β : K) (b : Bool) : K := if b then α else α + 2 * β

/-- The Walsh eigenvalue of `spanTable α β` at the character `h`. -/
def walshEigen {e : ℕ} (α β : Fin e → K) (h : Fin e → Bool) : K :=
  ∏ j, localEigen (α j) (β j) (h j)

private theorem local_eigen (α β : K) (c : Fin 2) (b : Bool) :
    ∑ d : Fin 2, ((if c = d then α else 0) + β) * (spin d : K) ^ (if b then 1 else 0) =
      localEigen α β b * spin c ^ (if b then 1 else 0) := by
  fin_cases c <;> cases b <;> simp [Fin.sum_univ_two, localEigen] <;> ring

/-- **(Lemma 21.9).** `spanTable α β` is diagonal in the Walsh basis. -/
theorem spanTable_walsh {e : ℕ} (α β : Fin e → K) (s : Word e) (h : Fin e → Bool) :
    ∑ u, spanTable α β s u * chi h u = walshEigen α β h * chi h s := by
  classical
  simp only [spanTable, chi, signCharacter, walshEigen, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (d : Fin 2) =>
    ((if s j = d then α j else 0) + β j) * (spin d : K) ^ (if h j then 1 else 0))]
  simp_rw [local_eigen]

/-- **(for Theorem 23.3).** The nonzero Walsh eigenvalues of a tensor binary form a product
set in the given coordinates. -/
theorem walshEigen_ne_zero_iff {e : ℕ} (α β : Fin e → K) (h : Fin e → Bool) :
    walshEigen α β h ≠ 0 ↔ ∀ j, localEigen (α j) (β j) (h j) ≠ 0 := by
  simp [walshEigen, Finset.prod_ne_zero_iff]

/-- **(Lemmas 21.9 and 23.1), last sentence.** A rank-one table of tensor form, with nonzero
right factor, has left factor proportional to one character. -/
theorem rankOne_character [CharZero K] {e : ℕ} (c₀ : K) (α β : Fin e → K) (f g : Word e → K)
    (hZ : ∀ s u, c₀ * spanTable α β s u = f s * g u) (hg : g ≠ 0) :
    ∃ (h : Fin e → Bool) (c : K), ∀ s, f s = c * chi h s := by
  obtain ⟨h, hh⟩ : ∃ h, walsh g h ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (eq_zero_of_walsh g hall)
  refine ⟨h, c₀ * walshEigen α β h / walsh g h, fun s => ?_⟩
  have key := congrArg (c₀ * ·) (spanTable_walsh α β s h)
  simp only [Finset.mul_sum, ← mul_assoc] at key
  simp_rw [hZ, mul_assoc, ← Finset.mul_sum] at key
  change f s * walsh g h = _ at key
  field_simp
  rw [key]
  ring

/-- The Walsh coefficient at the zero row of a sum of characters. -/
theorem walsh_zeroRow_of_sum {e : ℕ} {A : Type} (act : Finset A) (hA : A → Fin e → Bool)
    (w : A → K) (h : Fin e → Bool) :
    ∑ u : Word e, (∑ a ∈ act, w a * chi (hA a) 0 * chi (hA a) u) * chi h u =
      2 ^ e * ∑ a ∈ act.filter (fun a => hA a = h), w a := by
  classical
  simp_rw [chi_zero, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_chi_mul, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- **(for Theorem 23.3), the algebra.** Let a sum of characters `h_a`, `a ∈ act`, with
weights whose sum over each occurring character is nonzero, be of tensor form.
If a cap value separating neighbouring characters is constant on the occurring
characters, then only one character occurs. -/
theorem common_of_tensor_of_cap [CharZero K] {e : ℕ} {A : Type} (act : Finset A)
    (hA : A → Fin e → Bool) (w : A → K) (c₀ : K) (α β : Fin e → K)
    (hZ : ∀ s u, ∑ a ∈ act, w a * chi (hA a) s * chi (hA a) u = c₀ * spanTable α β s u)
    (hw : ∀ h, (∃ a ∈ act, hA a = h) → ∑ a ∈ act.filter (fun a => hA a = h), w a ≠ 0)
    {R : Type} (cap : (Fin e → Bool) → R)
    (separates : ∀ h j, cap (Function.update h j true) ≠ cap (Function.update h j false))
    (constant : ∀ a ∈ act, ∀ a' ∈ act, cap (hA a) = cap (hA a')) :
    ∀ a ∈ act, ∀ a' ∈ act, hA a = hA a' := by
  classical
  -- the eigenvalue at `h` is `2^e` times the weight of `h`
  have eigen (h : Fin e → Bool) :
      c₀ * walshEigen α β h = 2 ^ e * ∑ a ∈ act.filter (fun a => hA a = h), w a := by
    have h1 := spanTable_walsh α β 0 h
    rw [chi_zero, mul_one] at h1
    rw [← h1, ← walsh_zeroRow_of_sum act hA w h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [hZ, mul_assoc]
  have h2 : (2 : K) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have occurs_iff (h : Fin e → Bool) :
      (∃ a ∈ act, hA a = h) ↔ c₀ * walshEigen α β h ≠ 0 := by
    constructor
    · intro hex
      rw [eigen]
      exact mul_ne_zero h2 (hw h hex)
    · intro hne
      by_contra hno
      push Not at hno
      apply hne
      rw [eigen, Finset.sum_eq_zero, mul_zero]
      intro a ha
      exact absurd (Finset.mem_filter.mp ha).2 (hno a (Finset.mem_filter.mp ha).1)
  intro a ha a' ha'
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, hA a j ≠ hA a' j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let h'' := Function.update (hA a) j (hA a' j)
  have hocc : ∃ a'' ∈ act, hA a'' = h'' := by
    have oa := (occurs_iff _).mp ⟨a, ha, rfl⟩
    have oa' := (occurs_iff _).mp ⟨a', ha', rfl⟩
    rw [occurs_iff]
    refine mul_ne_zero (left_ne_zero_of_mul oa) ((walshEigen_ne_zero_iff α β _).mpr ?_)
    have ea := (walshEigen_ne_zero_iff α β (hA a)).mp (right_ne_zero_of_mul oa)
    have ea' := (walshEigen_ne_zero_iff α β (hA a')).mp (right_ne_zero_of_mul oa')
    intro i
    by_cases hi : i = j
    · subst hi
      simpa [h''] using ea' i
    · simpa [h'', Function.update_of_ne hi] using ea i
  obtain ⟨a'', ha'', heq⟩ := hocc
  have hc := constant a ha a'' ha''
  rw [heq] at hc
  cases hb : hA a j
  · have hb' : hA a' j = true := by
      cases h' : hA a' j
      · exact absurd (hb.trans h'.symm) hj
      · rfl
    apply separates (hA a) j
    have e0 : Function.update (hA a) j false = hA a := Function.update_eq_self_iff.mpr hb.symm
    rw [e0]
    have : Function.update (hA a) j true = h'' := by simp [h'', hb']
    rw [this, ← hc]
  · have hb' : hA a' j = false := by
      cases h' : hA a' j
      · rfl
      · exact absurd (hb.trans h'.symm) hj
    apply separates (hA a) j
    have e0 : Function.update (hA a) j true = hA a := Function.update_eq_self_iff.mpr hb.symm
    rw [e0]
    have : Function.update (hA a) j false = h'' := by simp [h'', hb']
    rw [this, ← hc]

/-- **(Lemma 23.2), the algebra.** If each nonzero profile `f_a` is a multiple of its
character `h_a`, and these characters are common by `common_of_tensor_of_cap`,
then every profile is a multiple of one common character, with zero allowed at
an individual core label. -/
theorem commonCharacter_of_profiles {e : ℕ} {A : Type} (act : Finset A)
    (hA : A → Fin e → Bool) (lam : A → K) (f : A → Word e → K)
    (active : ∀ a ∈ act, ∀ s, f a s = lam a * chi (hA a) s)
    (inactive : ∀ a ∉ act, f a = 0)
    (common : ∀ a ∈ act, ∀ a' ∈ act, hA a = hA a') :
    ∃ (h : Fin e → Bool) (c : A → K), ∀ a s, f a s = c a * chi h s := by
  classical
  by_cases hne : act.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    refine ⟨hA a₀, fun a => if a ∈ act then lam a else 0, fun a s => ?_⟩
    by_cases ha : a ∈ act
    · simp only [ha, ite_true]
      rw [active a ha s, common a ha a₀ ha₀]
    · simp only [ha, ite_false, zero_mul]
      rw [inactive a ha]
      rfl
  · refine ⟨fun _ => false, fun _ => 0, fun a s => ?_⟩
    have ha : a ∉ act := fun ha => hne ⟨a, ha⟩
    rw [inactive a ha, zero_mul]
    rfl

end Field

section Cap

/-- The cap value `∏_j (1 + (-1)^{h_j} r_j)` of Lemma 23.2. -/
def capProduct {e : ℕ} (r : Fin e → ℝ) (h : Fin e → Bool) : ℝ :=
  ∏ j, (1 + (if h j then -r j else r j))

/-- **(Lemma 23.2).** For `0 < r_j < 1` the cap separates neighbouring characters:
flipping one coordinate multiplies it by `(1 - r_j)/(1 + r_j) ≠ 1`. -/
theorem capProduct_separates {e : ℕ} (r : Fin e → ℝ) (pos : ∀ j, 0 < r j)
    (lt : ∀ j, r j < 1) (h : Fin e → Bool) (j : Fin e) :
    capProduct r (Function.update h j true) ≠ capProduct r (Function.update h j false) := by
  classical
  unfold capProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have rest : ∏ i ∈ Finset.univ.erase j,
      (1 + (if Function.update h j true i then -r i else r i)) =
      ∏ i ∈ Finset.univ.erase j,
      (1 + (if Function.update h j false i then -r i else r i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [rest]
  have ppos : 0 < ∏ i ∈ Finset.univ.erase j,
      (1 + (if Function.update h j false i then -r i else r i)) := by
    refine Finset.prod_pos fun i _ => ?_
    split_ifs
    · linarith [lt i]
    · linarith [pos i]
  simp only [Function.update_self]
  intro heq
  have := mul_right_cancel₀ ppos.ne' heq
  simp at this
  linarith [pos j]

end Cap

end SymPlGH.Structure.Characters
