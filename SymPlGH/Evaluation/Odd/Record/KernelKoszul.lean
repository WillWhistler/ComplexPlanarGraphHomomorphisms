module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RefinementSigns

@[expose] public section

attribute [local simp] Function.swap

/-!
# Koszul exponents read in the order of a rank

See Section 23.

For a rank `rk` on positions, `Koszul.kzR (fun a b => rk a < rk b) q l` sums `q x q y` over the pairs of the list `l`
listed against the order of their ranks; for the identity rank it is the Koszul exponent `kz` of the word order. For
two lists with the same elements the sum of their exponents is the same in the order of the word and in the order
of any rank injective on the elements (`kz_add_kz_eq_rank`): the sign of the overlap of two product states covering
one word can be computed in any order of its positions. A list carried by a map that keeps the order of the ranks
keeps its exponent (`kzR_map_of_iff`), and the exponent of a concatenation is that of its parts with their cross
terms (`kzR_append`).

The cross terms of states on the positions `0, …, n - 1` are bilinear forms of their parity functions: `lowForm`
sums `a x b y` over `y < x`, and `lowForm a b + lowForm b a = (Σ a) (Σ b) + Σ a b` (`lowForm_add_swap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelSign

open SymPlGH.Evaluation.Odd.Overlap Koszul
open scoped BigOperators

/-- In `ZMod 2`, `a + a = 0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- In `ZMod 2`, `a * a = a`. -/
theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

/-! ### Exponents in the order of a rank -/

section Rank

variable (q : ℕ → ZMod 2) (rk : ℕ → ℕ)

/-- The cross terms of two lists in the order of a rank. -/
def crossRk (l₁ l₂ : List ℕ) : ZMod 2 :=
  (l₁.map fun x => (l₂.map fun y => if rk y < rk x then q x * q y else 0).sum).sum

/-- The Koszul exponent in the order of a rank of a concatenation is the sum of the exponents of the parts and their
cross term. -/
theorem kzR_append (l₁ l₂ : List ℕ) :
    kzR (fun a b => rk a < rk b) q (l₁ ++ l₂) =
      kzR (fun a b => rk a < rk b) q l₁ + kzR (fun a b => rk a < rk b) q l₂ + crossRk q rk l₁ l₂ := by
  induction l₁ with
  | nil => simp [kzR, crossRk]
  | cons x l ih =>
    simp only [List.cons_append, kzR, List.map_append, List.sum_append, ih, crossRk, List.map_cons, List.sum_cons]
    ring

/-- Two relations ordering the pairs of a list alike give the same exponent. -/
theorem kzR_congr' {r r' : ℕ → ℕ → Prop} [DecidableRel r] [DecidableRel r'] {q q' : ℕ → ZMod 2} {l : List ℕ}
    (hq : ∀ x ∈ l, q x = q' x) (hr : ∀ x ∈ l, ∀ y ∈ l, (r y x ↔ r' y x)) : kzR r q l = kzR r' q' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [kzR]
    rw [ih (fun y hy => hq y (List.mem_cons_of_mem _ hy))
      (fun y hy z hz => hr y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))]
    congr 1
    congr 1
    refine List.map_congr_left fun y hy => ?_
    rw [hq x List.mem_cons_self, hq y (List.mem_cons_of_mem _ hy)]
    by_cases h : r y x
    · simp [h, (hr x List.mem_cons_self y (List.mem_cons_of_mem _ hy)).mp h]
    · simp [h, mt (hr x List.mem_cons_self y (List.mem_cons_of_mem _ hy)).mpr h]

/-- **A list carried by a map keeping the order of the ranks keeps its exponent.** -/
theorem kzR_map_of_iff (f : ℕ → ℕ) (q' : ℕ → ZMod 2) {l : List ℕ} (hq : ∀ x ∈ l, q (f x) = q' x)
    (hr : ∀ x ∈ l, ∀ y ∈ l, (rk (f y) < rk (f x) ↔ y < x)) :
    kzR (fun a b => rk a < rk b) q (l.map f) = kz q' l := by
  have hmap : kzR (fun a b => rk a < rk b) q (l.map f) = kzR (fun a b => rk (f a) < rk (f b)) (q ∘ f) l := by
    clear hq hr
    induction l with
    | nil => rfl
    | cons x l ih => simp [kzR, ih, List.map_map, Function.comp_def]
  rw [hmap, kz_eq_kzR]
  exact kzR_congr' (fun x hx => hq x hx) fun x hx y hy => hr x hx y hy

/-- The cross term of two mapped lists, written as the sum over pairs of the products of the parities taken in rank
order. -/
theorem crossRk_map (f g : ℕ → ℕ) (l₁ l₂ : List ℕ) :
    crossRk q rk (l₁.map f) (l₂.map g) =
      (l₁.map fun x => (l₂.map fun y => if rk (g y) < rk (f x) then q (f x) * q (g y) else 0).sum).sum := by
  simp [crossRk, List.map_map, Function.comp_def]

/-- **The sum of the exponents of two lists with the same elements is the same in the order of the word and in the
order of a rank injective on their elements.** -/
theorem kz_add_kz_eq_rank {l l' : List ℕ} (p : l.Perm l') (hrk : ∀ x ∈ l, ∀ y ∈ l, rk x = rk y → x = y) :
    kz q l + kz q l' = kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l' := by
  have h1 := kzR_add_kzR (· < ·) (fun a b => rk a < rk b) q l
  have h2 := kzR_add_kzR (· < ·) (fun a b => rk a < rk b) q l'
  have h3 := pairSum_perm (fun x y => decide (y < x) ≠ decide (rk y < rk x)) q p fun x hx y hy => by
    rcases eq_or_ne x y with rfl | hxy
    · exact Iff.rfl
    · have hr : rk x ≠ rk y := fun h => hxy (hrk x hx y hy h)
      by_cases a : x < y <;> by_cases b : rk x < rk y
      · simp [a, b, not_lt.mpr a.le, not_lt.mpr b.le]
      · have b' : rk y < rk x := by omega
        simp [a, b, b', not_lt.mpr a.le]
      · have a' : y < x := by omega
        simp [a, b, a', not_lt.mpr b.le]
      · have a' : y < x := by omega
        have b' : rk y < rk x := by omega
        simp [a, b, a', b']
  rw [← kz_eq_kzR] at h1 h2
  have e : kz q l + kz q l' + (kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l') = 0 := by
    rw [show kz q l + kz q l' + (kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l') =
      (kz q l + kzR (fun a b => rk a < rk b) q l) + (kz q l' + kzR (fun a b => rk a < rk b) q l') by ring,
      h1, h2, h3, zmod2_add_self]
  calc kz q l + kz q l'
      = kz q l + kz q l' + ((kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l') +
          (kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l')) := by
        rw [zmod2_add_self, add_zero]
    _ = (kz q l + kz q l' + (kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l')) +
          (kzR (fun a b => rk a < rk b) q l + kzR (fun a b => rk a < rk b) q l') := by ring
    _ = _ := by rw [e, zero_add]

end Rank

/-! ### Sums over lists of positions and the low form -/

section Forms

/-- A sum over a list without repetitions of positions below `n` is a sum over the positions below `n`. -/
theorem list_sum_eq_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < n) (h : ℕ → M) :
    (l.map h).sum = ∑ x ∈ Finset.range n, if x ∈ l then h x else 0 := by
  classical
  rw [← Finset.sum_filter, ← List.sum_toFinset h hnd]
  congr 1
  ext x
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun hx => ⟨hlt x hx, hx⟩, fun hx => hx.2⟩

variable (n : ℕ)

/-- **The low form** of two parity functions on the positions below `n`: `Σ_{y < x} a x b y`. -/
def lowForm (a b : ℕ → ZMod 2) : ZMod 2 :=
  ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, if y < x then a x * b y else 0

/-- The total parity of a parity function on the positions below `n`. -/
def tot (a : ℕ → ZMod 2) : ZMod 2 := ∑ x ∈ Finset.range n, a x

/-- The diagonal form of two parity functions. -/
def dot (a b : ℕ → ZMod 2) : ZMod 2 := ∑ x ∈ Finset.range n, a x * b x

/-- The lower form is additive in its first argument. -/
theorem lowForm_add_left (a a' b : ℕ → ZMod 2) : lowForm n (a + a') b = lowForm n a b + lowForm n a' b := by
  unfold lowForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [add_mul]

/-- The lower form is additive in its second argument. -/
theorem lowForm_add_right (a b b' : ℕ → ZMod 2) : lowForm n a (b + b') = lowForm n a b + lowForm n a b' := by
  unfold lowForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp [mul_add]

/-- The total is additive. -/
theorem tot_add (a b : ℕ → ZMod 2) : tot n (a + b) = tot n a + tot n b := by
  simp [tot, Finset.sum_add_distrib]

/-- The dot form is symmetric. -/
theorem dot_comm (a b : ℕ → ZMod 2) : dot n a b = dot n b a := by
  simp [dot, mul_comm]

/-- **The low form and its transpose** add up to the product of the totals and the diagonal form. -/
theorem lowForm_add_swap (a b : ℕ → ZMod 2) : lowForm n a b + lowForm n b a = tot n a * tot n b + dot n a b := by
  have hswap : lowForm n b a = ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, if x < y then a x * b y else 0 := by
    unfold lowForm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hswap]
  unfold lowForm tot dot
  rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_add_distrib]
  have key : ∀ y, ((if y < x then a x * b y else 0) + if x < y then a x * b y else 0) =
      a x * b y + if y = x then a x * b y else 0 := by
    intro y
    rcases lt_trichotomy y x with h | rfl | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [zmod2_add_self]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [Finset.sum_congr rfl fun y _ => key y, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_range.mp hx]

/-- Parity functions with disjoint supports have diagonal form zero. -/
theorem dot_eq_zero_of_disjoint {a b : ℕ → ZMod 2} (h : ∀ x, a x = 0 ∨ b x = 0) : dot n a b = 0 := by
  unfold dot
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases h x with hx | hx <;> simp [hx]

/-- **The low form of a function supported on positions on one side of a window.** If every position of the support
of `t` lies below every position of the support of `u`, or above all of them, then `lowForm t u` is the total of
`u` times the total of the part of `t` above. -/
theorem lowForm_of_sides {t u : ℕ → ZMod 2} (hi : ℕ → Prop) [DecidablePred hi]
    (hside : ∀ x < n, ∀ y < n, t x ≠ 0 → u y ≠ 0 → (y < x ↔ hi x)) :
    lowForm n t u = tot n (fun x => if hi x then t x else 0) * tot n u := by
  unfold lowForm tot
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  by_cases ht : t x = 0
  · simp [ht]
  by_cases hu : u y = 0
  · simp [hu]
  have := hside x hx' y hy' ht hu
  by_cases h : y < x
  · simp [h, this.mp h]
  · simp [h, mt this.mpr h]

end Forms

end KernelSign

end SymPlGH.Evaluation.Odd.Record
