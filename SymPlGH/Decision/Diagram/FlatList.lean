module

public import SymPlGH.Decision.Compile.FMat

/-!
# Flat matrices of maps on colour lists

The literal coordinates of a carrier word of `m` letters of colour set `C` are the lists of `m`
colours, numbered in row-major order (`idx`, `dec`; the first colour is the most significant), the
colours themselves numbered by a given bijection with `Fin (card C)` (`ColNum`).
A map on colour lists `T : List C → List C → ℂ` (output list, input list) has the flat matrix
`flat m n T` of size `q^m × q^n`, `q = card C`. Products, Kronecker products, identities and
adjoints of flat matrices are the corresponding operations on lists (`fmul_flat`, `fkron_flat`,
`fid_flat`, `fadj_flat`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Diagram

open SymPlGH.Decision.Compile Finset

/-- **A numbering of a finite colour set**: the bijection with `Fin (card C)` that orders the
literal coordinates. -/
class ColNum (C : Type) [Fintype C] where
  /-- The numbering. -/
  num : C ≃ Fin (Fintype.card C)

variable {C : Type} [Fintype C] [ColNum C] [Nonempty C]

local notation "q" => Fintype.card C

/-- The row-major number of a colour list. -/
def idx : List C → ℕ
  | [] => 0
  | c :: l => (ColNum.num (C := C) c).val * q ^ l.length + idx l

omit [ColNum C] in
/-- There is at least one colour. -/
theorem card_pos' : 0 < q := Fintype.card_pos

/-- The colour list of length `m` with row-major number `i`. -/
def dec : ℕ → ℕ → List C
  | 0, _ => []
  | m + 1, i => (ColNum.num (C := C)).symm ⟨i / q ^ m % q, Nat.mod_lt _ card_pos'⟩ :: dec m (i % q ^ m)

/-- Decoding a number into a colour list of length `m` gives a list of length `m`. -/
@[simp] theorem length_dec (m i : ℕ) : (dec (C := C) m i).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [dec, ih]

omit [Nonempty C] in
/-- The index of a colour list of length `m` is below `q^m`. -/
theorem idx_lt (l : List C) : idx l < q ^ l.length := by
  induction l with
  | nil => simp [idx]
  | cons c l ih =>
    simp only [idx, List.length_cons, pow_succ']
    have hc := (ColNum.num (C := C) c).isLt
    calc (ColNum.num (C := C) c).val * q ^ l.length + idx l
        < (ColNum.num (C := C) c).val * q ^ l.length + q ^ l.length := by omega
      _ = ((ColNum.num (C := C) c).val + 1) * q ^ l.length := by ring
      _ ≤ q * q ^ l.length := Nat.mul_le_mul_right _ hc

/-- Decoding a number below `q^m` and indexing again gives the number back. -/
theorem idx_dec {m i : ℕ} (hi : i < q ^ m) : idx (dec (C := C) m i) = i := by
  induction m generalizing i with
  | zero => simp [dec, idx] at hi ⊢; omega
  | succ m ih =>
    simp only [dec, idx, Equiv.apply_symm_apply, length_dec]
    rw [ih (Nat.mod_lt _ (pow_pos card_pos' m))]
    have h1 : i / q ^ m < q := by
      rw [pow_succ'] at hi
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    rw [Nat.mod_eq_of_lt h1]
    exact Nat.div_add_mod' i (q ^ m)

/-- Indexing a colour list and decoding at its length gives the list back. -/
theorem dec_idx (l : List C) : dec l.length (idx l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.length_cons, dec, idx]
    have hl := idx_lt l
    have hpos : 0 < q ^ l.length := pow_pos card_pos' _
    have h1 : ((ColNum.num (C := C) c).val * q ^ l.length + idx l) / q ^ l.length =
        (ColNum.num (C := C) c).val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hl, zero_add]
    have h2 : ((ColNum.num (C := C) c).val * q ^ l.length + idx l) % q ^ l.length = idx l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    congr 1
    · apply (ColNum.num (C := C)).injective
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext (by simp only [h1]; exact Nat.mod_eq_of_lt (ColNum.num (C := C) c).isLt)
    · rw [h2, ih]

omit [Nonempty C] in
/-- The index of a concatenation is `idx l₁ · q^|l₂| + idx l₂`. -/
theorem idx_append (l₁ l₂ : List C) : idx (l₁ ++ l₂) = idx l₁ * q ^ l₂.length + idx l₂ := by
  induction l₁ with
  | nil => simp [idx]
  | cons c l ih =>
    simp only [List.cons_append, idx, List.length_append, ih, pow_add]
    ring

/-- Decoding the index of a concatenation splits into decoding the two parts. -/
theorem dec_add {m n i j : ℕ} (hi : i < q ^ m) (hj : j < q ^ n) :
    dec (C := C) (m + n) (i * q ^ n + j) = dec m i ++ dec n j := by
  have h := dec_idx (dec (C := C) m i ++ dec n j)
  rw [idx_append, idx_dec hi, idx_dec hj] at h
  simpa using h

/-- Decoding an index of `m + n` colours splits into decoding its quotient and remainder by `q^n`. -/
theorem dec_split {m n i : ℕ} (hi : i < q ^ (m + n)) :
    dec (C := C) (m + n) i = dec m (i / q ^ n) ++ dec n (i % q ^ n) := by
  have hpos : 0 < q ^ n := pow_pos card_pos' _
  conv_lhs => rw [← Nat.div_add_mod' i (q ^ n)]
  refine dec_add ?_ (Nat.mod_lt _ hpos)
  rw [pow_add, Nat.mul_comm] at hi
  exact Nat.div_lt_of_lt_mul hi

/-- The flat matrix of a map on colour lists, from lists of length `n` to lists of length `m`. -/
def flat (m n : ℕ) (T : List C → List C → ℂ) : FM := fun i j =>
  if i < q ^ m ∧ j < q ^ n then T (dec m i) (dec n j) else 0

/-- The flat matrix of a kernel on colour lists of lengths `m` and `n` is boxed at `q^m × q^n`. -/
theorem boxed_flat (m n : ℕ) (T : List C → List C → ℂ) : Boxed (q ^ m) (q ^ n) (flat m n T) :=
  fun i j h => by simp [flat, h]

/-- The sum over the colour lists of length `k`. -/
def lsum (k : ℕ) (F : List C → ℂ) : ℂ := ∑ j ∈ range (q ^ k), F (dec k j)

/-- The flat product of two flattened kernels is the flattened kernel of their contraction. -/
theorem fmul_flat (m k n : ℕ) (T S : List C → List C → ℂ) :
    fmul (q ^ m) (q ^ k) (q ^ n) (flat m k T) (flat k n S) =
      flat m n fun y x => lsum k fun z => T y z * S z x := by
  funext i j
  simp only [fmul, flat, lsum]
  split_ifs with h
  · refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    simp [h.1, h.2, hl']
  · rfl

/-- The flat Kronecker product of two flattened kernels is the flattened product kernel on
    concatenated lists. -/
theorem fkron_flat (m n m' n' : ℕ) (T S : List C → List C → ℂ) :
    fkron (q ^ m) (q ^ n) (q ^ m') (q ^ n') (flat m n T) (flat m' n' S) =
      flat (m + m') (n + n') fun y x => T (y.take m) (x.take n) * S (y.drop m) (x.drop n) := by
  funext i j
  simp only [fkron, flat]
  rw [← pow_add, ← pow_add]
  by_cases h : i < q ^ (m + m') ∧ j < q ^ (n + n')
  · have h1 : i / q ^ m' < q ^ m :=
      Nat.div_lt_of_lt_mul (by have := h.1; rw [pow_add, Nat.mul_comm] at this; exact this)
    have h2 : j / q ^ n' < q ^ n :=
      Nat.div_lt_of_lt_mul (by have := h.2; rw [pow_add, Nat.mul_comm] at this; exact this)
    have h3 := Nat.mod_lt i (pow_pos (card_pos' (C := C)) m')
    have h4 := Nat.mod_lt j (pow_pos (card_pos' (C := C)) n')
    simp only [h.1, h.2, h1, h2, h3, h4, and_self, ite_true]
    rw [dec_split h.1, dec_split h.2]
    simp only [List.take_left' (length_dec _ _), List.drop_left' (length_dec _ _)]
  · simp only [h, ite_false]

/-- The flat identity on `q^n` is the flattened delta kernel. -/
theorem fid_flat [DecidableEq C] (n : ℕ) :
    fid (q ^ n) = flat (C := C) n n fun y x => if y = x then 1 else 0 := by
  funext i j
  simp only [fid, flat]
  by_cases h : i < q ^ n ∧ j < q ^ n
  · simp only [h.1, h.2, and_self, ite_true, and_true]
    by_cases hij : i = j
    · subst hij; simp
    · have : dec (C := C) n i ≠ dec n j := fun e => hij (by
        rw [← idx_dec h.1, ← idx_dec (C := C) h.2, e])
      simp [hij, this]
  · simp only [h, ite_false]
    by_cases hij : i = j
    · subst hij
      have hi : ¬ i < q ^ n := fun hi => h ⟨hi, hi⟩
      simp [hi]
    · simp [hij]

/-- The flat adjoint of a flattened kernel is the flattened conjugate transposed kernel. -/
theorem fadj_flat (m n : ℕ) (T : List C → List C → ℂ) :
    fadj (q ^ m) (q ^ n) (flat m n T) = flat n m fun y x => star (T x y) := by
  funext i j
  simp only [fadj, flat]
  by_cases h : j < q ^ m ∧ i < q ^ n
  · simp only [h.1, h.2, and_self, ite_true]
  · have h' : ¬ (i < q ^ n ∧ j < q ^ m) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ite_false]

/-- The flat matrix of a kernel at the indices of `y` and `x` is `T y x`. -/
theorem flat_apply_idx {m n : ℕ} (T : List C → List C → ℂ) (y x : List C) (hy : y.length = m)
    (hx : x.length = n) : flat m n T (idx y) (idx x) = T y x := by
  subst hy hx
  simp [flat, idx_lt, dec_idx]

/-- The sum over colour lists of length `0` is the value at the empty list. -/
theorem lsum_zero (F : List C → ℂ) : lsum 0 F = F [] := by simp [lsum, dec]

/-- The sum over colour lists of length `k + 1` sums over the first colour and then over lists of
    length `k`. -/
theorem lsum_succ (k : ℕ) (F : List C → ℂ) :
    lsum (k + 1) F = ∑ c, lsum k fun z => F (c :: z) := by
  simp only [lsum]
  rw [pow_succ', sum_range_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range (q ^ k), F (dec (k + 1) (x * q ^ k + y))),
    ← (ColNum.num (C := C)).sum_comp]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y hy => ?_
  have hy' := mem_range.mp hy
  have hc := (ColNum.num (C := C) c).isLt
  rw [show k + 1 = 1 + k from Nat.add_comm _ _, dec_add (m := 1) (by simp [hc]) hy']
  congr 1
  simp only [dec, pow_zero, Nat.div_one, List.cons_append, List.nil_append]
  congr 1
  apply (ColNum.num (C := C)).injective
  simp [Nat.mod_eq_of_lt hc]

end SymPlGH.Decision.Diagram
