module

public import SymPlGH.Decision.Bounded.PairShapeB
public import SymPlGH.Decision.Compile.Bal.OrdinaryBranchB
public import SymPlGH.Decision.Compile.Bal.OrdPal.OrdinaryInts

/-!
# The bounds of Theorem 43.9 and their formal counterparts

The closed formulas that bound the certificate of a nonzero moment at an odd degree, for the order `m` of the
power and its period `T`, with `φ` Euler's function:

* `repCount T m = 3 ^ (φ(T) m⁴)`, the representatives (`n_rep`), by Lemma 42.3 for a finite group of invertible
  matrices of order `m²` over the field of the `T`th roots of unity;
* `repLen T m = 5 · 2 ^ n_rep`, the length of the string of a representative (`l_rep`), a given tensor having at
  most five wires;
* `preLen T m = 3 l_rep`, the wires of a prescribed map in its two strings together (`l_pre`);
* `zDim m = 2 m²`, the dimension of the sum of the wire of grade zero and its dual (`n_Z`);
* `exwDim m = 1 + n_Z + n_Z²`, the dimension of the exchangeable wire;
* `remCount = 4` remainders, each of dimension at most `remDim m = m n_Z`;
* `cmpWires = 3`, the exchangeable wires of a standard string of a comparison;
* `oddMomentG p l = 4 (l + 4) + 3 p + 2 l`, the function `G` at `l_pre = p`;
* `rhoBound m = (4 m n_Z)²`, the bound for the square `ϱ` of the sum of the dimensions of the remainders;
* `oddMomentLen p j`, the lengths `len_0 = 6`, `len_(j+1) = 2 (G(len_j) + len_j)`, which step by
  `14 len_j + 32 + 6 p` (`oddMomentLen_succ`).

`oddMomentShapeBound T m β` is the largest of these numbers with the lengths taken at the index `ϱ + β`, the value
of the function of Theorem 43.9 for a height `β` of the tree of Lemma 43.8.

The formal development forms this certificate with a numbering of dimension `k = q!` and a generator of dimension
`p = q · q!` for a bound `q ≥ m`, and with the period read as an exponent `l ≥ φ(T)`. Its numbers are at least the
ones above (`ordTuples_ge`, `ordWordLen_ge`, `pDl_ge`, `pNl_ge`, `pRm_ge`, `pE_ge`, `pRQ_ge`, and their forms at
`ordParams`), except for its length function: `pGl 1 d l = 2 l + 12 + 4 d` grows more slowly in `l` than
`G(l)` (`pGl_lt_oddMomentG`), and its stable index is formed from its larger counts instead.

Without the numbering, that is at `k = 1` and a generator of dimension `p = m ≥ 2`, the formal bounds of the
exchangeable letters and of a remainder are within the paper's (`pDl_le_exwDim`, `pRm_le_remDim`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentBounds

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open SymPlGH.Decision.Bounded SymPlGH.Decision.Compile.Bal

/-! ### The closed formulas -/

/-- The number `n_rep = 3 ^ (φ(T) m⁴)` of representatives, for the period `T` and the order `m` of the power. -/
def repCount (T m : ℕ) : ℕ := 3 ^ (Nat.totient T * m ^ 4)

/-- The longest string of a given tensor, `l_giv = 5`. -/
def givenLen : ℕ := 5

/-- The length `l_rep = 5 · 2 ^ n_rep` of the string of a representative. -/
def repLen (T m : ℕ) : ℕ := givenLen * 2 ^ repCount T m

/-- The number `l_pre = 3 l_rep` of wires of a prescribed map in its two strings together. -/
def preLen (T m : ℕ) : ℕ := 3 * repLen T m

/-- The dimension bound `n_Z = 2 m²` of the sum of the wire of grade zero and its dual. -/
def zDim (m : ℕ) : ℕ := 2 * m ^ 2

/-- The dimension bound `1 + n_Z + n_Z²` of the exchangeable wire `1 ⊕ Z⁺ ⊕ Z⁻Z⁻`. -/
def exwDim (m : ℕ) : ℕ := 1 + zDim m + zDim m ^ 2

/-- The number of remainders: the empty string and the colour wire, each followed or not by one further wire. -/
def remCount : ℕ := 4

/-- The dimension bound `m n_Z` of a remainder. -/
def remDim (m : ℕ) : ℕ := m * zDim m

/-- The number `n_cmp = 3` of exchangeable wires of a standard string of a comparison, for one generating wire. -/
def cmpWires : ℕ := 3

/-- The function `G(l) = 4 (l + n_cmp + 1) + n_cmp l_pre + 2 l` at `n_cmp = 3` and `l_pre = p`. -/
def oddMomentG (p l : ℕ) : ℕ := 4 * (l + cmpWires + 1) + cmpWires * p + 2 * l

/-- The bound `(4 m n_Z)²` of the square `ϱ` of the sum of the dimensions of the four remainders. -/
def rhoBound (m : ℕ) : ℕ := (remCount * remDim m) ^ 2

/-- The lengths `len_0 = 6`, `len_(j+1) = 2 (G(len_j) + len_j)` at `l_pre = p`. -/
def oddMomentLen (p : ℕ) : ℕ → ℕ := sharpSeq (oddMomentG p)

/-- **The function of Theorem 43.9** at a height `β` of the tree of Lemma 43.8: the largest of the number of
representatives, the length of their strings, the dimension of the exchangeable wire, the number and the dimension
of the remainders, `ϱ`, the lengths of the listed maps and further tensors `len_(ϱ+β)`, and `n_cmp`. -/
def oddMomentShapeBound (T m β : ℕ) : ℕ :=
  max (repCount T m) (max (repLen T m) (max (exwDim m) (max remCount (max (remDim m)
    (max (rhoBound m) (max (oddMomentLen (preLen T m) (rhoBound m + β)) cmpWires))))))

/-! ### Facts about them -/

theorem oddMomentG_mono (p : ℕ) : Monotone (oddMomentG p) := fun a b h => by
  unfold oddMomentG; omega

theorem le_oddMomentG (p l : ℕ) : l ≤ oddMomentG p l := by
  unfold oddMomentG; omega

theorem oddMomentG_eq (p l : ℕ) : oddMomentG p l = 6 * l + 16 + 3 * p := by
  unfold oddMomentG cmpWires; omega

theorem oddMomentLen_zero (p : ℕ) : oddMomentLen p 0 = 6 := rfl

/-- The recursion of the lengths. -/
theorem oddMomentLen_succ' (p j : ℕ) :
    oddMomentLen p (j + 1) = 2 * (oddMomentG p (oddMomentLen p j) + oddMomentLen p j) := rfl

/-- **The lengths step by `len_(j+1) = 14 len_j + 32 + 6 l_pre`.** -/
theorem oddMomentLen_succ (p j : ℕ) : oddMomentLen p (j + 1) = 14 * oddMomentLen p j + 32 + 6 * p := by
  rw [oddMomentLen_succ', oddMomentG_eq]; ring

/-- The lengths at `l_pre = 9` begin `6, 170, 2466, 34610`. -/
theorem oddMomentLen_nine : oddMomentLen 9 1 = 170 ∧ oddMomentLen 9 2 = 2466 ∧ oddMomentLen 9 3 = 34610 := by
  simp only [oddMomentLen_succ, oddMomentLen_zero]; decide

theorem oddMomentLen_mono (p : ℕ) : Monotone (oddMomentLen p) :=
  mseq_mono _ (fun l => by unfold oddMomentG; omega) 6

theorem oddMomentLen_mono_left {p p' : ℕ} (h : p ≤ p') (j : ℕ) : oddMomentLen p j ≤ oddMomentLen p' j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [oddMomentLen_succ, oddMomentLen_succ]; omega

theorem repLen_eq (T m : ℕ) : repLen T m = 5 * 2 ^ repCount T m := rfl

theorem preLen_eq (T m : ℕ) : preLen T m = 15 * 2 ^ repCount T m := by
  unfold preLen repLen givenLen; ring

/-- A coefficient maps a representative to a vector obtained from two representatives, so its two strings have at
most `l_rep + 2 l_rep ≤ l_pre` wires together. -/
theorem repLen_add_two_mul_le_preLen (T m : ℕ) : repLen T m + 2 * repLen T m ≤ preLen T m := by
  unfold preLen; omega

/-- The dimensions `1`, `m`, `z` and `m z` of the four remainders are at most `m n_Z`, for `1 ≤ m` and a dimension
`z ≤ n_Z` of the further wire. -/
theorem remainder_dims_le {m z : ℕ} (hm : 1 ≤ m) (hz : z ≤ zDim m) :
    1 ≤ remDim m ∧ m ≤ remDim m ∧ z ≤ remDim m ∧ m * z ≤ remDim m := by
  have h1 : 1 ≤ zDim m := by unfold zDim; nlinarith
  refine ⟨?_, ?_, ?_, Nat.mul_le_mul_left m hz⟩ <;> unfold remDim
  · nlinarith
  · nlinarith
  · nlinarith

/-- The square of the sum of four dimensions, each at most `m n_Z`, is at most `ϱ`'s bound. -/
theorem sq_sum_le_rhoBound {m : ℕ} (r : Fin 4 → ℕ) (hr : ∀ i, r i ≤ remDim m) :
    (∑ i, r i) ^ 2 ≤ rhoBound m := by
  unfold rhoBound remCount
  have : ∑ i, r i ≤ 4 * remDim m := by
    calc ∑ i, r i ≤ ∑ _i : Fin 4, remDim m := Finset.sum_le_sum fun i _ => hr i
      _ = 4 * remDim m := by simp
  exact Nat.pow_le_pow_left this 2

/-- The exchangeable wire `1 ⊕ Z⁺ ⊕ Z⁻Z⁻` with `Z⁺`, `Z⁻` of dimension at most `n_Z`. -/
theorem exw_le {m a b : ℕ} (ha : a ≤ zDim m) (hb : b ≤ zDim m) : 1 + a + b * b ≤ exwDim m := by
  unfold exwDim
  have := Nat.mul_le_mul hb hb
  nlinarith

theorem le_oddMomentShapeBound (T m β : ℕ) :
    repCount T m ≤ oddMomentShapeBound T m β ∧ repLen T m ≤ oddMomentShapeBound T m β ∧
      exwDim m ≤ oddMomentShapeBound T m β ∧ remCount ≤ oddMomentShapeBound T m β ∧
      remDim m ≤ oddMomentShapeBound T m β ∧ rhoBound m ≤ oddMomentShapeBound T m β ∧
      oddMomentLen (preLen T m) (rhoBound m + β) ≤ oddMomentShapeBound T m β ∧
      cmpWires ≤ oddMomentShapeBound T m β := by
  unfold oddMomentShapeBound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [le_max_iff, le_refl, true_or, or_true]

theorem oddMomentShapeBound_mono {T m β β' : ℕ} (h : β ≤ β') :
    oddMomentShapeBound T m β ≤ oddMomentShapeBound T m β' := by
  unfold oddMomentShapeBound
  have := oddMomentLen_mono (preLen T m) (show rhoBound m + β ≤ rhoBound m + β' by omega)
  omega

/-! ### The formal numbers are at least these -/

/-- The formal tuple bound `3 ^ (l q⁴)` is at least `n_rep` for `φ(T) ≤ l` and `m ≤ q`. -/
theorem ordTuples_ge {T m l q : ℕ} (hT : Nat.totient T ≤ l) (hm : m ≤ q) : repCount T m ≤ ordTuples l q := by
  unfold repCount ordTuples
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hT (Nat.pow_le_pow_left hm 4))

/-- The formal word length `3 · 2 ^ N · w` is at least `l_pre` for `φ(T) ≤ l`, `m ≤ q` and `5 ≤ w`. -/
theorem ordWordLen_ge {T m l q w : ℕ} (hT : Nat.totient T ≤ l) (hm : m ≤ q) (hw : 5 ≤ w) :
    preLen T m ≤ ordWordLen l q w := by
  unfold preLen repLen givenLen ordWordLen
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (ordTuples_ge hT hm)
  have := Nat.mul_le_mul hw this
  nlinarith

/-- The formal word length parameter of a code is at least `5`. -/
theorem five_le_ordWAt (c : SymPlGH.Decision.Run.SheetCode) : 5 ≤ OrdPal.ordWAt pf c := by
  unfold OrdPal.ordWAt
  have := Nat.one_le_two_pow (n := OrdPal.ordLeafDAt pf c)
  have := Nat.one_le_pow 8 (OrdPal.qOfAt pf c + 1) (by omega)
  omega

/-- The formal bound `2 (p² + 1)²` of the two exchangeable letters is at least `1 + n_Z + n_Z²` when
`2 m² ≤ p² + 1`. -/
theorem pDl_ge {m p : ℕ} (h : 2 * m ^ 2 ≤ p * p + 1) : exwDim m ≤ pDl 1 p := by
  unfold exwDim zDim pDl
  set s := p * p + 1
  have h2 : (2 * m ^ 2) * (2 * m ^ 2) ≤ s * s := Nat.mul_le_mul h h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : 1 ≤ s := by omega
    have : 1 ≤ s * s := Nat.one_le_iff_ne_zero.2 (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    omega
  · have : 2 * m ^ 2 + 1 ≤ 4 * m ^ 4 := by
      have : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
      nlinarith
    nlinarith

/-- The formal letter count `2 + 2²` is at least the four remainders. -/
theorem pNl_ge : remCount ≤ pNl 1 := by decide

/-- The formal remainder bound is at least `m n_Z` when `m ≤ p`, `2 m² ≤ p² + 1` and `1 ≤ k`. -/
theorem pRm_ge {m p k : ℕ} (hm : m ≤ p) (h : 2 * m ^ 2 ≤ p * p + 1) (hk : 1 ≤ k) : remDim m ≤ pRm 1 p k := by
  unfold remDim zDim pRm
  have h1 : p * p + 1 ≤ max k (1 * (p * p + 1)) := by simp
  have h2 : (p + 1) ^ 1 * 1 ≤ (p + 1) ^ 1 * k := Nat.mul_le_mul_left _ hk
  calc m * (2 * m ^ 2) = (2 * m ^ 2) * m := by ring
    _ ≤ (p * p + 1) * ((p + 1) ^ 1 * 1) := Nat.mul_le_mul h (by simp; omega)
    _ ≤ max k (1 * (p * p + 1)) * ((p + 1) ^ 1 * k) := Nat.mul_le_mul h1 h2

/-- The formal comparison words `2 · 1 + 2` are at least `n_cmp = 3`. -/
theorem pE_ge : cmpWires ≤ SymPlGH.Decision.Bounded.pE 1 := by decide

/-- The formal bound of the total dimension of the endomorphism spaces is at least `(4 m n_Z)²` when
`m n_Z ≤ pRm`. -/
theorem pRQ_ge {m p k : ℕ} (h : remDim m ≤ pRm 1 p k) : rhoBound m ≤ pRQ 1 p k := by
  unfold rhoBound remCount pRQ pNb pNl
  set r := pRm 1 p k
  set x := remDim m
  have hx : x * x ≤ r * r := Nat.mul_le_mul h h
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · rw [h0]; simp
  · have h1 : x * x ≤ (x * x) ^ 2 := by nlinarith
    have h2 : (x * x) ^ 2 ≤ (r * r) ^ 2 := Nat.pow_le_pow_left hx 2
    have h3 : (4 * x) ^ 2 = 16 * (x * x) := by ring
    have h4 : (2 + 2 ^ (1 + 1)) * (2 + 2 ^ (1 + 1)) * (r * r) ^ 2 = 36 * (r * r) ^ 2 := by norm_num
    rw [h3, h4]
    omega

/-- **The formal length function grows more slowly**: `pGl 1 d l < G(l)` at `l_pre = p` as soon as
`4 d < 4 l + 4 + 3 p`; in particular at every `l ≥ d`. -/
theorem pGl_lt_oddMomentG {p d l : ℕ} (h : 4 * d < 4 * l + 4 + 3 * p) : pGl 1 d l < oddMomentG p l := by
  unfold pGl SymPlGH.Decision.Bounded.pE oddMomentG cmpWires; omega

/-! ### At the formal integers of the ordinary branch -/

theorem two_mul_sq_le_ordDimP {m q : ℕ} (hm : m ≤ q) : 2 * m ^ 2 ≤ ordDimP q * ordDimP q + 1 := by
  unfold ordDimP ordDimK ordLenB
  rcases Nat.lt_or_ge q 2 with hq | hq
  · interval_cases q <;> interval_cases m <;> simp
  · have hf : q ≤ q.factorial := Nat.self_le_factorial q
    have hmx : max 1 q = q := max_eq_right (by omega)
    rw [hmx]
    have h1 : q * q ≤ q.factorial * q := Nat.mul_le_mul_right q hf
    have h2 : (q * q) * (q * q) ≤ (q.factorial * q) * (q.factorial * q) := Nat.mul_le_mul h1 h1
    have h3 : m * m ≤ q * q := Nat.mul_le_mul hm hm
    have hq2 : 4 ≤ q * q := by nlinarith
    have h4 : 2 * (q * q) ≤ (q * q) * (q * q) := by nlinarith
    nlinarith

theorem le_ordDimP {m q : ℕ} (hm : m ≤ q) : m ≤ ordDimP q := by
  unfold ordDimP ordDimK ordLenB
  calc m ≤ q := hm
    _ ≤ max 1 q := le_max_right _ _
    _ ≤ q.factorial * max 1 q := Nat.le_mul_of_pos_left _ (Nat.factorial_pos q)

/-- **The formal numbers of the ordinary branch dominate the bounds of Theorem 43.9**: at the integers
`ordParams x` with `x = (l, q, w, …)`, for a period `T` with `φ(T) ≤ l`, an order `m ≤ q` of the power and
`5 ≤ w`, the tuple bound, the word length, the letter dimension, the letter count, the remainder bound, the
comparison words and the bound of the endomorphism spaces are at least `n_rep`, `l_pre`, `1 + n_Z + n_Z²`, `4`,
`m n_Z`, `3` and `(4 m n_Z)²`. -/
theorem ordParams_ge {T m : ℕ} (x : OrdInts) (hT : Nat.totient T ≤ x.1) (hm : m ≤ x.2.1) (hw : 5 ≤ x.2.2.1) :
    repCount T m ≤ ordTuples x.1 x.2.1 ∧ preLen T m ≤ (ordParams x).2.2.2.1 ∧
      exwDim m ≤ pDl (ordParams x).1 (ordParams x).2.1 ∧ remCount ≤ pNl (ordParams x).1 ∧
      remDim m ≤ pRm (ordParams x).1 (ordParams x).2.1 (ordParams x).2.2.1 ∧
      cmpWires ≤ SymPlGH.Decision.Bounded.pE (ordParams x).1 ∧
      rhoBound m ≤ pRQ (ordParams x).1 (ordParams x).2.1 (ordParams x).2.2.1 := by
  have hsq := two_mul_sq_le_ordDimP hm
  have hk : 1 ≤ ordDimK x.2.1 := Nat.factorial_pos _
  have hr := pRm_ge (le_ordDimP hm) hsq hk
  exact ⟨ordTuples_ge hT hm, ordWordLen_ge hT hm hw, pDl_ge hsq, pNl_ge, hr, pE_ge, pRQ_ge hr⟩

/-! ### Without a numbering -/

/-- **Without a numbering the formal letter bound is within the paper's**: for `m ≥ 2`, the bound `2 (m² + 1)²` of
the two exchangeable letters at a generator of dimension `p = m` is at most `1 + n_Z + n_Z²`. -/
theorem pDl_le_exwDim {m : ℕ} (hm : 2 ≤ m) : pDl 1 m ≤ exwDim m := by
  unfold pDl exwDim zDim
  have h4 : 4 ≤ m ^ 2 := by nlinarith
  have : m * m = m ^ 2 := by ring
  rw [this]
  nlinarith

/-- **Without a numbering the formal remainder bound is within the paper's**: for `m ≥ 2`, the bound
`max 1 (m² + 1) · (m + 1)` of a remainder at `p = m` and `k = 1` is at most `m n_Z = 2 m³`. -/
theorem pRm_le_remDim {m : ℕ} (hm : 2 ≤ m) : pRm 1 m 1 ≤ remDim m := by
  unfold pRm remDim zDim
  have h1 : max 1 (1 * (m * m + 1)) = m * m + 1 := by rw [one_mul]; exact max_eq_right (by omega)
  rw [h1]
  have : m ^ 2 = m * m := by ring
  rw [this, pow_one, mul_one]
  have h2 : 2 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right _ hm
  have h3 : 2 * m ≤ m * m := Nat.mul_le_mul_right _ hm
  nlinarith

end SymPlGH.Paper.OddMomentBounds
