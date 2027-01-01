module

public import SymPlGH.Paper.LoopGenerators.ExponentsLeft

/-!
# Lemma 44.8 with the printed bounds

Let a graph of jumps have at most `k = n_num` vertices and a set of relations of length at most `c = ℓ_cut ≥ 1` that
contains (G1) to (G3), and let `μ` be a loop of length `L` at the base vertex.

* (a) The exponent of `ct(μ)` at a finite factor is less than `c^(k²)`, and its exponent at an infinite factor has
  absolute value at most `n_nrm L`.
* (b) The reduced grade word of the element of `μ` in the loop group has at most `k² (n_nrm L + c^(k²))` letters.

`LoopGraph.exponents_of_loop_printed` states the lemma with `n_nrm = nnrm k c`; `LoopGraph.exponents_of_loop_printed'`
with `n_nrm` written as `normBound k c`, the number with which the lengths of Step 4 of the proof of Theorem 44.4 are
formed. The proof is that of the print: at most `k²` factors (`Cut.length_normStr_le_split`), each contributing at
most `n_nrm L` letters at an infinite factor and fewer than `c^(k²)` at a finite one.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open SymPlGH.Decision.Spaces.Graded

namespace Cut

/-- **The length of the normal string, with separate bounds at the infinite and at the finite factors**: at most
`B` letters at an infinite factor whose coordinate has absolute value at most `B`, and fewer than `fb` at a finite
factor of order at most `fb`. -/
theorem length_normStr_le_split {Φ : Factors} (c : Fin Φ.n → ℤ) {B fb : ℕ}
    (hc : ∀ i, Φ.ord i = 0 → |c i| ≤ (B : ℤ)) (hfb : ∀ i, Φ.ord i ≤ fb) :
    (normStr Φ c).length ≤ Φ.n * (B + fb) := by
  unfold normStr
  rw [List.length_flatMap, ← Fin.sum_univ_def]
  calc ∑ i, (if Φ.ord i = 0 then
          (if 0 ≤ c i then List.replicate (c i).toNat (i, true) else List.replicate (-c i).toNat (i, false))
        else List.replicate (c i % (Φ.ord i : ℤ)).toNat (i, true)).length
      ≤ ∑ _i : Fin Φ.n, (B + fb) := Finset.sum_le_sum fun i _ => by
        have h2 := hfb i
        split_ifs with h0 hci
        · have h1 := hc i h0
          simp only [List.length_replicate]
          have : (c i).toNat ≤ B := by
            have := abs_of_nonneg hci; omega
          omega
        · have h1 := hc i h0
          simp only [List.length_replicate]
          have : (-c i).toNat ≤ B := by
            have := abs_of_neg (lt_of_not_ge hci); omega
          omega
        · simp only [List.length_replicate]
          have hpos : (0 : ℤ) < Φ.ord i := by exact_mod_cast Nat.pos_of_ne_zero h0
          have h3 := Int.emod_lt_of_pos (c i) hpos
          have h4 := Int.emod_nonneg (c i) hpos.ne'
          have : (c i % (Φ.ord i : ℤ)).toNat ≤ fb := by omega
          omega
    _ = Φ.n * (B + fb) := by simp

end Cut

namespace LoopGraph

variable {g : LoopGraph}

/-- **Lemma 44.8 (the exponents of a loop)**, with the printed bounds. Let a graph of jumps have at most `k`
vertices and a set of relations of length at most `c ≥ 1` that contains (G1) to (G3), and let `b` be the base vertex.
The loop group at `b` is the product of cyclic factors of orders `fac` (`0` for an infinite factor, none of order
`1`, at most `k²` of them, a finite one of order at most `c^(k²)`), with generating loops `gens` and exponents
`ε = normal`: the exponents are additive modulo the orders, characterize the element of a loop, and a loop whose
exponents vanish modulo the orders is brought to the empty word by at most `der(L)` steps. For a loop `μ` of length
`L` at `b`:
(a) the exponent at a finite factor, taken in `[0, t)` for the order `t`, is less than `c^(k²)`, and the exponent at
  an infinite factor has absolute value at most `n_nrm L`;
(b) the reduced grade word of the element of `μ` in the loop group (which depends only on that element) has at
  most `k² (n_nrm L + c^(k²))` letters. -/
theorem exponents_of_loop_printed (hc : g.Checks) (b : Fin g.nv) {k c : ℕ} (hk : g.nv ≤ k) (h1c : 1 ≤ c)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ c) :
    ∃ (fac : List ℕ) (hne : ∀ f ∈ fac, f ≠ 1) (gens : List (List g.Letter))
      (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ c ^ (k ^ 2)) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ Cut.arrowBound k c) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ der k c w.length, g.StepIn b b M w []) ∧
      -- (a)
      (∀ w, g.Path b b w → ∀ i, fac.get i ≠ 0 →
        0 ≤ normal w i % (fac.get i : ℤ) ∧ normal w i % (fac.get i : ℤ) < (c ^ (k ^ 2) : ℕ)) ∧
      (∀ w, g.Path b b w → ∀ i, fac.get i = 0 → |normal w i| ≤ (nnrm k c : ℤ) * w.length) ∧
      -- (b)
      (∀ w w', g.Path b b w → g.Path b b w' → (∃ N, g.StepIn b b N (w ++ g.inv w') []) →
        Cut.normStr (loopΦ fac hne) (normal w) = Cut.normStr (loopΦ fac hne) (normal w')) ∧
      (∀ w, g.Path b b w →
        (Cut.normStr (loopΦ fac hne) (normal w)).length ≤ k ^ 2 * (nnrm k c * w.length + c ^ (k ^ 2))) := by
  obtain ⟨fac, hne, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, ha1, ha2, -, hb1, -⟩ :=
    exponents_of_loop_left_core hc b hk h1c hℓ
  have hk1 : 1 ≤ k := by have := b.isLt; omega
  have hX := nnrm_ineq' hk1 h1c
  have hXZ : (((k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * c : ℕ) : ℤ) ≤ (nnrm k c : ℤ) := by exact_mod_cast hX
  have ha : ∀ w, g.Path b b w → ∀ i, fac.get i = 0 → |normal w i| ≤ (nnrm k c : ℤ) * w.length :=
    fun w hw i hi => (ha2 w hw i hi).trans (mul_le_mul_of_nonneg_right hXZ (by positivity))
  refine ⟨fac, hne, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, ha1, ha, hb1, fun w hw => ?_⟩
  have hl := Cut.length_normStr_le_split (Φ := loopΦ fac hne) (normal w) (B := nnrm k c * w.length)
    (fb := c ^ (k ^ 2)) (fun i hi => by push_cast; exact ha w hw i hi) (fun i => h2 _ (List.get_mem fac i))
  exact hl.trans (Nat.mul_le_mul_right _ h1)

/-- **Lemma 44.8 (the exponents of a loop).** The printed statement: `exponents_of_loop_printed`. -/
alias exponents_of_loop_left := exponents_of_loop_printed

/-- **Lemma 44.8 (the exponents of a loop)**, with the printed bounds and `n_nrm` written as `normBound k c`, the
number with which the lengths `l_gw` and `n_der` of Step 4 of the proof of Theorem 44.4 are formed. -/
theorem exponents_of_loop_printed' (hc : g.Checks) (b : Fin g.nv) {k c : ℕ} (hk : g.nv ≤ k) (h1c : 1 ≤ c)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ c) :
    ∃ (fac : List ℕ) (hne : ∀ f ∈ fac, f ≠ 1) (gens : List (List g.Letter))
      (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ c ^ (k ^ 2)) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ Cut.arrowBound k c) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ der k c w.length, g.StepIn b b M w []) ∧
      -- (a)
      (∀ w, g.Path b b w → ∀ i, fac.get i ≠ 0 →
        0 ≤ normal w i % (fac.get i : ℤ) ∧ normal w i % (fac.get i : ℤ) < (c ^ (k ^ 2) : ℕ)) ∧
      (∀ w, g.Path b b w → ∀ i, fac.get i = 0 → |normal w i| ≤ (normBound k c : ℤ) * w.length) ∧
      -- (b)
      (∀ w w', g.Path b b w → g.Path b b w' → (∃ N, g.StepIn b b N (w ++ g.inv w') []) →
        Cut.normStr (loopΦ fac hne) (normal w) = Cut.normStr (loopΦ fac hne) (normal w')) ∧
      (∀ w, g.Path b b w →
        (Cut.normStr (loopΦ fac hne) (normal w)).length ≤ k ^ 2 * (normBound k c * w.length + c ^ (k ^ 2))) := by
  rw [normBound_eq_nnrm h1c]
  exact exponents_of_loop_printed hc b hk h1c hℓ

end LoopGraph

end SymPlGH.Decision.Loops
