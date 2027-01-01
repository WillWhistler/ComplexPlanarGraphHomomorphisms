module

public import SymPlGH.Paper.LoopGenerators.LoopGroupLengths
public import SymPlGH.Paper.LoopGenerators.PaperLengths
public import SymPlGH.Decision.Loops.Cut.GradedRules

/-!
# Section 44.6: the exponents of a loop, and the numbers `l_gw` and `n_der` of Step 4

With `k = n_num`, the cutoff `c = ℓ_cut ≥ 1` and `a = k²`:

* `nnrm`: the function `n_nrm = c^a + (a c^a)^a a (c^a + a² c^(a+1))`, the library's `normBound` (`normBound_eq_nnrm`);
* `lgw`: `l_gw = a (n_nrm (2k + 2) + c^a)`, the library's `inStrLen` (`inStrLen_eq_lgw`);
* `nder`: `n_der = der(max {2 l_ord l_grw, 2k + 1 + l_gw l_grw})`, the library's `derLen` at `inStrLen`
  (`derLen_eq_nder`);
* `exponents_of_loop`: Lemma 44.8, for the cyclic factors of the loop group, their generating loops and the
  exponents of Step 4 of the proof of Theorem 44.4. The reduced grade word of the element of a loop with exponent
  vector `ε` is `normStr`: `|ε_j|` letters at an infinite factor, `ε_j mod t` at a finite factor of order `t`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open SymPlGH.Decision.Spaces.Graded

/-- `n_nrm = c^a + (a c^a)^a a (c^a + a² c^(a+1))` with `a = k²`. -/
def nnrm (k c : ℕ) : ℕ :=
  c ^ (k ^ 2) + (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) * k ^ 2 * (c ^ (k ^ 2) + (k ^ 2) ^ 2 * c ^ (k ^ 2 + 1))

/-- `l_gw = a (n_nrm (2k + 2) + c^a)` with `a = k²`: the length of the reduced grade word of a carried wire. -/
def lgw (k c : ℕ) : ℕ := k ^ 2 * (nnrm k c * (2 * k + 2) + c ^ (k ^ 2))

/-- `n_der = der(max {2 l_ord l_grw, 2k + 1 + l_gw l_grw})`: the length of a derivation in Step 4. -/
def nder (k c : ℕ) : ℕ :=
  der k c (max (2 * Cut.ordLen k c * Cut.gradeWireLen k c) (2 * k + 1 + lgw k c * Cut.gradeWireLen k c))

theorem normBound_eq_nnrm {k c : ℕ} (hc : 1 ≤ c) : LoopGraph.normBound k c = nnrm k c := by
  unfold LoopGraph.normBound cfB nnrm
  rw [max_eq_left hc]
  have hm : max 1 (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) = (k ^ 2 * c ^ (k ^ 2)) ^ (k ^ 2) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : 1 ≤ k ^ 2 * c ^ (k ^ 2) :=
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by positivity))
      rw [max_eq_right this]
  rw [hm, pow_succ]
  ring

theorem inStrLen_eq_lgw {k c : ℕ} (hc : 1 ≤ c) : Cut.inStrLen k c = lgw k c := by
  unfold Cut.inStrLen lgw LoopGraph.facBound
  rw [normBound_eq_nnrm hc, max_eq_left hc]

/-- **`n_der` is the library's closed formula `derLen` at `l_gw = inStrLen`.** -/
theorem derLen_eq_nder {k c : ℕ} (hc : 1 ≤ c) : Cut.derLen k c (Cut.inStrLen k c) = nder k c := by
  unfold Cut.derLen nder
  rw [Nbound_eq_der hc, inStrLen_eq_lgw hc]

namespace LoopGraph

variable {g : LoopGraph}

/-- **Lemma 44.8 (the exponents of a loop).** Let a graph of jumps have at most `k` vertices and a set of
relations of length at most `c ≥ 1` that contains (G1) to (G3), and let `b` be the base vertex. The loop group at
`b` is the product of cyclic factors of orders `fac` (`0` for an infinite factor, none of order `1`, at most
`a = k²` of them, a finite one of order at most `c^a`), with generating loops `gens` and exponents `ε = normal`:
the exponents are additive modulo the orders, characterize the element of a loop, and a loop whose exponents
vanish modulo the orders is brought to the empty word by at most `der(L)` steps. For a loop `μ` of length `L`
at `b`:
(a) the exponent at a finite factor, taken in `[0, t)` for the order `t`, is less than `c^a`, and the exponent at
  an infinite factor has absolute value at most `n_nrm (L + 1)`;
(b) the reduced grade word of the element of `μ` in the loop group (which depends only on that element) has at
  most `a (n_nrm (L + 1) + c^a)` letters. -/
theorem exponents_of_loop (hc : g.Checks) (b : Fin g.nv) {k c : ℕ} (hk : g.nv ≤ k) (h1c : 1 ≤ c)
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
      (∀ w, g.Path b b w → ∀ i, fac.get i = 0 → |normal w i| ≤ (nnrm k c : ℤ) * (w.length + 1)) ∧
      -- (b)
      (∀ w w', g.Path b b w → g.Path b b w' → (∃ N, g.StepIn b b N (w ++ g.inv w') []) →
        Cut.normStr (loopΦ fac hne) (normal w) = Cut.normStr (loopΦ fac hne) (normal w')) ∧
      (∀ w, g.Path b b w →
        (Cut.normStr (loopΦ fac hne) (normal w)).length ≤ k ^ 2 * (nnrm k c * (w.length + 1) + c ^ (k ^ 2))) := by
  obtain ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    Cut.exists_loopFactors_paper hc b hk h1c hℓ
  have hN : LoopGraph.normBound k c = nnrm k c := normBound_eq_nnrm h1c
  refine ⟨fac, h9, gens, normal, h1, h2, h3, h4, h5, h6, h7, fun w hw h0 => ?_, fun w _ i hi => ?_,
    fun w _ i _ => ?_, fun w w' hw hw' hd => ?_, fun w _ => ?_⟩
  · obtain ⟨M, hM, hs⟩ := h8 w hw h0
    exact ⟨M, (Nbound_eq_der h1c w.length) ▸ hM, hs⟩
  · have hpos : (0 : ℤ) < (fac.get i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hle : fac.get i ≤ c ^ (k ^ 2) := h2 _ (List.get_mem fac i)
    refine ⟨Int.emod_nonneg _ hpos.ne', ?_⟩
    have := Int.emod_lt_of_pos (normal w i) hpos
    have hle' : (fac.get i : ℤ) ≤ ((c ^ (k ^ 2) : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  · rw [← hN]; exact h10 w i
  · have hm := (h7 w w' hw hw').2 hd
    unfold Cut.normStr
    congr 1
    funext i
    have hi := hm i
    by_cases h0 : fac.get i = 0
    · have : normal w i = normal w' i := by
        rw [h0] at hi
        simp only [Nat.cast_zero, Int.emod_zero] at hi
        omega
      rw [this]
    · have e : normal w i % (fac.get i : ℤ) = normal w' i % (fac.get i : ℤ) :=
        (Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero hi)).symm
      have h0' : ¬ (loopΦ fac h9).ord i = 0 := h0
      simp only [h0', ite_false]
      rw [e]
  · have hl := Cut.length_normStr_le (Φ := loopΦ fac h9) (normal w)
      (B := nnrm k c * (w.length + 1)) (fb := c ^ (k ^ 2)) (fun i => by
        have := h10 w i; rw [hN] at this; push_cast; exact this) (fun i => h2 _ (List.get_mem fac i))
    exact hl.trans (Nat.mul_le_mul_right _ h1)

end LoopGraph

end SymPlGH.Decision.Loops
