module

public import SymPlGH.Paper.LoopGenerators.ShortLoops
public import SymPlGH.Decision.Loops.Cut.RulePaths
public import SymPlGH.Decision.Loops.Cut.OddArith

/-!
# The lengths of Step 4 and Step 5 of the proof of Theorem 44.4

The closed formulas that bound the certificate of a weight at an odd degree, with `k = n_num` the number of
components, `c` the cutoff, `q = n'` the order of the replica and `p = l_pre`:

* `arrowBound k c = 2k (k² + k² c)`, the arrows of a generating loop (`n_arr`);
* `gradeWireLen k c = n_arr + (n_arr + 1) k`, the length of a grade wire (`l_grw`);
* `conjLen k c q = 2 l_grw + 2q + 3`, the plain wires of the conjugate of a plain wire (`l_cj`);
* `ordLen k c = max 2 (c ^ k²)`, the grade wires on one side of a step of the reduction (`l_ord`);
* `relLen k c nder lgw = 1 + max (2 l_ord) l_gw · l_grw + 2k + 1 + n_der (c + 2k)`, the plain wires of a relation
  or a carried wire (`l_rel`), for a bound `nder` on the length of a derivation and a bound `lgw` on the reduced grade
  word of a carried wire;
* `fixLen k c q p nder lgw`, the plain wires of a membership without further tensors (`l_fix`), with the number
  `redB S = S (S² + 1) + S²` of steps of a complete reduction of a word of `S` letters.

`derLen k c lgw` is the closed formula for `n_der`: `Nbound` at the longest label that has to be derived, the path
`u v^∨` of a step of the reduction or the label `c v_c⁻¹` of a carried wire; with `lgw = inStrLen k c`, the bound on
the reduced grade word of a carried wire, this makes `relLen` and `fixLen` closed formulas in `k`, `c`, `q` and `p`
(`relLenClosed`, `fixLenClosed`).

Proved here:
* `exists_loopFactors_paper`: the loop group has at most `k²` cyclic factors, each finite one of order at most
  `c ^ k²`, each with a generating loop of at most `n_arr` arrows;
* `length_lhs_le_ordLen`, `length_rhs_le_ordLen`: each side of a step of the reduction of grade words has at most
  `l_ord` letters;
* `membership_le_fixLen`: the five lengths of the memberships of Table 44.lengths that do not depend on the lengths
  of the listed maps (the cups and the wires `N(A)`, an overlap, the range of an inclusion of a carried wire, a map of
  an answer) are at most `l_fix`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

/-- The number `n_arr = 2k (k² + k² c)` of arrows of a generating loop. -/
def arrowBound (k c : ℕ) : ℕ := 2 * k * (k ^ 2 + k ^ 2 * c)

/-- The length `l_grw = n_arr + (n_arr + 1) k` of a grade wire. -/
def gradeWireLen (k c : ℕ) : ℕ := arrowBound k c + (arrowBound k c + 1) * k

/-- The number `l_cj = 2 l_grw + 2q + 3` of plain wires of the conjugate of a plain wire by a grade wire. -/
def conjLen (k c q : ℕ) : ℕ := 2 * gradeWireLen k c + 2 * q + 3

/-- The number `l_ord = max 2 (c ^ k²)` of grade wires on one side of a step of the reduction. -/
def ordLen (k c : ℕ) : ℕ := max 2 (c ^ (k ^ 2))

/-- The number `l_rel` of plain wires of a relation or of a carried wire, for derivations of at most `nder` steps and
reduced grade words of carried wires of at most `lgw` letters. -/
def relLen (k c nder lgw : ℕ) : ℕ :=
  1 + max (2 * ordLen k c) lgw * gradeWireLen k c + 2 * k + 1 + nder * (c + 2 * k)

/-- The number `S = (p + 4) (l_gw + 2)` of letters of the grade words of the carried wires of a map of an answer. -/
def answerLetters (p lgw : ℕ) : ℕ := (p + 4) * (lgw + 2)

/-- The number `l_fix` of plain wires of a membership without further tensors: the largest of the bounds for the
wires `N(A)`, for an overlap and for a map of an answer, with `W₀ = max l_cj l_rel`. -/
def fixLen (k c q p nder lgw : ℕ) : ℕ :=
  max (2 * relLen k c nder lgw + 2 * conjLen k c q ^ ordLen k c)
    (max (2 * (1 + redB (2 * ordLen k c)) * relLen k c nder lgw * conjLen k c q ^ (2 * ordLen k c))
      ((p + 4) * (2 + redB (answerLetters p lgw)) *
        (max (conjLen k c q) (relLen k c nder lgw) + 2) ^ (answerLetters p lgw + 2)))

/-- The closed formula for the length `n_der` of a derivation: `Nbound` at the longer of the two labels that are
derived, the path `u v^∨` of a step (at most `2 l_ord` grade wires) and the label of a carried wire (at most
`2k + 1` arrows and a reduced grade word of at most `lgw` grade wires). -/
def derLen (k c lgw : ℕ) : ℕ :=
  LoopGraph.Nbound k c (max (2 * ordLen k c * gradeWireLen k c) (2 * k + 1 + lgw * gradeWireLen k c))

/-- The closed formula for `l_rel`: `relLen` at `n_der = derLen` and `l_gw = inStrLen`, the bound on the reduced
grade word of a carried wire. -/
def relLenClosed (k c : ℕ) : ℕ := relLen k c (derLen k c (inStrLen k c)) (inStrLen k c)

/-- The closed formula for `l_fix`: `fixLen` at `n_der = derLen` and `l_gw = inStrLen`. -/
def fixLenClosed (k c q p : ℕ) : ℕ := fixLen k c q p (derLen k c (inStrLen k c)) (inStrLen k c)

/-! ### The loop group -/

theorem arrowBound_eq_genLoopShort {k c : ℕ} (hc : 1 ≤ c) : arrowBound k c = LoopGraph.genLoopShort k c := by
  unfold arrowBound LoopGraph.genLoopShort
  rw [max_eq_left hc]

theorem facBound_eq {k c : ℕ} (hc : 1 ≤ c) : LoopGraph.facBound k c = c ^ (k ^ 2) := by
  unfold LoopGraph.facBound
  rw [max_eq_left hc]

theorem facBound_le_ordLen {k c : ℕ} (hc : 1 ≤ c) : LoopGraph.facBound k c ≤ ordLen k c := by
  rw [facBound_eq hc]; exact le_max_right _ _

/-- **The loop group at a base vertex, with the bounds of Step 4 of the proof of Theorem 44.4**: for a loop graph
with at most `k` vertices whose relations have at most `c ≥ 1` arrows, the loop group is a product of at most `k²`
cyclic factors, none trivial, each finite one of order at most `c ^ k²`, each with a based generating loop of at most
`n_arr = 2k (k² + k² c)` arrows; the normal coordinates are additive modulo the orders, characterize equal loops,
give derivations of at most `Nbound` steps for trivial loops, and are bounded linearly in the length. -/
theorem exists_loopFactors_paper {g : LoopGraph} (hc : g.Checks) (b : Fin g.nv) {k c : ℕ} (hk : g.nv ≤ k)
    (h1c : 1 ≤ c) (hℓ : ∀ r ∈ g.rels, r.length ≤ c) :
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ c ^ (k ^ 2)) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ arrowBound k c) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ LoopGraph.Nbound k c w.length, g.StepIn b b M w []) ∧
      (∀ f ∈ fac, f ≠ 1) ∧
      (∀ w i, |normal w i| ≤ (LoopGraph.normBound k c : ℤ) * (w.length + 1)) := by
  obtain ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ :=
    LoopGraph.exists_loopFactors_short hc b hk hℓ
  refine ⟨fac, gens, normal, h1, fun f hf => (facBound_eq h1c) ▸ h2 f hf, h3, fun v hv => ?_, h5, h6, h7, h8, h9,
    h10⟩
  rw [arrowBound_eq_genLoopShort h1c]
  exact h4 v hv

/-! ### The sides of a step of the reduction -/

open SymPlGH.Decision.Spaces.Graded in
/-- **The left side of a step of the reduction has at most `l_ord` grade letters**: two for an exchange or a
cancellation, the order of the factor for a deletion. -/
theorem length_lhs_le_ordLen {fac : List ℕ} (hne : ∀ f ∈ fac, f ≠ 1) {k c : ℕ}
    (hfac : ∀ f ∈ fac, f ≤ LoopGraph.facBound k c) (hc : 1 ≤ c) (r : Rule (LoopGraph.loopΦ fac hne).n) :
    (r.lhs (LoopGraph.loopΦ fac hne)).length ≤ ordLen k c := by
  have h2 : 2 ≤ ordLen k c := le_max_left _ _
  cases r with
  | exch a b => simp only [Rule.lhs, List.length_cons, List.length_nil]; omega
  | cancel i s => simp only [Rule.lhs, List.length_cons, List.length_nil]; omega
  | del i =>
    simp only [Rule.lhs, List.length_replicate]
    exact (hfac _ (List.get_mem fac i)).trans (facBound_le_ordLen hc)

open SymPlGH.Decision.Spaces.Graded in
/-- **The right side of a step of the reduction has at most `l_ord` grade letters.** -/
theorem length_rhs_le_ordLen {fac : List ℕ} (hne : ∀ f ∈ fac, f ≠ 1) {k c : ℕ}
    (r : Rule (LoopGraph.loopΦ fac hne).n) : r.rhs.length ≤ ordLen k c := by
  have h2 : 2 ≤ ordLen k c := le_max_left _ _
  cases r with
  | exch a b => simp only [Rule.rhs, List.length_cons, List.length_nil]; omega
  | cancel i s => simp only [Rule.rhs, List.length_nil]; omega
  | del i => simp only [Rule.rhs, List.length_nil]; omega

open SymPlGH.Decision.Spaces.Graded in
/-- The two sides of a step of the reduction have at most `2 l_ord` grade letters together. -/
theorem length_rule_le_ordLen {fac : List ℕ} (hne : ∀ f ∈ fac, f ≠ 1) {k c : ℕ}
    (hfac : ∀ f ∈ fac, f ≤ LoopGraph.facBound k c) (hc : 1 ≤ c) (r : Rule (LoopGraph.loopΦ fac hne).n) :
    (r.lhs (LoopGraph.loopΦ fac hne)).length + r.rhs.length ≤ 2 * ordLen k c := by
  have := length_lhs_le_ordLen hne hfac hc r
  have := length_rhs_le_ordLen hne (k := k) (c := c) r
  omega

/-! ### The memberships without further tensors -/

theorem two_le_ordLen (k c : ℕ) : 2 ≤ ordLen k c := le_max_left _ _

theorem three_le_conjLen (k c q : ℕ) : 3 ≤ conjLen k c q := by unfold conjLen; omega

theorem two_le_relLen (k c nder lgw : ℕ) : 2 ≤ relLen k c nder lgw := by unfold relLen; omega

/-- The cups of a grade wire and the maps `rc`, `lc` have at most `3 l_cj` plain wires, at most `l_fix`. -/
theorem cups_le_fixLen (k c q p nder lgw : ℕ) : 3 * conjLen k c q ≤ fixLen k c q p nder lgw := by
  have hC := three_le_conjLen k c q
  have hO := two_le_ordLen k c
  have h1 : conjLen k c q ^ 2 ≤ conjLen k c q ^ ordLen k c := Nat.pow_le_pow_right (by omega) hO
  have h2 : 3 * conjLen k c q ≤ conjLen k c q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hC
  unfold fixLen
  refine le_trans ?_ (le_max_left _ _)
  omega

/-- The wire `N(A)` has at most `2 l_rel + 2 l_cj ^ l_ord` plain wires, at most `l_fix`. -/
theorem normalWire_le_fixLen (k c q p nder lgw : ℕ) :
    2 * relLen k c nder lgw + 2 * conjLen k c q ^ ordLen k c ≤ fixLen k c q p nder lgw :=
  le_max_left _ _

/-- An overlap has at most `2 + 2 r(2 l_ord) l_rel l_cj^{2 l_ord} + l_cj^{2 l_ord}` plain wires, at most `l_fix`. -/
theorem overlap_le_fixLen (k c q p nder lgw : ℕ) :
    2 + 2 * redB (2 * ordLen k c) * relLen k c nder lgw * conjLen k c q ^ (2 * ordLen k c) +
        conjLen k c q ^ (2 * ordLen k c) ≤ fixLen k c q p nder lgw := by
  set R := relLen k c nder lgw
  set C := conjLen k c q ^ (2 * ordLen k c)
  set r := redB (2 * ordLen k c)
  have hR : 2 ≤ R := two_le_relLen k c nder lgw
  have hC : 1 ≤ C := Nat.one_le_pow _ _ (by have := three_le_conjLen k c q; omega)
  have h1 : 2 * C ≤ R * C := Nat.mul_le_mul_right _ hR
  have e : 2 * (1 + r) * R * C = 2 * (R * C) + 2 * r * R * C := by ring
  have h2 : 2 + 2 * r * R * C + C ≤ 2 * (1 + r) * R * C := by rw [e]; omega
  unfold fixLen
  exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- The range of the inclusion of a carried wire has at most `2 l_rel + l_cj ^ l_gw` plain wires, at most
`l_fix`. -/
theorem carried_le_fixLen (k c q p nder lgw : ℕ) :
    2 * relLen k c nder lgw + conjLen k c q ^ lgw ≤ fixLen k c q p nder lgw := by
  set R := relLen k c nder lgw
  set W := max (conjLen k c q) R + 2
  set S := answerLetters p lgw
  have hRW : R + 2 ≤ W := Nat.add_le_add_right (le_max_right _ _) 2
  have hCW : conjLen k c q ≤ W := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hW1 : 1 ≤ W := by omega
  have hS : lgw + 2 ≤ S + 2 := by
    have : lgw + 2 ≤ S := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hX : 1 ≤ W ^ lgw := Nat.one_le_pow _ _ (by omega)
  have hCX : conjLen k c q ^ lgw ≤ W ^ lgw := Nat.pow_le_pow_left hCW _
  have hY : 2 * R + 1 ≤ W ^ 2 := by
    rw [sq]
    have := Nat.mul_le_mul hRW hRW
    nlinarith
  have h1 : 2 * R + conjLen k c q ^ lgw ≤ (2 * R + 1) * W ^ lgw := by nlinarith
  have h2 : (2 * R + 1) * W ^ lgw ≤ W ^ 2 * W ^ lgw := Nat.mul_le_mul_right _ hY
  have h3 : W ^ 2 * W ^ lgw ≤ W ^ (S + 2) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hW1 (by omega)
  have h4 : W ^ (S + 2) ≤ (p + 4) * (2 + redB S) * W ^ (S + 2) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  unfold fixLen
  exact (h1.trans (h2.trans (h3.trans h4))).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A map of an answer has at most `(p + 4) (2 + r(S)) (W₀ + 2)^{S + 2}` plain wires, at most `l_fix`. -/
theorem answer_le_fixLen (k c q p nder lgw : ℕ) :
    (p + 4) * (2 + redB (answerLetters p lgw)) *
        (max (conjLen k c q) (relLen k c nder lgw) + 2) ^ (answerLetters p lgw + 2) ≤
      fixLen k c q p nder lgw :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- **The memberships without further tensors have at most `l_fix` plain wires** (Step 5 of the proof of Theorem 44.4,
the last three rows of Table 44.lengths): the cups of a grade wire and the maps `rc`, `lc` (`3 l_cj`), the wire
`N(A)` (`2 l_rel + 2 l_cj ^ l_ord`), an overlap (`2 + 2 r(2 l_ord) l_rel l_cj^{2 l_ord} + l_cj^{2 l_ord}`), the range of
the inclusion of a carried wire (`2 l_rel + l_cj ^ l_gw`) and a map of an answer
(`(p + 4) (2 + r(S)) (W₀ + 2)^{S + 2}`). -/
theorem membership_le_fixLen (k c q p nder lgw : ℕ) :
    3 * conjLen k c q ≤ fixLen k c q p nder lgw ∧
    2 * relLen k c nder lgw + 2 * conjLen k c q ^ ordLen k c ≤ fixLen k c q p nder lgw ∧
    2 + 2 * redB (2 * ordLen k c) * relLen k c nder lgw * conjLen k c q ^ (2 * ordLen k c) +
        conjLen k c q ^ (2 * ordLen k c) ≤ fixLen k c q p nder lgw ∧
    2 * relLen k c nder lgw + conjLen k c q ^ lgw ≤ fixLen k c q p nder lgw ∧
    (p + 4) * (2 + redB (answerLetters p lgw)) *
        (max (conjLen k c q) (relLen k c nder lgw) + 2) ^ (answerLetters p lgw + 2) ≤
      fixLen k c q p nder lgw :=
  ⟨cups_le_fixLen .., normalWire_le_fixLen .., overlap_le_fixLen .., carried_le_fixLen .., answer_le_fixLen ..⟩

/-! ### The relations and the carried wires -/

/-- **The cut path of a step has at most `l_rel` plain wires after its derivation** (Step 4 of the proof of
Theorem 44.4): the path `u v^∨` of a step has at most `2 l_ord` grade wires of at most `l_grw` parts, and its
derivation of at most `n_der` steps adds at most `c + 2k` parts per step. -/
theorem cutBound_rule_le_relLen {k c nder lgw L : ℕ} (hL : L ≤ 2 * ordLen k c * gradeWireLen k c)
    (hder : LoopGraph.Nbound k c L ≤ nder) : cutBound k c L ≤ relLen k c nder lgw := by
  unfold cutBound relLen
  have h1 : 2 * ordLen k c * gradeWireLen k c ≤ max (2 * ordLen k c) lgw * gradeWireLen k c :=
    Nat.mul_le_mul_right _ (le_max_left _ _)
  have h2 := Nat.mul_le_mul_right (c + 2 * k) hder
  omega

/-- **The path of a carried wire with its reduced grade word has at most `l_rel` plain wires after its derivation**:
at most `2k + 1` parts and a reduced grade word of at most `l_gw` grade wires of at most `l_grw` parts. -/
theorem cutBound_input_le_relLen {k c nder lgw L : ℕ} (hL : L ≤ 2 * k + 1 + lgw * gradeWireLen k c)
    (hder : LoopGraph.Nbound k c L ≤ nder) : cutBound k c L ≤ relLen k c nder lgw := by
  unfold cutBound relLen
  have h1 : lgw * gradeWireLen k c ≤ max (2 * ordLen k c) lgw * gradeWireLen k c :=
    Nat.mul_le_mul_right _ (le_max_right _ _)
  have h2 := Nat.mul_le_mul_right (c + 2 * k) hder
  omega

theorem Nbound_le_derLen_rule {k c lgw L : ℕ} (hL : L ≤ 2 * ordLen k c * gradeWireLen k c) :
    LoopGraph.Nbound k c L ≤ derLen k c lgw :=
  LoopGraph.Nbound_mono (hL.trans (le_max_left _ _))

theorem Nbound_le_derLen_input {k c lgw L : ℕ} (hL : L ≤ 2 * k + 1 + lgw * gradeWireLen k c) :
    LoopGraph.Nbound k c L ≤ derLen k c lgw :=
  LoopGraph.Nbound_mono (hL.trans (le_max_right _ _))

end SymPlGH.Decision.Loops.Cut
