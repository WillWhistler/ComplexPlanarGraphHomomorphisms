module

public import SymPlGH.Decision.Loops.LoopFactors
public import SymPlGH.Decision.Loops.Factors
public import SymPlGH.Decision.Loops.Chains
public import SymPlGH.Decision.Loops.LoopsBounds
public import SymPlGH.Algorithm.Basic

/-!
# The word lengths of the graded realization (Section 44)

Theorem 44.4 (explicit conventions make these bounds numerical), the reductions of the
first-rule procedure and the answer tests of Section 44, for a loop graph with at most `k` vertices and
relators of length at most `ℓ` and alphabet letters of chain length at most `a`:

* `redB`: the number of steps of a reduction of a string of at most `n` letters;
* `loopLen`: the cut path of a grading letter (a word of `j` edges has length at most `j + (j + 1) k`);
* `wrapLen`: the words of the presented wraps, words of at most `C(2 b_s + a) = 2 b_s + a + 1` letters of the
  alphabet (Section 44, with one symmetric letter per chain);
* `ruleLen`, `ruleCL`, `inStrLen`, `inCL`: the letters of the sides of a legal rule, the chain lengths of the objects
  `u v̄` of the rules and `Z v̄` of the input letters, by the neutral bound with the derivation of the count map
  (`cutBound`), where `inStrLen` bounds the normal string of an input letter;
* `oddW`, `oddWo`: the word bound of the presented objects and the length of the overlap strings;
* `ansD0`: the total word length of the summands of the presentations of the source and the target of the bent
  normal forms of the answer tests at words of at most `d + 4` input letters (Section 44): the presented objects of
  the input letters wrapped along their strings, the objects of the complete reductions of their strings and the
  presentation of `V V̄` of the irreducible string.

All of them are primitive recursive (all the bounds of Theorem 44.4 are effective).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

/-- The bound on the number of steps of a reduction from a string of length at most `n`. -/
def redB (n : ℕ) : ℕ := n * (n * n + 1) + n * n

/-- The reduction bound `redB` is monotone. -/
theorem redB_mono {n n' : ℕ} (h : n ≤ n') : redB n ≤ redB n' := by
  unfold redB
  have h1 := Nat.mul_le_mul h h
  have h2 := Nat.mul_le_mul h (Nat.add_le_add_right h1 1)
  omega

/-- The length of the cut path of a grading letter (Theorem 44.4: for a word of `j` edges the length is at most
`j + (j + 1) k`). -/
def loopLen (k ℓ : ℕ) : ℕ := LoopGraph.genBound k ℓ + (LoopGraph.genBound k ℓ + 1) * (k - 1)

/-- The leaves of the presented wraps of a grading letter: words of at most `C(2 b_s + a) = 2 b_s + a + 1` letters of
the alphabet, plus one. -/
def wrapLen (k ℓ a : ℕ) : ℕ := 2 * loopLen k ℓ + a + 2

/-- The letters of either side of a legal rule. -/
def ruleLen (k ℓ : ℕ) : ℕ := 2 + LoopGraph.facBound k ℓ

/-- The chain length of the objects `u v̄` of the rules. -/
def ruleCL (k ℓ : ℕ) : ℕ := cutBound k ℓ (2 * ruleLen k ℓ * loopLen k ℓ)

/-- The length of the normal string of an input letter of at most `2k + 1` occurrences. -/
def inStrLen (k ℓ : ℕ) : ℕ := k ^ 2 * (LoopGraph.normBound k ℓ * (2 * k + 2) + LoopGraph.facBound k ℓ)

/-- The chain length of the objects `Z v̄` of the input letters. -/
def inCL (k ℓ : ℕ) : ℕ := cutBound k ℓ (2 * k + 1 + inStrLen k ℓ * loopLen k ℓ)

/-- The length of the overlap strings (Lemma 44.1: two left sides). -/
def oddWo (k ℓ : ℕ) : ℕ := 2 * ruleLen k ℓ

/-- The word bound of the presented objects: words of at most `C(b) = b + 1` letters of the alphabet for the chain
lengths `b` of the rule objects and of the input objects, plus one. -/
def oddW (k ℓ a : ℕ) : ℕ := max (wrapLen k ℓ a) (max (ruleCL k ℓ + 2) (inCL k ℓ + 2))

/-- **The total word length of the summands of the answer tests** (Theorem 44.4): at words of at most
`d + 4` input letters, whose strings have at most `inStrLen k ℓ` letters and whose presented objects and wraps have
summands of at most `oddW k ℓ a` leaves, the summands of the presentations of the source and the target of the bent
normal forms (the wrapped input letters, the objects of the at most `redB S` steps of the complete reductions of the
strings of at most `S = (d + 4) (inStrLen k ℓ + 2)` letters, and `V V̄` of the irreducible string) have at most this
total number of leaves. -/
def ansD0 (k ℓ a d : ℕ) : ℕ :=
  (d + 4) * (2 + redB ((d + 4) * (inStrLen k ℓ + 2))) * (oddW k ℓ a + 2) ^ ((d + 4) * (inStrLen k ℓ + 2) + 2)

/-! ### The bounds are primitive recursive -/

section Primrec

open SymPlGH.Algorithm

variable {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ : α → ℕ}

/-- `cfB` is primitive recursive in its arguments. -/
theorem cfB_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => cfB (f₁ a) (f₂ a) := by
  unfold cfB
  have hp := primrec₂_natPow.comp h₂ h₁
  have hm := Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_mul.comp h₁ hp)
  exact Primrec.nat_mul.comp (primrec₂_natPow.comp hm h₁) (Primrec.nat_mul.comp h₁ (Primrec.nat_add.comp hp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp h₁ (Primrec.nat_mul.comp h₁ hp)) h₂)))

/-- `LoopGraph.normBound` is primitive recursive in its arguments. -/
theorem normBound_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) :
    Primrec fun a => LoopGraph.normBound (f₁ a) (f₂ a) := by
  unfold LoopGraph.normBound
  have hk2 := primrec₂_natPow.comp h₁ (Primrec.const 2)
  have hl1 := Primrec.nat_max.comp h₂ (Primrec.const 1)
  exact Primrec.nat_add.comp (primrec₂_natPow.comp hl1 hk2) (cfB_primrec' hk2 hl1)

/-- `LoopGraph.facBound` is primitive recursive in its arguments. -/
theorem facBound_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) :
    Primrec fun a => LoopGraph.facBound (f₁ a) (f₂ a) :=
  facBound_primrec.comp (Primrec.pair h₁ h₂)

/-- `LoopGraph.genBound` is primitive recursive in its arguments. -/
theorem genBound_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) :
    Primrec fun a => LoopGraph.genBound (f₁ a) (f₂ a) :=
  genBound_primrec.comp (Primrec.pair h₁ h₂)

/-- `cutBound` is primitive recursive in its arguments. -/
theorem cutBound_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => cutBound (f₁ a) (f₂ a) (f₃ a) :=
  cutBound_primrec.comp (Primrec.pair h₁ (Primrec.pair h₂ h₃))

/-- `redB` is primitive recursive in its arguments. -/
theorem redB_primrec' (h₁ : Primrec f₁) : Primrec fun a => redB (f₁ a) := by
  unfold redB
  have hsq := Primrec.nat_mul.comp h₁ h₁
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp h₁ (Primrec.nat_add.comp hsq (Primrec.const 1))) hsq

/-- `loopLen` is primitive recursive in its arguments. -/
theorem loopLen_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => loopLen (f₁ a) (f₂ a) := by
  unfold loopLen
  have hg := genBound_primrec' h₁ h₂
  exact Primrec.nat_add.comp hg (Primrec.nat_mul.comp (Primrec.nat_add.comp hg (Primrec.const 1))
    (Primrec.nat_sub.comp h₁ (Primrec.const 1)))

/-- `wrapLen` is primitive recursive in its arguments. -/
theorem wrapLen_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => wrapLen (f₁ a) (f₂ a) (f₃ a) := by
  unfold wrapLen
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (loopLen_primrec' h₁ h₂))
    h₃) (Primrec.const 2)

/-- `ruleLen` is primitive recursive in its arguments. -/
theorem ruleLen_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => ruleLen (f₁ a) (f₂ a) := by
  unfold ruleLen
  exact Primrec.nat_add.comp (Primrec.const 2) (facBound_primrec' h₁ h₂)

/-- `ruleCL` is primitive recursive in its arguments. -/
theorem ruleCL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => ruleCL (f₁ a) (f₂ a) := by
  unfold ruleCL
  exact cutBound_primrec' h₁ h₂ (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (ruleLen_primrec' h₁ h₂)) (loopLen_primrec' h₁ h₂))

/-- `inStrLen` is primitive recursive in its arguments. -/
theorem inStrLen_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => inStrLen (f₁ a) (f₂ a) := by
  unfold inStrLen
  exact Primrec.nat_mul.comp (primrec₂_natPow.comp h₁ (Primrec.const 2)) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (normBound_primrec' h₁ h₂) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₁)
      (Primrec.const 2))) (facBound_primrec' h₁ h₂))

/-- `inCL` is primitive recursive in its arguments. -/
theorem inCL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => inCL (f₁ a) (f₂ a) := by
  unfold inCL
  exact cutBound_primrec' h₁ h₂ (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₁)
    (Primrec.const 1)) (Primrec.nat_mul.comp (inStrLen_primrec' h₁ h₂) (loopLen_primrec' h₁ h₂)))

/-- `oddWo` is primitive recursive in its arguments. -/
theorem oddWo_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => oddWo (f₁ a) (f₂ a) := by
  unfold oddWo
  exact Primrec.nat_mul.comp (Primrec.const 2) (ruleLen_primrec' h₁ h₂)

/-- `oddW` is primitive recursive in its arguments. -/
theorem oddW_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => oddW (f₁ a) (f₂ a) (f₃ a) := by
  unfold oddW
  exact Primrec.nat_max.comp (wrapLen_primrec' h₁ h₂ h₃) (Primrec.nat_max.comp
    (Primrec.nat_add.comp (ruleCL_primrec' h₁ h₂) (Primrec.const 2))
    (Primrec.nat_add.comp (inCL_primrec' h₁ h₂) (Primrec.const 2)))

/-- `ansD0` is primitive recursive in its arguments. -/
theorem ansD0_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => ansD0 (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold ansD0
  have hd := Primrec.nat_add.comp h₄ (Primrec.const 4)
  have hS := Primrec.nat_mul.comp hd (Primrec.nat_add.comp (inStrLen_primrec' h₁ h₂) (Primrec.const 2))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' hS)))
    (primrec₂_natPow.comp (Primrec.nat_add.comp (oddW_primrec' h₁ h₂ h₃) (Primrec.const 2))
      (Primrec.nat_add.comp hS (Primrec.const 2)))

end Primrec

end SymPlGH.Decision.Loops.Cut
