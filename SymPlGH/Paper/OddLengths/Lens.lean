module

public import SymPlGH.Paper.LoopGenerators.PaperLengths
public import SymPlGH.Decision.Loops.Cut.OddGraded

/-!
# The lengths of the graded realization as a parameter

The certificate of a weight at an odd degree (Theorem 44.4) is built from five lengths of the loop calculus at a loop
graph with at most `k` vertices and relations of at most `ℓ` arrows: the length of a grade wire, the number of grade
wires on one side of a step of the reduction, the chain length of the object `u v^∨` of a step, the length of the
reduced grade word of a carried wire and the chain length of the object `Z v^∨` of a carried wire. Every other
integer of the bounded specification of the sorted odd branch is a fixed formula in these five.

* `OddLengths`: the five lengths as functions of `(k, ℓ)`;
* `OddLengths.Valid`: the lengths dominate what the construction needs: generating loops of at most
  `2k (k² + k² ℓ)` arrows give cut paths of at most `wire k ℓ` parts, the orders of the factors are at most
  `side k ℓ`, and the chain lengths obtained from derivations are at most `relCL k ℓ` and `carCL k ℓ`; all five
  are primitive recursive;
* `wrapLenL`, `oddWoL`, `oddWL`, `ansD0L`, `oddNSL`, `oddD0L`: the derived integers, with the same formulas as the
  library's `wrapLen`, …, `oddD0`;
* `letDimL`, `letDimSL`, `ruleDimSL`, `inDimSL`, `oddDmSL`: the realized sizes of Table tab:45.bounds (row 21, third
  quantity: `n_P^{l_s} + n_num` for a grade wire and its dual; row 24, third quantity: `n_num n_P^k` for the wires `D`
  and `A_C`, `max_ruleDimSL_inDimSL`), with `p` for `n_P` and `kr` for `n_num`;
* `libLengths`: the lengths of the library (`loopLen`, `ruleLen`, `ruleCL`, `inStrLen`, `inCL`), at which the
  derived integers of words are the library's (`oddWL_lib`, `oddD0L_lib`, …);
* `paperLengths`: the lengths of Step 4 of the proof of Theorem 44.4: the grade wire `l_grw`, the number `l_ord`, and
  `l_rel` for both chain lengths, with the reduced grade words of carried wires of at most `inStrLen` letters.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

open SymPlGH.Algorithm

/-- **The five lengths of the graded realization** at a loop graph with at most `k` vertices and relations of at most
`ℓ` arrows. -/
structure OddLengths where
  /-- The parts of the cut path of a grading letter (a grade wire). -/
  wire : ℕ → ℕ → ℕ
  /-- The grading letters on either side of a step of the reduction. -/
  side : ℕ → ℕ → ℕ
  /-- The chain length of the object `u v^∨` of a step of the reduction. -/
  relCL : ℕ → ℕ → ℕ
  /-- The letters of the reduced grade word of a carried wire. -/
  word : ℕ → ℕ → ℕ
  /-- The chain length of the object `Z v^∨` of a carried wire. -/
  carCL : ℕ → ℕ → ℕ

namespace OddLengths

/-- **The lengths suffice for the construction**: for relations of at least one arrow, a generating loop of at most
`genLoopShort k ℓ` arrows gives a cut path of at most `wire k ℓ` parts; a step has at most `side k ℓ` letters on either
side; the objects of the steps and of the carried wires have chain length at most `relCL k ℓ` and `carCL k ℓ` by the
derivations of their labels; the reduced grade words have at most `word k ℓ` letters; and the five lengths are
primitive recursive. -/
structure Valid (Λ : OddLengths) : Prop where
  wire_le : ∀ {k ℓ : ℕ}, 1 ≤ ℓ →
    LoopGraph.genLoopShort k ℓ + (LoopGraph.genLoopShort k ℓ + 1) * (k - 1) ≤ Λ.wire k ℓ
  two_le_side : ∀ k ℓ : ℕ, 2 ≤ Λ.side k ℓ
  facBound_le_side : ∀ {k ℓ : ℕ}, 1 ≤ ℓ → LoopGraph.facBound k ℓ ≤ Λ.side k ℓ
  relCL_le : ∀ {k ℓ : ℕ}, 1 ≤ ℓ → cutBound k ℓ (2 * Λ.side k ℓ * Λ.wire k ℓ) ≤ Λ.relCL k ℓ
  word_le : ∀ {k ℓ : ℕ}, 1 ≤ ℓ →
    k ^ 2 * (LoopGraph.normBound k ℓ * (2 * k + 2) + LoopGraph.facBound k ℓ) ≤ Λ.word k ℓ
  carCL_le : ∀ {k ℓ : ℕ}, 1 ≤ ℓ → cutBound k ℓ (2 * k + 1 + Λ.word k ℓ * Λ.wire k ℓ) ≤ Λ.carCL k ℓ
  wire_primrec : Primrec fun p : ℕ × ℕ => Λ.wire p.1 p.2
  side_primrec : Primrec fun p : ℕ × ℕ => Λ.side p.1 p.2
  relCL_primrec : Primrec fun p : ℕ × ℕ => Λ.relCL p.1 p.2
  word_primrec : Primrec fun p : ℕ × ℕ => Λ.word p.1 p.2
  carCL_primrec : Primrec fun p : ℕ × ℕ => Λ.carCL p.1 p.2

namespace Valid

variable {Λ : OddLengths} (hΛ : Λ.Valid) {α : Type} [Primcodable α] {f₁ f₂ : α → ℕ}

include hΛ

theorem wire_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => Λ.wire (f₁ a) (f₂ a) :=
  hΛ.wire_primrec.comp (Primrec.pair h₁ h₂)

theorem side_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => Λ.side (f₁ a) (f₂ a) :=
  hΛ.side_primrec.comp (Primrec.pair h₁ h₂)

theorem relCL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => Λ.relCL (f₁ a) (f₂ a) :=
  hΛ.relCL_primrec.comp (Primrec.pair h₁ h₂)

theorem word_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => Λ.word (f₁ a) (f₂ a) :=
  hΛ.word_primrec.comp (Primrec.pair h₁ h₂)

theorem carCL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => Λ.carCL (f₁ a) (f₂ a) :=
  hΛ.carCL_primrec.comp (Primrec.pair h₁ h₂)

end Valid

end OddLengths

/-! ### The derived integers -/

variable (Λ : OddLengths)

/-- The leaves of the presented wraps of a grading letter: words of at most `2 wire + a + 1` letters of the alphabet,
plus one. -/
def wrapLenL (k ℓ a : ℕ) : ℕ := 2 * Λ.wire k ℓ + a + 2

/-- The length of the overlap strings: two left sides. -/
def oddWoL (k ℓ : ℕ) : ℕ := 2 * Λ.side k ℓ

/-- The word bound of the presented objects: the wraps, the objects of the steps and the objects of the carried
wires. -/
def oddWL (k ℓ a : ℕ) : ℕ := max (wrapLenL Λ k ℓ a) (max (Λ.relCL k ℓ + 2) (Λ.carCL k ℓ + 2))

/-- The total word length of the summands of the answer tests at words of at most `d + 4` input letters. -/
def ansD0L (k ℓ a d : ℕ) : ℕ :=
  (d + 4) * (2 + redB ((d + 4) * (Λ.word k ℓ + 2))) * (oddWL Λ k ℓ a + 2) ^ ((d + 4) * (Λ.word k ℓ + 2) + 2)

/-- **The realized size of a grading letter and of its conjugate** in its own corner: a path of at most `wire`
parts, each realized with at most `p` coordinates (Theorem 44.4: a path of `k ≥ 1` parts has dimension at most
`n_P^k`). -/
def letDimL (k ℓ p : ℕ) : ℕ := max 1 p ^ Λ.wire k ℓ

/-- **The realized size of a grading letter extended by the unit of the other corners and of the complement of the
sum** (Table tab:45.bounds, row 21: a grade wire `s = s₀ ⊕ (e − c_*)N` has dimension at most `n_P^{l_s} + n_num`). -/
def letDimSL (k ℓ p kr : ℕ) : ℕ := letDimL Λ k ℓ p + kr

/-- **The realized size of the objects `u v̄` of the steps at the sum** (the wire `D` of a relation, (PC7)): a direct
sum over the corners of paths of at most `2 side wire` parts, `kr` bounding the reference. -/
def ruleDimSL (k ℓ p kr : ℕ) : ℕ := kr * max 1 p ^ (2 * Λ.side k ℓ * Λ.wire k ℓ)

/-- **The realized size of the objects `Z v̄` of the carried wires at the sum** (the wire `A_C` of a carried wire,
(PC8)): one path of at most `2k + 1 + word wire` parts in one corner, `kr` bounding the reference. -/
def inDimSL (k ℓ p kr : ℕ) : ℕ := kr * max 1 p ^ (2 * k + 1 + Λ.word k ℓ * Λ.wire k ℓ)

/-- **The wires `D` and `A_C` together** (Table tab:45.bounds, row 24, third quantity): at most
`kr · p^{max (2 side wire, 2k + 1 + word wire)}`. -/
theorem max_ruleDimSL_inDimSL (k ℓ p kr : ℕ) :
    max (ruleDimSL Λ k ℓ p kr) (inDimSL Λ k ℓ p kr) =
      kr * max 1 p ^ max (2 * Λ.side k ℓ * Λ.wire k ℓ) (2 * k + 1 + Λ.word k ℓ * Λ.wire k ℓ) := by
  unfold ruleDimSL inDimSL
  have hp : 1 ≤ max 1 p := le_max_left _ _
  rcases le_total (2 * Λ.side k ℓ * Λ.wire k ℓ) (2 * k + 1 + Λ.word k ℓ * Λ.wire k ℓ) with hle | hle
  · rw [max_eq_right hle, max_eq_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hle))]
  · rw [max_eq_left hle, max_eq_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hle))]

/-- The realized sizes of the objects named by outer codes at the sum. -/
def oddDmSL (k ℓ p kr : ℕ) : ℕ := max (letDimSL Λ k ℓ p kr) (max (ruleDimSL Λ k ℓ p kr) (inDimSL Λ k ℓ p kr))

/-- The number of input letters and of the summands of every presentation at the sum, at least one. -/
def oddNSL (nI nΓ k ℓ a p kr c : ℕ) : ℕ :=
  max 1 (max nI (max (wrapCount (alphSize nΓ) (2 * Λ.wire k ℓ + a) c kr (letDimSL Λ k ℓ p kr))
    (max (presCount nΓ (Λ.relCL k ℓ) c kr (ruleDimSL Λ k ℓ p kr))
      (presCount nΓ (Λ.carCL k ℓ) c kr (inDimSL Λ k ℓ p kr)))))

/-- **The largest total word length of the memberships of the graded realization**: the outside actions and wraps of
the generators, the checks of the steps, the overlap comparisons and the range projections of the carried wires. -/
def oddD0L (k ℓ a mg : ℕ) : ℕ :=
  max (3 * wrapLenL Λ k ℓ a) (max (wrapLenL Λ k ℓ a * mg)
    (max (2 * (Λ.relCL k ℓ + 2) + 2 * wrapLenL Λ k ℓ a ^ Λ.side k ℓ)
      (max (2 * (1 + redB (oddWoL Λ k ℓ) * (wrapLenL Λ k ℓ a ^ oddWoL Λ k ℓ * (Λ.relCL k ℓ + 2))) +
          wrapLenL Λ k ℓ a ^ oddWoL Λ k ℓ)
        (2 * (Λ.carCL k ℓ + 2) + wrapLenL Λ k ℓ a ^ Λ.word k ℓ))))

theorem oddD0L_mono {k ℓ a mg mg' : ℕ} (h : mg ≤ mg') : oddD0L Λ k ℓ a mg ≤ oddD0L Λ k ℓ a mg' := by
  unfold oddD0L
  exact max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left _ h) le_rfl)

/-! ### Primitive recursion -/

section Primrec

variable {Λ} (hΛ : Λ.Valid) {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → ℕ}

include hΛ

theorem wrapLenL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => wrapLenL Λ (f₁ a) (f₂ a) (f₃ a) := by
  unfold wrapLenL
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (hΛ.wire_primrec' h₁ h₂)) h₃) (Primrec.const 2)

theorem oddWoL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) : Primrec fun a => oddWoL Λ (f₁ a) (f₂ a) := by
  unfold oddWoL
  exact Primrec.nat_mul.comp (Primrec.const 2) (hΛ.side_primrec' h₁ h₂)

theorem oddWL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => oddWL Λ (f₁ a) (f₂ a) (f₃ a) := by
  unfold oddWL
  exact Primrec.nat_max.comp (wrapLenL_primrec' hΛ h₁ h₂ h₃) (Primrec.nat_max.comp
    (Primrec.nat_add.comp (hΛ.relCL_primrec' h₁ h₂) (Primrec.const 2))
    (Primrec.nat_add.comp (hΛ.carCL_primrec' h₁ h₂) (Primrec.const 2)))

theorem ansD0L_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => ansD0L Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold ansD0L
  have hd := Primrec.nat_add.comp h₄ (Primrec.const 4)
  have hS := Primrec.nat_mul.comp hd (Primrec.nat_add.comp (hΛ.word_primrec' h₁ h₂) (Primrec.const 2))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' hS)))
    (primrec₂_natPow.comp (Primrec.nat_add.comp (oddWL_primrec' hΛ h₁ h₂ h₃) (Primrec.const 2))
      (Primrec.nat_add.comp hS (Primrec.const 2)))

theorem letDimL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => letDimL Λ (f₁ a) (f₂ a) (f₃ a) := by
  unfold letDimL
  exact primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃) (hΛ.wire_primrec' h₁ h₂)

theorem letDimSL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => letDimSL Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold letDimSL
  exact Primrec.nat_add.comp (letDimL_primrec' hΛ h₁ h₂ h₃) h₄

theorem ruleDimSL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => ruleDimSL Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold ruleDimSL
  exact Primrec.nat_mul.comp h₄ (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (hΛ.side_primrec' h₁ h₂)) (hΛ.wire_primrec' h₁ h₂)))

theorem inDimSL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => inDimSL Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold inDimSL
  exact Primrec.nat_mul.comp h₄ (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h₁) (Primrec.const 1))
      (Primrec.nat_mul.comp (hΛ.word_primrec' h₁ h₂) (hΛ.wire_primrec' h₁ h₂))))

theorem oddDmSL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => oddDmSL Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold oddDmSL
  exact Primrec.nat_max.comp (letDimSL_primrec' hΛ h₁ h₂ h₃ h₄)
    (Primrec.nat_max.comp (ruleDimSL_primrec' hΛ h₁ h₂ h₃ h₄) (inDimSL_primrec' hΛ h₁ h₂ h₃ h₄))

theorem oddNSL_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄)
    (h₅ : Primrec f₅) (h₆ : Primrec f₆) (h₇ : Primrec f₇) (h₈ : Primrec f₈) :
    Primrec fun a => oddNSL Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) (f₆ a) (f₇ a) (f₈ a) := by
  unfold oddNSL
  exact Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_max.comp h₁ (Primrec.nat_max.comp
    (wrapCount_primrec' (alphSize_primrec' h₂)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hΛ.wire_primrec' h₃ h₄)) h₅)
      h₈ h₇ (letDimSL_primrec' hΛ h₃ h₄ h₆ h₇))
    (Primrec.nat_max.comp (presCount_primrec' h₂ (hΛ.relCL_primrec' h₃ h₄) h₈ h₇ (ruleDimSL_primrec' hΛ h₃ h₄ h₆ h₇))
      (presCount_primrec' h₂ (hΛ.carCL_primrec' h₃ h₄) h₈ h₇ (inDimSL_primrec' hΛ h₃ h₄ h₆ h₇)))))

theorem oddD0L_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => oddD0L Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold oddD0L
  have hw := wrapLenL_primrec' hΛ h₁ h₂ h₃
  have hB := Primrec.nat_add.comp (hΛ.relCL_primrec' h₁ h₂) (Primrec.const 2)
  have hWo := oddWoL_primrec' hΛ h₁ h₂
  have hwo := primrec₂_natPow.comp hw hWo
  exact Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.const 3) hw)
    (Primrec.nat_max.comp (Primrec.nat_mul.comp hw h₄)
      (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hB)
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec₂_natPow.comp hw (hΛ.side_primrec' h₁ h₂))))
        (Primrec.nat_max.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (redB_primrec' hWo)
              (Primrec.nat_mul.comp hwo hB)))) hwo)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_add.comp (hΛ.carCL_primrec' h₁ h₂) (Primrec.const 2)))
            (primrec₂_natPow.comp hw (hΛ.word_primrec' h₁ h₂))))))

end Primrec

/-! ### The lengths of the library -/

/-- **The lengths of the library**: the cut paths `loopLen` of generating loops of at most `genBound` arrows, the
sides `ruleLen = 2 + facBound`, and the chain lengths `ruleCL`, `inCL` with the normal strings `inStrLen`. -/
def libLengths : OddLengths := ⟨loopLen, ruleLen, ruleCL, inStrLen, inCL⟩

theorem libLengths_valid : libLengths.Valid where
  wire_le {k ℓ} _ := by
    show _ ≤ loopLen k ℓ
    have h := LoopGraph.genLoopShort_le_genBound k ℓ
    have h2 := Nat.mul_le_mul_right (k - 1) (Nat.add_le_add_right h 1)
    unfold loopLen
    omega
  two_le_side k ℓ := by show 2 ≤ ruleLen k ℓ; unfold ruleLen; omega
  facBound_le_side {k ℓ} _ := by show _ ≤ ruleLen k ℓ; unfold ruleLen; omega
  relCL_le {_ _} _ := le_rfl
  word_le {_ _} _ := le_rfl
  carCL_le {_ _} _ := le_rfl
  wire_primrec := loopLen_primrec' Primrec.fst Primrec.snd
  side_primrec := ruleLen_primrec' Primrec.fst Primrec.snd
  relCL_primrec := ruleCL_primrec' Primrec.fst Primrec.snd
  word_primrec := inStrLen_primrec' Primrec.fst Primrec.snd
  carCL_primrec := inCL_primrec' Primrec.fst Primrec.snd

theorem wrapLenL_lib (k ℓ a : ℕ) : wrapLenL libLengths k ℓ a = wrapLen k ℓ a := rfl
theorem oddWoL_lib (k ℓ : ℕ) : oddWoL libLengths k ℓ = oddWo k ℓ := rfl
theorem oddWL_lib (k ℓ a : ℕ) : oddWL libLengths k ℓ a = oddW k ℓ a := rfl
theorem ansD0L_lib (k ℓ a d : ℕ) : ansD0L libLengths k ℓ a d = ansD0 k ℓ a d := rfl
theorem oddD0L_lib (k ℓ a mg : ℕ) : oddD0L libLengths k ℓ a mg = oddD0 k ℓ a mg := rfl

/-! ### The lengths of Theorem 44.4 -/

/-- **The lengths of Step 4 of the proof of Theorem 44.4**: grade wires of at most `l_grw = n_arr + (n_arr + 1) k`
parts for generating loops of at most `n_arr = 2k (k² + k² ℓ)` arrows, at most `l_ord = max 2 (ℓ^{k²})` grade wires
on either side of a step, and the chain length `l_rel` for the objects of the steps and of the carried wires, with
derivations of at most `n_der = derLen` steps and reduced grade words of at most `l_gw = inStrLen` letters. -/
def paperLengths : OddLengths := ⟨gradeWireLen, ordLen, relLenClosed, inStrLen, relLenClosed⟩

theorem arrowBound_primrec : Primrec fun p : ℕ × ℕ => arrowBound p.1 p.2 := by
  unfold arrowBound
  have hk2 := primrec₂_natPow.comp (Primrec.fst (α := ℕ) (β := ℕ)) (Primrec.const 2)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
    (Primrec.nat_add.comp hk2 (Primrec.nat_mul.comp hk2 Primrec.snd))

theorem gradeWireLen_primrec : Primrec fun p : ℕ × ℕ => gradeWireLen p.1 p.2 := by
  unfold gradeWireLen
  exact Primrec.nat_add.comp arrowBound_primrec
    (Primrec.nat_mul.comp (Primrec.nat_add.comp arrowBound_primrec (Primrec.const 1)) Primrec.fst)

theorem ordLen_primrec : Primrec fun p : ℕ × ℕ => ordLen p.1 p.2 := by
  unfold ordLen
  exact Primrec.nat_max.comp (Primrec.const 2) (primrec₂_natPow.comp Primrec.snd
    (primrec₂_natPow.comp Primrec.fst (Primrec.const 2)))

theorem derLen_primrec : Primrec fun p : ℕ × ℕ × ℕ => derLen p.1 p.2.1 p.2.2 := by
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hl : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hg := gradeWireLen_primrec.comp (Primrec.pair hk hl)
  have ho := ordLen_primrec.comp (Primrec.pair hk hl)
  have hX : Primrec fun p : ℕ × ℕ × ℕ => max (2 * ordLen p.1 p.2.1 * gradeWireLen p.1 p.2.1)
      (2 * p.1 + 1 + p.2.2 * gradeWireLen p.1 p.2.1) :=
    Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) ho) hg)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const 1))
        (Primrec.nat_mul.comp hL hg))
  exact LoopGraph.Nbound_primrec.comp (Primrec.pair hk (Primrec.pair hl hX))

theorem relLenClosed_primrec : Primrec fun p : ℕ × ℕ => relLenClosed p.1 p.2 := by
  have hk : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hc : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hS := inStrLen_primrec' hk hc
  have hd := derLen_primrec.comp (Primrec.pair hk (Primrec.pair hc hS))
  have h : Primrec fun p : ℕ × ℕ => 1 + max (2 * ordLen p.1 p.2) (inStrLen p.1 p.2) * gradeWireLen p.1 p.2 +
      2 * p.1 + 1 + derLen p.1 p.2 (inStrLen p.1 p.2) * (p.2 + 2 * p.1) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_max.comp (Primrec.nat_mul.comp (Primrec.const 2) ordLen_primrec) hS)
        gradeWireLen_primrec)) (Primrec.nat_mul.comp (Primrec.const 2) hk)) (Primrec.const 1))
      (Primrec.nat_mul.comp hd (Primrec.nat_add.comp hc (Primrec.nat_mul.comp (Primrec.const 2) hk)))
  exact h

theorem paperLengths_valid : paperLengths.Valid where
  wire_le {k ℓ} hℓ := by
    show _ ≤ gradeWireLen k ℓ
    rw [← arrowBound_eq_genLoopShort hℓ]
    have h2 := Nat.mul_le_mul_left (arrowBound k ℓ + 1) (Nat.sub_le k 1)
    unfold gradeWireLen
    omega
  two_le_side k ℓ := two_le_ordLen k ℓ
  facBound_le_side {_ _} hℓ := facBound_le_ordLen hℓ
  relCL_le {_ _} _ := cutBound_rule_le_relLen le_rfl (Nbound_le_derLen_rule le_rfl)
  word_le {_ _} _ := le_rfl
  carCL_le {_ _} _ := cutBound_input_le_relLen le_rfl (Nbound_le_derLen_input le_rfl)
  wire_primrec := gradeWireLen_primrec
  side_primrec := ordLen_primrec
  relCL_primrec := relLenClosed_primrec
  word_primrec := inStrLen_primrec' Primrec.fst Primrec.snd
  carCL_primrec := relLenClosed_primrec

end SymPlGH.Decision.Loops.Cut
