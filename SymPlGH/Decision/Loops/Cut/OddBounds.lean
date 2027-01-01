module

public import SymPlGH.Decision.Loops.Cut.GradedRules
public import SymPlGH.Decision.Loops.Cut.OddArith
public import SymPlGH.Decision.Loops.LoopsBounds
public import SymPlGH.Decision.Bounded.DetArith
public import SymPlGH.Decision.Even.CertAugComp

/-!
# The bounds of the graded realization at a simple unit (Section 44)

Theorem 44.4 (explicit conventions make these bounds numerical; `d₀ ≥ 2` is the
largest total word length over the listed pairs), at a simple unit of the natural category, for a loop graph with at
most `k` vertices and relators of length at most `ℓ`, alphabet letters of chain length at most `a`, letters and chains
of realized size at most `p`, a reference of size at most `kr`, alphabet letters of realized size at most `c`, `nΓ`
chains, at most `nI` input letters and generators of at most `mg` leaves:

* the word lengths `loopLen`, `wrapLen`, `ruleLen`, `ruleCL`, `inStrLen`, `inCL`, `oddWo` and `oddW` of the cut
  paths, the presented wraps and the objects of the rules and of the input letters (`OddArith`);
* `letDim`, `ruleDim`, `inDim`, `oddDm`: the realized sizes of the grading letters, of `u v̄` and of `Z v̄` (a path of
  length at most `b` has dimension at most `p^{b+1}`);
* `alphSize`, `presCount`, `oddN`: the letters of the alphabet, the number of summands of the presentations (at most
  `Σ_{P∈W_s} dim Hom(A,P) ≤ Σ_{P∈W_s} dim A dim P` components suffice for the finite word list `W_s` of
  the prescribed length) and of the input letters;
* the largest total word length `oddD0` of the memberships of the realization (an integer of `DetArith`) is monotone
  in the leaves of the generators (`oddD0_mono`).

All of them are primitive recursive (`oddN_primrec'`, `oddDm_primrec'`, `oddD0_primrec'` of `DetArith` and
`oddW_primrec'`, `oddWo_primrec'` of `OddArith`): all the bounds of Theorem 44.4 are effective.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

/-- The realized size of a grading letter and of its conjugate (Theorem 44.4: a path of length at most `b` has
dimension at most `p^{b+1}`). -/
def letDim (k ℓ p kr : ℕ) : ℕ := max 1 p ^ loopLen k ℓ * kr

/-- The realized size of the strand of a string of at most `n` letters, and of its conjugate. -/
def strDim (k ℓ p kr n : ℕ) : ℕ := max 1 (letDim k ℓ p kr) ^ n * kr

/-- The realized size of the objects `u v̄` of the rules. -/
def ruleDim (k ℓ p kr : ℕ) : ℕ := strDim k ℓ p kr (ruleLen k ℓ) * strDim k ℓ p kr (ruleLen k ℓ)

/-- The realized size of the objects `Z v̄` of the input letters. -/
def inDim (k ℓ p kr : ℕ) : ℕ := max 1 p ^ (2 * k + 1) * kr * strDim k ℓ p kr (inStrLen k ℓ)

/-- The number of letters of the alphabet over `nΓ` chains: the two symmetric letters and the remainders `R_{S,ε}`,
`S` a set of chains and `ε` at most one `L` (Lemma 43.6: the number of remainders is at most `2^{n+1}`). -/
def alphSize (nΓ : ℕ) : ℕ := 2 + 2 ^ (nΓ + 1)

/-- The number of summands of a presentation of a chain row of length `L` (words of at most `L + 1` letters of the
alphabet over `nΓ` chains) of an object of realized size at most `Dx` (`sum_finrank_listWords_le`). -/
def presCount (nΓ L c kr Dx : ℕ) : ℕ :=
  (∑ n ∈ Finset.range (L + 2), alphSize nΓ ^ n) * ((max 1 c ^ (L + 1) * kr) * Dx)

/-- The number of input letters and of the summands of every presentation. -/
def oddN (nI nΓ k ℓ a p kr c : ℕ) : ℕ :=
  max nI (max (wrapCount (alphSize nΓ) (2 * loopLen k ℓ + a) c kr (letDim k ℓ p kr))
    (max (presCount nΓ (ruleCL k ℓ) c kr (ruleDim k ℓ p kr)) (presCount nΓ (inCL k ℓ) c kr (inDim k ℓ p kr))))

/-- The odd-column length `oddD0` is monotone in its last argument. -/
theorem oddD0_mono {k ℓ a mg mg' : ℕ} (h : mg ≤ mg') : oddD0 k ℓ a mg ≤ oddD0 k ℓ a mg' := by
  unfold oddD0
  exact max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left _ h) le_rfl)

/-! ### The bounds are primitive recursive -/

section Primrec

open SymPlGH.Algorithm

variable {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → ℕ}

/-- The sum of a list is primitive recursive. -/
alias listSum_primrec := SymPlGH.Decision.Even.Cert.list_sum_pr

/-- The geometric sum is the sum of the mapped range. -/
theorem geomSum_eq (x : ℕ) : ∀ L : ℕ, ∑ n ∈ Finset.range L, x ^ n = ((List.range L).map (x ^ ·)).sum
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, geomSum_eq x L, List.range_succ, List.map_append, List.sum_append]
    simp

/-- The geometric sum `∑ n < f₂ a, f₁ a ^ n` is primitive recursive in `a` when `f₁` and `f₂` are. -/
theorem geomSum_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) :
    Primrec fun a => ∑ n ∈ Finset.range (f₂ a), f₁ a ^ n := by
  have h : Primrec fun a => ((List.range (f₂ a)).map (f₁ a ^ ·)).sum :=
    listSum_primrec.comp (Primrec.list_map (Primrec.list_range.comp h₂)
      (primrec₂_natPow.comp (h₁.comp Primrec.fst) Primrec.snd).to₂)
  exact h.of_eq fun a => (geomSum_eq _ _).symm

/-- `letDim` is primitive recursive in its arguments. -/
theorem letDim_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => letDim (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold letDim
  exact Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃)
    (loopLen_primrec' h₁ h₂)) h₄

/-- `alphSize` is primitive recursive in its arguments. -/
theorem alphSize_primrec' (h₁ : Primrec f₁) : Primrec fun a => alphSize (f₁ a) := by
  unfold alphSize
  exact Primrec.nat_add.comp (Primrec.const 2)
    (primrec₂_natPow.comp (Primrec.const 2) (Primrec.nat_add.comp h₁ (Primrec.const 1)))

/-- `presCount` is primitive recursive in its arguments. -/
theorem presCount_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄)
    (h₅ : Primrec f₅) : Primrec fun a => presCount (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) := by
  unfold presCount
  exact Primrec.nat_mul.comp (geomSum_primrec' (alphSize_primrec' h₁) (Primrec.nat_add.comp h₂ (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃)
      (Primrec.nat_add.comp h₂ (Primrec.const 1))) h₄) h₅)

/-- `wrapCount` is primitive recursive in its arguments. -/
theorem wrapCount_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄)
    (h₅ : Primrec f₅) : Primrec fun a => wrapCount (f₁ a) (f₂ a) (f₃ a) (f₄ a) (f₅ a) := by
  unfold wrapCount
  exact Primrec.nat_mul.comp (geomSum_primrec' h₁ (Primrec.nat_add.comp h₂ (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec₂_natPow.comp (Primrec.nat_max.comp (Primrec.const 1) h₃)
      (Primrec.nat_add.comp h₂ (Primrec.const 1))) h₄)
      (Primrec.nat_mul.comp h₅ (Primrec.nat_mul.comp (Primrec.nat_max.comp h₄ h₃) h₅)))

end Primrec

end SymPlGH.Decision.Loops.Cut
