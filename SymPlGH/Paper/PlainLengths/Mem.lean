module

public import SymPlGH.Paper.PlainLengths.Lens
public import SymPlGH.Paper.OddLengths.AnswerRow

/-!
# The lengths of the plain calculus with a membership length

The chain of the bounded specification of the sorted odd branch in plain-wire units takes the five lengths of the
loop calculus and, in addition, the length of the memberships of the graded realization and of the graded table:

* `PlainLengths`: the five lengths with a membership length `mem k ℓ a t`, for loop graphs with at most `k`
  vertices and relations of at most `ℓ` arrows, alphabet letters of chain length at most `a` and generators of at
  most `t` wires;
* `PlainLengths.MemValid`: the membership length dominates `oddD0P`, grows with `t`, and is primitive recursive;
* `ansD0P`: the total length of the summands of the answer tests at words of at most `d + 4` input letters, at the
  plain word bound `oddWP`;
* `ansLenPaper_primrec'`: the answer row `(l_pre + 4)(2 + r(S))(W₀ + 2)^(S + 2)` is primitive recursive.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

open SymPlGH.Algorithm

/-- **The lengths of the plain calculus**: the five lengths of the loop calculus and the membership length. -/
structure PlainLengths extends OddLengths where
  /-- The length of the memberships at generators of at most `t` wires. -/
  mem : ℕ → ℕ → ℕ → ℕ → ℕ

/-- **The membership length suffices**: it dominates `oddD0P` for relations of at least one arrow, grows with the
length of the generators, and is primitive recursive. -/
structure PlainLengths.MemValid (Λ : PlainLengths) : Prop where
  le_mem : ∀ {k ℓ a t : ℕ}, 1 ≤ ℓ → oddD0P Λ.toOddLengths k ℓ a t ≤ Λ.mem k ℓ a t
  mem_mono : ∀ {k ℓ a t t' : ℕ}, t ≤ t' → Λ.mem k ℓ a t ≤ Λ.mem k ℓ a t'
  mem_primrec : Primrec fun p : ℕ × ℕ × ℕ × ℕ => Λ.mem p.1 p.2.1 p.2.2.1 p.2.2.2

variable (Λ : OddLengths)

/-- The total length of the summands of the answer tests at words of at most `d + 4` input letters, at the plain word
bound `oddWP Λ k ℓ a` of the presented objects. -/
def ansD0P (k ℓ a d : ℕ) : ℕ :=
  (d + 4) * (2 + redB ((d + 4) * (Λ.word k ℓ + 2))) * (oddWP Λ k ℓ a + 2) ^ ((d + 4) * (Λ.word k ℓ + 2) + 2)

variable {Λ} {α : Type} [Primcodable α] {f₁ f₂ f₃ f₄ : α → ℕ}

theorem ansD0P_primrec' (hΛ : Λ.Valid) (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) (h₄ : Primrec f₄) :
    Primrec fun a => ansD0P Λ (f₁ a) (f₂ a) (f₃ a) (f₄ a) := by
  unfold ansD0P
  have hd := Primrec.nat_add.comp h₄ (Primrec.const 4)
  have hS := Primrec.nat_mul.comp hd (Primrec.nat_add.comp (hΛ.word_primrec' h₁ h₂) (Primrec.const 2))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' hS)))
    (primrec₂_natPow.comp (Primrec.nat_add.comp (oddWP_primrec' hΛ h₁ h₂ h₃) (Primrec.const 2))
      (Primrec.nat_add.comp hS (Primrec.const 2)))

theorem ansLenPaper_primrec' (h₁ : Primrec f₁) (h₂ : Primrec f₂) (h₃ : Primrec f₃) :
    Primrec fun a => SymPlGH.Decision.Compile.Bal.OddCol.ansLenPaper (f₁ a) (f₂ a) (f₃ a) := by
  unfold SymPlGH.Decision.Compile.Bal.OddCol.ansLenPaper
  have hd := Primrec.nat_add.comp h₁ (Primrec.const 4)
  have hS := Primrec.nat_mul.comp hd (Primrec.nat_add.comp h₂ (Primrec.const 2))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' hS)))
    (primrec₂_natPow.comp (Primrec.nat_add.comp h₃ (Primrec.const 2)) (Primrec.nat_add.comp hS (Primrec.const 2)))

end SymPlGH.Decision.Loops.Cut
