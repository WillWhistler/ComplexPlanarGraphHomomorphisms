module

public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.PacketBlocks
public import SymPlGH.Even.Direct.Table.TableBlocks
public import SymPlGH.Core.DoubleHadamardNeutralPassage

/-!
# Matched vectors on strings of letters

Lemmas 14.13 and 14.21. Every letter of a string
carries, for each colour `i` of the strand of its shore, a vector fixed by the own passage at the
colour `i` (the matched identity `h(e_i ⊗ v_(C(i))) = v_(C(i)) ⊗ e_i`); a pad carries its vacuum, fixed
at every colour by the same strand, for which it is the opposite passage. The product of these
vectors along the string is matched for the sequential passage of the whole string.

* `productVec`: the product vector of a word.
* `productVec_matched`: the matched identity of the word from those of its letters.
* `productVec_comatched`, `comatched_of_matched_star`: the costate form, for the seed tail strip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix

variable {K : Type} [CommRing K]

section Placed

variable {q : ℕ} {P : Presentation q q} {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ}

end Placed

section OwnSquare

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **The blocks of a word are self-adjoint** (Theorem 14.1): `conj(h^W_{j i}(a, b)) = h^W_{j i}(b, a)`. -/
theorem wordBlock_star (M : MagicBlocks dim letters n h) :
    ∀ (W : Word), MagicBlocks.OnWord letters W → ∀ (j i : ℕ) (a b : List ℕ),
      star (wordBlock n h W j i a b) = wordBlock n h W j i b a
  | [], _, j, i, a, b => by
      cases a <;> cases b <;> simp [wordBlock]
      all_goals (split_ifs <;> simp)
  | x :: W, old, j, i, a, b => by
      have hx : x.1 ∈ letters := old x List.mem_cons_self
      have hW : MagicBlocks.OnWord letters W := fun y hy => old y (List.mem_cons_of_mem x hy)
      rcases a with _ | ⟨a', y'⟩ <;> rcases b with _ | ⟨b', y⟩ <;> simp only [wordBlock, star_zero]
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul', M.selfAdjoint x hx, wordBlock_star M W hW]

end OwnSquare

end SymPlGH.Record.Direct
