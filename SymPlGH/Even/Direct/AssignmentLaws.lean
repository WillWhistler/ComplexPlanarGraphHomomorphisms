module

public import SymPlGH.Even.Direct.PassageAlgebra

/-!
# Laws of the assignments of a word

See Section 14 (the composition sums over the assignments of the middle word, `sumOver`)
and Theorem 14.1 (the old letters keep their dimensions in the coupon table).

* `valid_pair`: an assignment of a word of two letters is a pair of indices below their dimensions;
* `sumOver_mul_right`: the sum over the assignments of a word commutes with the multiplication by a scalar on the
  right (with `sumOver_mul_left` of the program, the scalar on the left);
* `ReplayTable.valid_alphabet_of_old`: an assignment of a word of old letters valid for the dimensions of the old
  table is valid for the dimensions of the coupon table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A valid assignment of a two-letter word is a pair of indices below the dimensions of the two
letters. -/
theorem valid_pair {dim : ℕ → ℕ} {p r : Letter} {o : List ℕ} (h : Valid dim [p, r] o) :
    ∃ a j, o = [a, j] ∧ a < dim p.1 ∧ j < dim r.1 := by
  rcases h with _ | ⟨ha, _ | ⟨hj, h0⟩⟩
  rcases h0
  exact ⟨_, _, rfl, ha, hj⟩

/-- Summing over the assignments of a word commutes with right multiplication by a constant. -/
theorem sumOver_mul_right {K : Type} [CommRing K] {dim : ℕ → ℕ} (w : Word) (f : List ℕ → K) (c : K) :
    sumOver dim w (fun l => f l * c) = sumOver dim w f * c := by
  rw [mul_comm, ← sumOver_mul_left]
  exact sumOver_congr dim w fun l _ => mul_comm _ _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- An assignment valid for the old dimensions is valid for the dimensions of the alphabet. -/
theorem valid_alphabet_of_old {W : Word} (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) {l : List ℕ}
    (valid : Valid T.old.dim W l) : Valid T.alphabet.dim W l := by
  induction W generalizing l with
  | nil => cases valid; exact List.Forall₂.nil
  | cons x W ih =>
      cases valid with
      | cons hx hl =>
          refine List.Forall₂.cons ?_ (ih (fun a ha => old a (List.mem_cons_of_mem x ha)) hl)
          rw [T.dim_old (old x List.mem_cons_self)]
          exact hx

end ReplayTable

end SymPlGH.Record.Direct
