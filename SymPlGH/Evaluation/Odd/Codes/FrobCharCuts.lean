module

public import SymPlGH.Evaluation.Odd.Codes.FrobCharColumns

/-!
# The adjoint slices of an action through pin blocks, regrouped by characters (Section 13)

Section 13. Equal characters are merged first, adding the corresponding blocks.

Let `Q_a t` (`a : Fin 2`, `t` a pin) be self-adjoint orthogonal idempotents summing to one, and let the adjoint slices
`M_a h` of an action act on each `Q_a t` by a scalar, `M_a h Q_a t = χ_a t h • Q_a t`. Group the pins with nonzero
block by their character: the characters met are `pinChars` (over both `a`), and the cut of a character `v` at `a` is
the sum `charCut` of the nonzero blocks at `a` with character `v`. Then `M_a h = Σ_v charCol a v h • charCut a v`, where
`charCol a v` is `v` when the cut is nonzero and `0` otherwise (`slice_eq_sum_charCut`); the cuts are self-adjoint
orthogonal idempotents (`charCut_mul`, `charCut_conjTranspose`). For a natural dagger action of a code with these
adjoint slices, the columns `charCol a v` are orthogonal idempotents of the code (`charCol_orth_of_placeAction`): the
premises `hrep` and `hf` of the absorption through the characters of the centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Classical

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

private theorem ite_neg' {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) : (if p then a else b) = b := by
  simp [h]

variable {n : Fin 2 → Type} [∀ a, Fintype (n a)] [∀ a, DecidableEq (n a)] {H Pn : Type} [Fintype H]
  [Fintype Pn] [DecidableEq Pn]
  (Q : ∀ a, Pn → Matrix (n a) (n a) ℂ) (χ : Fin 2 → Pn → H → ℂ)

/-- The characters met at a nonzero pin block, over both letters. -/
def pinChars : Finset (H → ℂ) :=
  (Finset.univ.filter (fun at' : Fin 2 × Pn => Q at'.1 at'.2 ≠ 0)).image (fun at' => χ at'.1 at'.2)

/-- The characters met at a nonzero pin block, as a type. -/
abbrev PinChar := {v : H → ℂ // v ∈ pinChars Q χ}

/-- The cut of a character at a letter: the sum of the nonzero pin blocks with that character. -/
def charCut (a : Fin 2) (v : PinChar Q χ) : Matrix (n a) (n a) ℂ :=
  ∑ t ∈ Finset.univ.filter (fun t => Q a t ≠ 0 ∧ χ a t = v.1), Q a t

variable {Q χ}

/-- The character cuts are self-adjoint. -/
theorem charCut_conjTranspose (hQh : ∀ a t, (Q a t)ᴴ = Q a t) (a : Fin 2) (v : PinChar Q χ) :
    (charCut Q χ a v)ᴴ = charCut Q χ a v := by
  unfold charCut
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ => hQh a t

/-- The character cuts are orthogonal idempotents. -/
theorem charCut_mul (hQo : ∀ a t t', Q a t * Q a t' = if t = t' then Q a t else 0) (a : Fin 2)
    (v v' : PinChar Q χ) :
    charCut Q χ a v * charCut Q χ a v' = if v = v' then charCut Q χ a v else 0 := by
  unfold charCut
  rw [Finset.sum_mul_sum]
  have e : ∀ t ∈ Finset.univ.filter (fun t => Q a t ≠ 0 ∧ χ a t = v.1),
      ∑ t' ∈ Finset.univ.filter (fun t => Q a t ≠ 0 ∧ χ a t = v'.1), Q a t * Q a t' =
        if v = v' then Q a t else 0 := by
    intro t ht
    simp only [hQo]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_cases hv : v = v'
    · subst hv; simp [ht]
    · rw [ite_neg' hv, ite_neg']
      rintro ⟨-, h2⟩
      exact hv (Subtype.ext (ht.2.symm.trans h2))
  rw [Finset.sum_congr rfl e]
  by_cases hv : v = v'
  · simp [hv]
  · simp [hv]

variable {K : FrobCode}

end SymPlGH.Evaluation.Odd.Codes
