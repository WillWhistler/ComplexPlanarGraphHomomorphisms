module

public import SymPlGH.Paper.Section14CompositeInsert

/-!
# The length of the front after a cup is inserted (Lemma 14.36)

Inserting a cup into a disc, or into the body of a local construction, adds both legs of the cup to the front, whether
or not the prescribed order of the new front is realised (`Disc.front_length_insertCup_uncond`,
`Body.front_length_insertCup_uncond`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

mutual
/-- Inserting a cup adds both of its legs to the front, even at a position
where the prescribed order of the new front need not be realised. -/
theorem Disc.front_length_insertCup_uncond (K : Kinds W A) :
    ∀ (Δ : Disc W A) (n : ℕ) (X : List W),
      (Disc.front K (Disc.insertCup K Δ n X)).length = (Disc.front K Δ).length + 2 * X.length
  | .local p lam b, n, X => by
      have ih := Body.front_length_insertCup_uncond K b n X
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.front, Body.front, List.length_append, List.length_nil, len_dualStr] <;> omega
  | .wrap p Y chi d, n, X => by
      have ih := Disc.front_length_insertCup_uncond K d (n - Y.length) X
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.front, Body.front, List.length_append, List.length_nil, len_dualStr] <;> omega
  | .bend Y, n, X => by
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.front, Body.front, List.length_append, List.length_nil, len_dualStr] <;> omega
  | .pairing d L Y R pp, n, X => by
      unfold Disc.insertCup
      split_ifs <;>
        simp only [Disc.front, Body.front, List.length_append, List.length_nil, len_dualStr,
          List.length_take, List.length_drop] <;> omega
  | .bendFront q d Y, n, X => by
      have ih := Disc.front_length_insertCup_uncond K d n X
      unfold Disc.insertCup
      split_ifs <;> simp only [Disc.front, Body.front, List.length_append, List.length_nil, len_dualStr] <;> omega

/-- The same length law for the body of a local construction. -/
theorem Body.front_length_insertCup_uncond (K : Kinds W A) :
    ∀ (b : Body W A) (n : ℕ) (X : List W),
      (Body.front K (Body.insertCup K b n X)).length = (Body.front K b).length + 2 * X.length
  | .nil, _, X => by
      simp only [Body.insertCup, Disc.front, Body.front, List.length_append, List.length_nil, len_dualStr]
      omega
  | .disc d r, n, X => by
      unfold Body.insertCup
      split_ifs
      · rw [Body.front, Body.front, List.length_append, List.length_append,
          Disc.front_length_insertCup_uncond K d n X]
        omega
      · rw [Body.front, Body.front, List.length_append, List.length_append,
          Body.front_length_insertCup_uncond K r _ X]
        omega
  | .leg w r, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp only [Body.front, Disc.front, List.length_append, len_dualStr, List.length_take, List.length_drop]
        omega
      · rw [Body.front, Body.front, List.length_append, List.length_append,
          Body.front_length_insertCup_uncond K r _ X]
        omega
end


end SymPlGH.Paper.Section14Composite
