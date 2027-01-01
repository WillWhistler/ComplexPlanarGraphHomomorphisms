module

public import SymPlGH.Evaluation.Odd.Record.UnionIdxP

/-!
# The key of a word subdivision is the first key at its offset

Lemma 14.36, Section 14 (the word offsets).

The keys of the segment of the word tables are the sites of the word subdivisions of the visited cores, each core
closed by a key at the offset `0`. Where the offsets of the sites are distinct and positive (every island core begins
with its table, a word token, so every word subdivision inside it has a positive word offset), the first key at the
offset of a site is that site (`keyIxOf_site`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {H G : Type}

/-- **The first key at the offset of a site is the site**, when the site has a positive offset and keys at one
positive offset are one key (the keys at the offset `0` closing the cores are skipped). -/
theorem keyIxOf_site {keys : List (ℕ × H × G × ℕ)} {i : ℕ} (hi : i < keys.length) (hpos : keys[i].1 ≠ 0)
    (hdist : ∀ j (hj : j < keys.length), keys[j].1 ≠ 0 → keys[j].1 = keys[i].1 → j = i) :
    keyIxOf keys keys[i].1 = i := by
  refine keyIxOf_eq hi fun j hj he => ?_
  have hjk : j < keys.length := Nat.lt_trans hj hi
  rw [List.getD_eq_getElem _ _ hjk] at he
  exact absurd (hdist j hjk (he ▸ hpos) he) (Nat.ne_of_lt hj)

end SymPlGH.Evaluation.Odd.Record
