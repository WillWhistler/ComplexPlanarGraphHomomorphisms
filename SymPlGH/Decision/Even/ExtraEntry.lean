module

public import SymPlGH.Decision.Compile.Bal.Extra

/-!
# Selecting an entry by a further identity

Theorem 42.2 (the zero tests are required on those lists, with all pairs for the last
contraction of the output space): the pair tests of the even branch are identities between single entries of
unknown matrices. With literal unit columns `u` and `v`, the token list `u† X v` (`entryToks`)
evaluates to the `1 × 1` matrix holding the entry of `X` at the positions of the units
(`mres_entryToks`, `entryToks_apply`), so an identity `u† X v = u'† X' v'` of `Shape.extra` says that two
entries agree.
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Finset

/-- The tokens of `u† · X · v` for slots `u`, `X`, `v`. -/
def entryToks (ku kX kv : ℕ) : List MTok :=
  [(0, ku, 0), (4, 0, 0), (0, kX, 0), (2, 0, 0), (0, kv, 0), (2, 0, 0)]

/-- The entry tokens of `X` between unit slots evaluate to a `1 × 1` matrix. -/
theorem mres_entryToks (mat : ℕ → FM) (rows cols : ℕ → ℕ) {ku kX kv : ℕ}
    (hu : rows ku = rows kX) (hu₁ : cols ku = 1) (hv : rows kv = cols kX) (hv₁ : cols kv = 1) :
    mres (fOps mat) rows cols (entryToks ku kX kv) =
      some (1, 1, fmul 1 (cols kX) 1 (fmul 1 (rows kX) (cols kX) (fadj (rows kX) 1 (mat ku)) (mat kX))
        (mat kv)) := by
  simp [mres, entryToks, mstep, fOps, hu, hu₁, hv, hv₁]

/-- The unit column `e_a` of length `n`. -/
def unitCol (n a : ℕ) : FM := fun i j => if i = a ∧ i < n ∧ j = 0 then 1 else 0

/-- With unit columns, `u† X v` holds the entry `X a b`. -/
theorem entryToks_apply {r c a b : ℕ} (ha : a < r) (hb : b < c) (X : FM) :
    fmul 1 c 1 (fmul 1 r c (fadj r 1 (unitCol r a)) X) (unitCol c b) 0 0 = X a b := by
  simp only [fmul, fadj, unitCol, zero_lt_one, and_self, ite_true]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp [ha, hb]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_range.mpr ha) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

end SymPlGH.Decision.Even
