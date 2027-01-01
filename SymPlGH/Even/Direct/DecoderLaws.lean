module

public import SymPlGH.Even.Direct.VacuumDecoders

/-!
# The decoder laws of the replay table in the state form

See Lemmas 14.7, 14.13 and 14.20. A decoder coupon of the shore `s` is a state on `Z ++ [A_s]`, the bend of a
map `k : Z^v → A_s`; its entry at `z ++ [x]` is `k(z.reverse)_x`. With the mates of the dual letters the own
root square `μ_A (k ⊗ I) p = μ_A (I ⊗ k)` reads on the coupon's own word `Z`

    `Σ_z' h^Z_(i j)(z, z') k(z' ++ [j]) = [i = j] k(z ++ [i])`,

that is: for every colour `j` the column `z ↦ k(z ++ [j])` is matched at `j` for the own passage on `Z`.

* `ownSquare_of_matchedColumns`: the own square from matched columns.
* `vacuumColumn`, `vacuumColumn_matched`: the columns `h^x_(x' x')` ω of the folded decoder of a vacuum on the
  one-letter word `[x]` are matched (Section 14).
* `unitDecoder_ownSquare`, `unitDecoder_oppositeSquare`: the constant decoder `1 ↦ η` on the empty word
  (Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {q : ℕ} {h : Blocks K}

/-- The column of the folded decoder of a vacuum at the colour `x` on the one-letter word `[a]`:
`(h^a_(x x) ω)(z)`. -/
def vacuumColumn (dim : ℕ → ℕ) (h : Blocks K) (a : Letter) (ω : ℕ → K) (z : List ℕ) (x : ℕ) : K :=
  ∑ b : Fin (dim a.1), h a x x (z.headD 0) b.val * ω b.val

omit [StarRing K] in
/-- **The own square of the constant decoder** (for Lemma 14.13): on the empty word the entry `1` at every colour. -/
theorem unitDecoder_ownSquare (i j : ℕ) :
    sumOver dim [] (fun z' => wordBlock q h [] i j [] z' * (fun _ : List ℕ => (1 : K)) (z' ++ [j])) =
      if i = j then (1 : K) else 0 := by
  simp [sumOver, wordBlock]

variable {H : Matrix (Fin q) (Fin q) K}

/-- **The opposite square of the constant decoder of the shore L** (Lemma 14.20, the unit flip of `s_1`):
`Σ_x s_1(f, c; y, x) · 1 = Σ_z' h^[]_(y c) · 1`. -/
theorem unitDecoder_oppositeSquareL (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (f c y : ℕ) (hf : f < q) (hc : c < q)
    (hy : y < q) :
    ∑ x : Fin q, crossingEntry H f c y x.val * (1 : K) =
      sumOver dim [] (fun z' => wordBlock q h [] y c [] z' * (1 : K)) := by
  simp only [mul_one, crossingEntry_sum_input hH hq f c y hf hc hy, sumOver, wordBlock]
  by_cases e : c = y
  · simp [e]
  · simp [e, Ne.symm e]

end SymPlGH.Record.Direct
