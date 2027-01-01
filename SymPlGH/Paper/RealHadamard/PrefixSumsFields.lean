module

public import SymPlGH.Paper.RealHadamard.EulerRun

/-!
# Prefix sums of the core with scalar vertex fields

Section 49. After the odd coordinates are fixed, the remaining factor is
the sign Hadamard core `C` with scalar fields: at every vertex a weight that does not depend on
the colour. Such weights factor out of every prefix sum, so the prefix sums in reverse
elimination order are those of `EulerRun` times the product of the scalars
(`FlatState.LegalRun.sum_prefix_fields`). A weight that vanishes identically at one vertex
makes every prefix sum zero (`FlatState.LegalRun.sum_prefix_fields_eq_zero`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : MultiGraph V E} {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- **Prefix sums with scalar fields.** If the weight `W v` at every vertex is the scalar
`c v`, whatever the colour, then after a legal list of steps the prefix sum with the colours
`β` read on `R` is `∏ᵥ c v` times the prefix sum of the core. -/
theorem FlatState.LegalRun.sum_prefix_fields (hH : IsRealHadamard H)
    {ss : List (EulerStep V E)} (h : FlatState.LegalRun G FlatState.initial ss)
    {side : V → Bool} (hside : G.ProperSide side) (W : V → Fin q → ℤ) (c : V → ℤ)
    (hW : ∀ v a, W v a = c v)
    (R : Finset V) (hR : R ⊆ (FlatState.initial.run ss : FlatState V E).alive) (β : V → Fin q) :
    ∑ a ∈ Finset.univ.filter (fun a : V → Fin q => ∀ y ∈ R, a y = β y),
        (∏ v, W v (a v)) * ∏ e, sidedFactor H side a (G.src e) (G.dst e) =
      (∏ v, c v) * ((q : ℤ) ^ (FlatState.merges ss + FlatState.isolates ss) *
        ∑ a' ∈ Finset.univ.filter (fun a' : V → Fin q =>
            ∀ y, y ∉ (FlatState.initial.run ss : FlatState V E).alive \ R → a' y = β y),
          flatProduct G H side (FlatState.initial.run ss) a') := by
  rw [← h.sum_prefix hH hside R hR β, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hW]

omit [DecidableEq E] in
/-- A weight vanishing identically at one vertex makes every prefix sum zero. -/
theorem FlatState.LegalRun.sum_prefix_fields_eq_zero (W : V → Fin q → ℤ) {v₀ : V}
    (hW : ∀ a, W v₀ a = 0) (side : V → Bool) (P : (V → Fin q) → Prop) [DecidablePred P] :
    ∑ a ∈ Finset.univ.filter P,
        (∏ v, W v (a v)) * ∏ e, sidedFactor H side a (G.src e) (G.dst e) = 0 :=
  Finset.sum_eq_zero fun a _ => by
    rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (hW (a v₀)), zero_mul]

end SymPlGH.Paper.RealHadamard
