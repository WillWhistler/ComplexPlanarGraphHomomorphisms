module

public import SymPlGH.Paper.Section20RaisedMagnitudes
public import SymPlGH.Paper.Section20WithoutMagnitudesProfileLaw

/-!
# Lemma 20.4: the value of the block without magnitudes, at every power of the magnitudes

`lemma_20_4`: **Lemma 20.4**, all of it. If the profile law holds then, for admissible
multiplicities and every integer `a` (in particular every `a ≥ 1`),
`Z_{B^(a)}(G) = ∏_v r_a(deg v) · Z_{B̂^(a)}(G)` on every bipartite multigraph with named sides
(with the factor of the rows at the left vertices and that of the columns at the right
vertices), and for a symmetric block on every multigraph; for `a = 1` the matrices `B^(1)`,
`B̂^(1)` are `B`, `B̂` and `r_1` is the factor of the lemma. And the problem of `B` reduces to
that of `B̂` with one question on the same graph, the bipartite problem for a block with named
sides, `Pl-GH(B)` to `Pl-GH(B̂)` for a nonbipartite block; so the problem of `B` is in FP if that
of `B̂` is.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure PlanarCounting.Statement SymPlGH.Paper.Procedure
open scoped BigOperators

/-- `φ_1` is the identity: `B^(1) = B`. -/
theorem raisedTable_one {X Y : Type} (A : X → Y → ℂ) : raisedTable 1 A = A := by
  funext x y
  unfold raisedTable raise
  by_cases h : A x y = 0
  · simp [h]
  · have : (‖A x y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp

/-- **Lemma 20.4 (the value of the block without magnitudes).** The identity for `B^(a)` and
`B̂^(a)` at every `a`, for a block with two named sides on every bipartite multigraph and for a
symmetric block on every multigraph (at `a = 1` the identity for `B` and `B̂`,
`raisedTable_one`); and the reduction with one question on the same graph, with the transfer of
FP, for a nonbipartite block and for the bipartite problem. -/
theorem lemma_20_4_core :
    (∀ {l r : ℕ} {B : Fin l → Fin r → ℂ} {V W E : Type} [Fintype V] [DecidableEq V] [Fintype W]
      [DecidableEq W] [Fintype E], 0 < l → 0 < r → IsPurifiedTable B → RowProfileLaw B →
      RowProfileLaw (transposeTable B) → ∀ {n n' : ℝ → ℕ}, Admissible B n →
      Admissible (transposeTable B) n' → ∀ (a : ℕ) (left : E → V) (right : E → W),
      bipartiteValue (raisedTable a B) left right =
        (∏ v, localFactorRaised B n a (degree left v)) *
          (∏ w, localFactorRaised (transposeTable B) n' a (degree right w)) *
            bipartiteValue (raisedTable a (withoutMagnitudes B n n')) left right) ∧
    (∀ {l : ℕ} {B : Fin l → Fin l → ℂ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E],
      0 < l → IsPurifiedTable B → (∀ x y, B x y = B y x) → RowProfileLaw B →
      ∀ {n : ℝ → ℕ}, Admissible B n → ∀ (a : ℕ) (G : MultiGraph V E),
      graphValue (raisedTable a B) G =
        (∏ v, localFactorRaised B n a (graphDegree G v)) *
          graphValue (raisedTable a (symmetricWithoutMagnitudes B n)) G) ∧
    type_of% @SymPlGH.Paper.WithoutMagnitudesProfileLaw.lemma20_4_nonbipartite_of_laws ∧
    type_of% @SymPlGH.Paper.WithoutMagnitudesProfileLaw.lemma20_4_bipartite_of_laws :=
  ⟨fun hl hr pure lawL lawR _ _ adm adm' a left right =>
      bipartiteValue_raised_eq_prod hl hr pure lawL lawR adm adm' a left right,
    fun hl pure symm law _ adm a G => graphValue_raised_eq_prod hl pure symm law adm a G,
    @SymPlGH.Paper.WithoutMagnitudesProfileLaw.lemma20_4_nonbipartite_of_laws,
    @SymPlGH.Paper.WithoutMagnitudesProfileLaw.lemma20_4_bipartite_of_laws⟩

end SymPlGH.Paper.Magnitudes
