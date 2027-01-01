module

public import SymPlGH.Paper.Section46WeightedMoments
public import SymPlGH.Paper.Section46WeightedCount
public import SymPlGH.Paper.Section46MatchgateCyclesStep56Dense

/-!
# The weighted obstruction for the bipartite example of Section 46.4
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

/-- The transfer at width `l` of a sector of concentric cycles. The input and output
bits have the boundary reading of Lemma 46.7. -/
abbrev Transfer (l : ℕ) := Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ

/-- On `k` concentric rows with two steps per sector, the four radial edges force the
marked sides to alternate. There are two choices and each row on a chosen side contributes
`12 * 48^p`. No fixed linear combination of matchgate sector transfers has all these values.
The bit widths are even allowed to vary arbitrarily with `k`. -/
theorem no_weighted_bip_transfers {h : ℕ} (c : Fin h → ℂ)
    (l : ℕ → Fin h → ℕ) (hl : ∀ k ≥ 2, ∀ g, 1 ≤ l k g)
    (A : ∀ k g, Transfer (l k g)) (hA : ∀ k ≥ 2, ∀ g, A k g ∈ matchgateClass (l k g)) :
    ∃ k ≥ 2, ∃ p ≥ 2, (∑ g, c g * ((A k g) ^ p).trace) ≠
      2 * 12 ^ k * ((48 : ℂ) ^ k) ^ (p : ℕ) := by
  by_contra! he
  apply no_weighted_counts c (fun k g => (nonzeroSpectrum (A k g)).card)
  · intro k hk g
    have hp := productFormSpectrum_of_mem_matchgateClass (hl k hk g) (hA k hk g)
    rcases nonzeroSpectrum_of_productFormSpectrum hp with hz | ⟨m, _, b, hb, u, hu, hs⟩
    · left
      rw [hz, Multiset.card_zero]
    · right
      rw [hs]
      exact (powerOfTwoReciprocal_productMultiset hb hu).1
  · intro k hk
    exact weighted_mass c (A k) (μ := (48 : ℂ) ^ k) (by positivity) (he k hk)

end SymPlGH.Paper.MatchgateCycles.Weighted

