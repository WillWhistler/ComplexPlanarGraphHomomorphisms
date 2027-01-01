module

public import SymPlGH.Paper.Section46WeightedBip
public import SymPlGH.Paper.Section46WeightedCharacters
public import SymPlGH.Paper.Section46WeightedGenerate
public import SymPlGH.Paper.Section46WeightedReversion
public import SymPlGH.Paper.Section46WeightedSlices
public import SymPlGH.Paper.Section46WeightedSwap
public import SymPlGH.Paper.Section46WeightedCompress
public import SymPlGH.Paper.Section46WeightedSandwich
public import SymPlGH.Paper.Section46MatchgateCyclesStep2Products

/-!
# The weighted obstruction for the order-eight example of Section 46.4
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {h k l n : ℕ}

open Clifford

/-- All compressed letter matrices on one minimal image have a common trace-preserving
reversal. No invertibility is required on the original ambient space. -/
theorem compression_reversible (A : Fin k → Transfer l) (hA : ∀ i, A i ∈ matchgateClass l)
    {P : Transfer l} (hP : P ∈ matchgateClass l)
    (J : Matrix (Finset (Fin l)) (Fin n) ℂ) (D : Matrix (Fin n) (Finset (Fin l)) ℂ)
    (hDJ : D * J = 1) (hr : J * D * P = P)
    (hq : ∃ Q : Matrix (Finset (Fin l)) (Fin n) ℂ, P * Q = J)
    (hunit : ∀ i, IsUnit (D * (P * A i * P) * J)) :
    Nonempty (Reversible (fun i => D * (P * A i * P) * J)) := by
  obtain ⟨ha, ⟨Z,hZ,hodd⟩, hn⟩ := restrictedLambda_slices hP hDJ hr hq
  have hgen := ptr_generate_of_flip
    (flip_descends hDJ (restrictedLambda_intertwine hP hr hq) (flipMatrix_mem_adjoin l))
  obtain ⟨τ, h1, hm, ht, hf⟩ := exists_reversion _ hgen ha Z hZ hodd
  choose κ hκ using fun i => hf _ (hunit i) (hn (A i) (hA i) (hunit i))
  exact ⟨⟨τ, h1, hm, ht, κ, hκ⟩⟩

/-- On `k` concentric rows the letter `i` has nine steps at row `i` and eight on every
other row. After dividing out the common factor per sector, some nonempty cyclic word
has a value different from the weighted trace, whatever the complex coefficients, bit
widths and matchgate transfers. -/
theorem no_weighted_c8_transfers (hk : 2 * 8^h < k)
    (c : Fin h → ℂ) (l : Fin h → ℕ)
    (A : ∀ g, Fin k → Transfer (l g)) (hA : ∀ g i, A g i ∈ matchgateClass (l g)) :
    ∃ w : List (Fin k), w ≠ [] ∧ (∑ g, c g * (w.map (A g)).prod.trace) ≠ rowTarget w := by
  by_contra! he
  obtain ⟨u, _, hu, hcu⟩ := exists_minimal_compression (by omega : 0 < k)
    (fun g => Finset (Fin (l g))) A
  let P (g : Fin h) := (u.map (A g)).prod
  have hP (g : Fin h) : P g ∈ matchgateClass (l g) := by
    apply list_prod_mem_matchgateClass_of_forall
    intro X hX
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hX
    exact hA g i
  dsimp only at hcu
  choose n J D hcomp using hcu
  let B := fun g i => D g * (P g * A g i * P g) * J g
  have hR (g : Fin h) : Nonempty (Reversible (B g)) := by
    obtain ⟨hDJ, hr, hq, hunit⟩ := hcomp g
    exact compression_reversible (A g) (hA g) (hP g) (J g) (D g) hDJ hr hq hunit
  exact no_reversible_words hk c B (fun g => Classical.choice (hR g))
    (sandwich_trace c A he u hu n J D (fun g => (hcomp g).2.1))

end SymPlGH.Paper.MatchgateCycles.Weighted

