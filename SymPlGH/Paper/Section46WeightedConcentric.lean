module

public import SymPlGH.Paper.Section46WeightedSector
public import SymPlGH.Paper.Section46WeightedRaw

/-!
# Fixed complex linear combinations on the two families of concentric plane graphs
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

variable {h : ℕ}

/-- For any fixed complex coefficients and signatures there is a nonempty mixed
cycle of sectors on `t+2` rows with an incorrect value for `C₈`. The path in row
`i` of sector `i` has length nine, with length eight on the other rows.
Both readings of the edge joins are allowed independently per summand. -/
theorem no_c8_sector_sum (t : ℕ) (ht : 2 * 8^h < t+2) (c : Fin h → ℂ)
    (l : Fin h → ℕ) (G : ∀ g, SectorData (l g)) :
    ∃ w : List (Fin (t+2)), w ≠ [] ∧
      (∑ g, c g * (w.map (fun i =>
        (G g).transfer (fun j => if j = i.val then 8 else 7) t)).prod.trace) ≠ rawRowTarget w :=
  no_weighted_c8_raw ht c (fun g => (t+2) * l g)
    (fun g i => (G g).transfer (fun j => if j = i.val then 8 else 7) t)
    (fun g i => (G g).transfer_mem (fun j => if j = i.val then 8 else 7) t)

/-- For the bipartite example the sectors have two steps on every row. For any
fixed complex coefficients and signatures some cyclic repetition has an incorrect value. -/
theorem no_bip_sector_sum (c : Fin h → ℂ) (l : Fin h → ℕ) (hl : ∀ g, 1 ≤ l g)
    (G : ∀ g, SectorData (l g)) :
    ∃ t : ℕ, ∃ p ≥ 2, (∑ g, c g * (((G g).transfer (fun _ => 1) t) ^ p).trace) ≠
      2 * 12 ^ (t+2) * ((48 : ℂ) ^ (t+2)) ^ (p : ℕ) := by
  obtain ⟨k, hk, p, hp, hne⟩ := no_weighted_bip_transfers c
    (fun k g => (k-2+2) * l g)
    (fun k _ g => Nat.mul_pos (by omega : 0 < k-2+2) (hl g))
    (fun k g => (G g).transfer (fun _ => 1) (k-2))
    (fun k _ g => (G g).transfer_mem _ (k-2))
  refine ⟨k-2, p, hp, ?_⟩
  simpa only [Nat.sub_add_cancel hk] using hne

end SymPlGH.Paper.MatchgateCycles.Weighted

