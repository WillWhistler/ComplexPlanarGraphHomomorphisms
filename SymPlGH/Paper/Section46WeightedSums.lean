module

public import SymPlGH.Paper.Section46WeightedConcentric
public import SymPlGH.Paper.Section46WeightedOrderEight
public import SymPlGH.Paper.Section46WeightedPaley

/-!
# Fixed linear combinations of matchgate contractions on concentric cycles
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix
open scoped Classical

open TensorPowerRank (paleyTwinnedDouble)

variable {h : ℕ}

/-- **Fixed complex linear combinations, order eight.** On `t+2` concentric cycles,
letter `i` specifies a sector whose outgoing paths have eight edges except for
the ninth edge in row `i`. Neighbouring marked vertices in the same sector have
four parallel edges. The two traces use respectively the contractions of the
given signatures and the original colour matrix on this same family. -/
theorem no_weighted_c8 (t : ℕ) (ht : 2 * 8^h < t+2) (c : Fin h → ℂ)
    (l : Fin h → ℕ) (G : ∀ g, SectorData (l g)) :
    ∃ w : List (Fin (t+2)), w ≠ [] ∧
      (∑ g, c g * (w.map (fun i =>
        (G g).transfer (fun j => if j = i.val then 8 else 7) t)).prod.trace) ≠
      (w.map c8Sector).prod.trace := by
  obtain ⟨w, hw, hne⟩ := no_c8_sector_sum t ht c l G
  exact ⟨w, hw, by rw [trace_spin_c8]; exact hne⟩

/-- **Fixed complex linear combinations, bipartite example.** There is a connected
concentric example with `t+2` rows and `p` sectors on which the contractions fail.
Each horizontal path has two edges and neighbouring marked vertices in a sector
are joined by four parallel edges. -/
theorem no_weighted_bip (c : Fin h → ℂ) (l : Fin h → ℕ) (hl : ∀ g, 1 ≤ l g)
    (G : ∀ g, SectorData (l g)) :
    ∃ t : ℕ, ∃ p : ℕ, 2 ≤ p ∧
      (∑ g, c g * (((G g).transfer (fun _ => 1) t) ^ p).trace) ≠
      ((spinSector (k := t+1) paleyTwinnedDouble (fun _ => 2)) ^ p).trace := by
  obtain ⟨t, p, hp, hne⟩ := no_bip_sector_sum c l hl G
  exact ⟨t, p, hp, by rw [trace_spin_bip _ _ hp]; exact hne⟩

end SymPlGH.Paper.MatchgateCycles.Weighted

