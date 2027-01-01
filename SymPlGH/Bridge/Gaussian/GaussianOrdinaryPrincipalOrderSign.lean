module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalOrder
public import SymPlGH.Core.GaussianModePermutationSign
public import SymPlGH.Core.OddPhaseMap

/-!
# Sign of the actual ordinary principal mode permutation

The concrete compiler permutation identifies vertex-interleaved
numeric labels with increasing complementary principal rows. Its
sign is the inversion phase of that actual numeric word. Comparing
this numeric rank with the compressed rank in the public Koszul
calculation is a separate, explicit order comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Statement.OddInversions
open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

/-- The odd phase of a list depends only on the ranks of its entries. -/
theorem ordinaryListOddPhase_ofFn_rank_congr
    {α β : Type} {n : ℕ}
    (first : Fin n → α) (second : Fin n → β)
    (first_rank : α → ℕ) (secondRank : β → ℕ)
    (hrank : ∀ i, first_rank (first i) =
      secondRank (second i)) :
    listOddPhase (fun _ : α => true) first_rank
        (List.ofFn first) =
      listOddPhase (fun _ : β => true) secondRank
        (List.ofFn second) := by
  calc
    _ = listOddPhase (fun _ : ℕ => true) id
          ((List.ofFn first).map first_rank) := by
      simpa using (listOddPhase_map first_rank
        (fun _ : ℕ => true) id (List.ofFn first)).symm
    _ = listOddPhase (fun _ : ℕ => true) id
          (List.ofFn (fun i => first_rank (first i))) := by
      simp [List.map_ofFn, Function.comp_def]
    _ = listOddPhase (fun _ : ℕ => true) id
          (List.ofFn (fun i => secondRank (second i))) := by
      have hfun : (fun i : Fin n => first_rank (first i)) =
          (fun i : Fin n => secondRank (second i)) :=
        funext hrank
      rw [hfun]
    _ = listOddPhase (fun _ : ℕ => true) id
          ((List.ofFn second).map secondRank) := by
      simp [List.map_ofFn, Function.comp_def]
    _ = _ := by
      simpa using (listOddPhase_map secondRank
        (fun _ : ℕ => true) id (List.ofFn second))

end SymPlGH.Bridge.Gaussian
