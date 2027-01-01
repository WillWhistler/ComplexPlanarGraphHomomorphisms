module

public import SymPlGH.Algorithm.Pfaffian.EdgeExpansion

/-!
# Distinct labelled edges in an ordered perfect matching

An ordered pairing representation cannot use a labelled edge twice: its
pairs occupy disjoint vertices and every edge has two distinct endpoints.
Thus its weight product can be transferred to the finite set of selected
edge identities. This is a step toward quotienting the ordered pairing
sum by the `2^m * m!` pair-ordering multiplicity.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

/-- An ordered perfect matching uses each labelled edge at most once. -/
theorem matchingChoice_injective {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice) :
    Function.Injective choice := by
  intro i j hij
  let edge := edges (choice i)
  have hi : edge.Fits (σ (blockFirst i)) (σ (blockSecond i)) :=
    hmatching i
  have hj : edge.Fits (σ (blockFirst j)) (σ (blockSecond j)) := by
    simpa only [edge, ← hij] using hmatching j
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · apply blockFirst_injective
    apply σ.injective
    exact hi.1.trans hj.1.symm
  · have hcross : blockFirst i = blockSecond j := by
      apply σ.injective
      exact hi.1.trans hj.2.symm
    exact False.elim ((blockFirst_ne_second i j) hcross)
  · have hcross : blockSecond i = blockFirst j := by
      apply σ.injective
      exact hi.2.trans hj.1.symm
    exact False.elim ((blockSecond_ne_first i j) hcross)
  · apply blockSecond_injective
    apply σ.injective
    exact hi.2.trans hj.2.symm

/-- The set of labelled edges used by one valid ordered matching. -/
def selectedEdges {m e : ℕ} (choice : Fin m → Fin e) :
    Finset (Fin e) :=
  Finset.univ.image choice

/-- The edge set of an ordered perfect matching on `2m` vertices has `m` edges. -/
theorem selectedEdges_card {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice) :
    (selectedEdges choice).card = m := by
  classical
  unfold selectedEdges
  rw [Finset.card_image_iff.mpr (fun _ _ _ _ hij =>
    matchingChoice_injective edges σ choice hmatching hij)]
  simp

/-- The ordered pair weight product is the same product over the selected
edge identities, including for parallel edges with distinct labels. -/
theorem matchingChoice_weight_prod {K : Type} [CommMonoid K]
    {m e : ℕ} (edges : Fin e → Edge K (2 * m))
    (σ : Equiv.Perm (Fin (2 * m))) (choice : Fin m → Fin e)
    (hmatching : IsMatchingChoice edges σ choice) :
    (∏ i : Fin m, (edges (choice i)).weight) =
      ∏ edge ∈ selectedEdges choice, (edges edge).weight := by
  classical
  unfold selectedEdges
  rw [Finset.prod_image]
  exact fun i _ j _ hij =>
    matchingChoice_injective edges σ choice hmatching hij

/-- The unsigned Pfaffian matching expansion as a sum of products over
distinct labelled edge identities. Normalization then counts the ordered
representations of each selected set. -/
theorem normalizedMatchingPartition_eq_selectedEdges_sum
    {K : Type} [Field K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    normalizedMatchingPartition edges =
      (2 ^ m * (Nat.factorial m : K))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * m)),
          ∑ choice : {choice : Fin m → Fin e //
              IsMatchingChoice edges σ choice},
            ∏ edge ∈ selectedEdges choice.val,
              (edges edge).weight := by
  classical
  unfold normalizedMatchingPartition
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro choice _
  exact matchingChoice_weight_prod edges σ choice.val choice.property

end SymPlGH.Algorithm.Pfaffian
