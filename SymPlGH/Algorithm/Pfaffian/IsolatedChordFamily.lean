module

public import SymPlGH.Algorithm.Pfaffian.IsolatedChordPrincipalMinor

/-!
# Removing a family of forced unit chords

The sign depends only on the occupied support and chord positions.
The upper endpoint of a forced chord may have arbitrary other entries.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section
open scoped Classical

/-- Removing a family of isolated chords with unit entries from the support changes the Pfaffian by a
    fixed nonzero factor. -/
theorem pfaffianSet_exists_isolatedChordFactor
    {V K : Type} [LinearOrder V] [Field K] [CharZero K]
    (sources support : Finset V) (mate : V → V)
    (source_mem : ∀ a ∈ sources, a ∈ support)
    (mate_mem : ∀ a ∈ sources, mate a ∈ support)
    (ordered : ∀ a ∈ sources, a < mate a)
    (separated : ∀ a ∈ sources, ∀ b ∈ sources, a ≠ mate b)
    (mate_injective : ∀ a ∈ sources, ∀ b ∈ sources, mate a = mate b → a = b)
    (even : Even support.card) :
    ∃ factor : K, factor ≠ 0 ∧ ∀ (A : V → V → K)
      (_ : ∀ i j, A j i = -A i j)
      (_ : ∀ a ∈ sources, A a (mate a) = 1)
      (_ : ∀ a ∈ sources, ∀ x ∈ support, x ≠ mate a → A a x = 0),
      pfaffianSet A support =
        factor * pfaffianSet A (support \ (sources ∪ sources.image mate)) := by
  induction sources using Finset.induction_on generalizing support with
  | empty =>
      exact ⟨1, one_ne_zero, by simp⟩
  | @insert a sources fresh ih =>
      have a_mem := source_mem a (Finset.mem_insert_self _ _)
      have mate_a_mem := mate_mem a (Finset.mem_insert_self _ _)
      have a_lt := ordered a (Finset.mem_insert_self _ _)
      have mate_a_after : mate a ∈ support.erase a :=
        Finset.mem_erase.mpr ⟨(ne_of_lt a_lt).symm, mate_a_mem⟩
      let rest := (support.erase a).erase (mate a)
      have rest_insert : insert a (insert (mate a) rest) = support := by
        rw [Finset.insert_erase mate_a_after, Finset.insert_erase a_mem]
      have a_absent : a ∉ rest := fun h =>
        (Finset.notMem_erase _ _) (Finset.mem_erase.mp h).2
      have mate_a_absent : mate a ∉ rest := Finset.notMem_erase _ _
      have rest_subset : rest ⊆ support := (Finset.erase_subset _ _).trans
        (Finset.erase_subset _ _)
      have rest_size : rest.card + 2 = support.card := by
        have positive := Finset.card_pos.mpr ⟨_, mate_a_after⟩
        rw [Finset.card_erase_of_mem a_mem] at positive
        unfold rest
        rw [Finset.card_erase_of_mem mate_a_after, Finset.card_erase_of_mem a_mem]
        omega
      obtain ⟨pairs, pair_size⟩ := even
      have rest_even : rest.card = 2 * (pairs - 1) := by omega
      have source_rest : ∀ x ∈ sources, x ∈ rest := by
        intro x hx
        have x_all : x ∈ insert a sources := Finset.mem_insert_of_mem hx
        exact Finset.mem_erase.mpr
          ⟨separated x x_all a (Finset.mem_insert_self _ _),
            Finset.mem_erase.mpr
              ⟨fun eq => fresh (eq ▸ hx), source_mem x x_all⟩⟩
      have mate_rest : ∀ x ∈ sources, mate x ∈ rest := by
        intro x hx
        have x_all : x ∈ insert a sources := Finset.mem_insert_of_mem hx
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro eq
          have same := mate_injective x x_all a (Finset.mem_insert_self _ _) eq
          exact fresh (same ▸ hx)
        · exact Finset.mem_erase.mpr
            ⟨(separated a (Finset.mem_insert_self _ _) x x_all).symm, mate_mem x x_all⟩
      obtain ⟨factor, factor_ne, factor_eq⟩ := ih rest source_rest mate_rest
        (fun x hx => ordered x (Finset.mem_insert_of_mem hx))
        (fun x hx y hy => separated x (Finset.mem_insert_of_mem hx)
          y (Finset.mem_insert_of_mem hy))
        (fun x hx y hy => mate_injective x (Finset.mem_insert_of_mem hx)
          y (Finset.mem_insert_of_mem hy)) ⟨pairs - 1, by omega⟩
      let sign : K := (-1 : K) ^ (rest.filter (fun x => a < x ∧ x < mate a)).card
      refine ⟨sign * factor, mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        factor_ne, ?_⟩
      intro A skew unitEdges isolated
      have unit_a := unitEdges a (Finset.mem_insert_self _ _)
      have zero_a (x : V) (hx : x ∈ rest) : A a x = 0 :=
        isolated a (Finset.mem_insert_self _ _) x (rest_subset hx) (Finset.mem_erase.mp hx).1
      have residual :
          rest \ (sources ∪ sources.image mate) =
            support \ (insert a sources ∪ (insert a sources).image mate) := by
        ext x
        simp only [rest, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
          Finset.image_insert]
        tauto
      calc
        pfaffianSet A support = sign * pfaffianSet A rest := by
          rw [← rest_insert, pfaffianSet_isolatedChord A skew rest rest_even a (mate a)
            a_absent mate_a_absent a_lt zero_a, unit_a, mul_one]
        _ = sign * (factor * pfaffianSet A (rest \ (sources ∪ sources.image mate))) := by
          rw [factor_eq A skew
            (fun x hx => unitEdges x (Finset.mem_insert_of_mem hx))
            (fun x hx y hy => isolated x (Finset.mem_insert_of_mem hx) y (rest_subset hy))]
        _ = _ := by rw [residual, mul_assoc]

end

end SymPlGH.Algorithm.Pfaffian
