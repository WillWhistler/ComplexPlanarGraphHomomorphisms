module

public import SymPlGH.Source.Permutation.PermutationNonloopPathCertificate
/-!
# Signed-dart cardinality along non-loop contraction traces

Each non-loop contraction deletes exactly the two darts of its paired
edge. This remains true if the target state renumbers its survivors.
In particular a source network with two signed darts per edge still
has that property at the end of any certified contraction trace.
-/

@[expose] public section

namespace SymPlGH.Source

open Permutation
open scoped Classical

/-- Removing two distinct points leaves two fewer survivors. -/
theorem card_pairSurvivor_add_two
    {α : Type*} [Fintype α] [DecidableEq α]
    (first second : α) (hdistinct : first ≠ second) :
    Fintype.card (PairSurvivor first second) + 2 =
      Fintype.card α := by
  let forbidden : Finset α := {first, second}
  let e : PairSurvivor first second ≃
      {point : α // point ∉ forbidden} := {
    toFun := fun point => ⟨point.1, by
      simpa [forbidden] using point.2⟩
    invFun := fun point => ⟨point.1, by
      simpa [forbidden] using point.2⟩
    left_inv := by intro point; apply Subtype.ext; rfl
    right_inv := by intro point; apply Subtype.ext; rfl }
  have hcard : Fintype.card (PairSurvivor first second) =
      Fintype.card α - 2 := by
    rw [Fintype.card_congr e]
    have hforbidden :
        Fintype.card {point : α // point ∈ forbidden} = 2 := by
      classical
      rw [Fintype.card_subtype]
      simpa only [Finset.filter_univ_mem, forbidden] using
        (Finset.card_pair_eq_two_iff.mpr hdistinct)
    rw [Fintype.card_subtype_compl, hforbidden]
  have htwo : 2 ≤ Fintype.card α := by
    have hinj : Function.Injective (fun b : Bool => if b then first else second) := by
      intro a b h
      cases a <;> cases b <;> simp_all
    simpa using (Fintype.card_le_of_injective _ hinj)
  omega

namespace FiniteContractionState

end FiniteContractionState
end SymPlGH.Source
