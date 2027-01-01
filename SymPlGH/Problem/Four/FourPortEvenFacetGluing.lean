module

public import SymPlGH.Problem.Four.FourPortFacetScales
public import SymPlGH.Problem.Four.FourPortParitySectors

/-!
# Even words witness the facet cocycle

Every proper partial assignment extends to an even word. A nonzero
even entry at a common face detects each reciprocal or triangle law.
-/

@[expose] public section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open scoped Classical

private theorem fourPortOdd_flip_one (s : Cube 4) (j : Fin 4) :
    fourPortOdd (PlanarHom.Boolean.flip s j) = !fourPortOdd s := by
  have signs : Function.Injective (bitSign (K := ℚ)) := by
    intro a b same
    cases a <;> cases b <;> simp_all [bitSign] <;> norm_num at same
  apply signs
  simp only [bitSign_not, ← bitSetSign_fourPortOdd, bitSetSign_flip, Finset.mem_univ, ite_true,
    neg_one_mul]

/-- A partial even four-port word extends to an even word. -/
theorem exists_evenFourPortWord_of_partial (fixed : Finset (Fin 4)) (proper : fixed.card < 4)
    (word : Cube 4) :
    ∃ s : FourPortParityWord false, ∀ j ∈ fixed, s.val j = word j := by
  have small : fixed.card < (Finset.univ : Finset (Fin 4)).card := by simpa using proper
  obtain ⟨j,_,free⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  cases parity : fourPortOdd word
  · exact ⟨⟨word,parity⟩,fun _ _ => rfl⟩
  · refine ⟨⟨PlanarHom.Boolean.flip word j,by rw [fourPortOdd_flip_one,parity]; rfl⟩,?_⟩
    intro k belongs
    exact PlanarHom.Boolean.flip_apply_ne word j k (fun same => free (same ▸ belongs))

/-- Two distinct four-port facets share an even word. -/
theorem exists_evenEdgeOverlap (a b : FourPortFacet) (hab : a.1 ≠ b.1) :
    ∃ s : FourPortParityWord false, s.val a.1 = a.2 ∧ s.val b.1 = b.2 := by
  let fixed : Finset (Fin 4) := {a.1,b.1}
  let pins (j : Fin 4) := if j = a.1 then a.2 else b.2
  have proper : fixed.card < 4 := by simp [fixed,Finset.card_insert_of_notMem,hab]
  obtain ⟨s,read⟩ := exists_evenFourPortWord_of_partial fixed proper pins
  exact ⟨s,by simpa [fixed,pins] using read a.1 (by simp [fixed]),
    by simpa [fixed,pins,hab.symm] using read b.1 (by simp [fixed])⟩

end SymPlGH.SheetSelector
