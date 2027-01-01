module

public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Source.Map.MapNumberedPermutations
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
public import PlanarHom.RotationRowsHereditaryEuler

/-!
# An incidence alignment from numbered rotation rows

Explicit flag numbers identify both permutations of the graph.
The alignment still uses the full graph carrier, so a vertex with no
incident flag remains in the graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.EdgeOccurrenceAlignment

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open SymPlGH.Algorithm.Pfaffian

variable {V E : Type} {G : MultiGraph V E} {n : ℕ}
  [DecidableEq (Dart E)]
  (rows : RotationRows G) (number : Dart E ≃ Fin n)

/-- The original row permutation and edge reversal in the supplied
address space. -/
abbrev numberedRotationMap : MapCode :=
  ofNumberedPermutations number rows.rotation (reversePerm E)

/-- The map built from numbered rotation rows is well formed. -/
theorem numberedRotationMap_wellFormed : (numberedRotationMap rows number).WellFormed := by
  apply ofNumberedPermutations_wellFormed
  · rintro ⟨e,b⟩
    cases b <;> rfl
  · rintro ⟨e,b⟩ equal
    have impossible := congrArg Prod.snd equal
    cases b <;> contradiction

variable [Fintype E] [Fintype V] in
/-- The numbering gives the source-labeled dart and both actual
vertex incidences, using the reversal of the rotation convention. -/
def ofNumberedRotationRows :
    EdgeOccurrenceAlignment (numberedRotationMap rows number)
      (numberedRotationMap_wellFormed rows number) G := by
  let out := numberedRotationMap rows number
  let valid := numberedRotationMap_wellFormed rows number
  let read := number.symm.trans (reversePerm E)
  have atFlag (d : Dart E) : read (number d) = reversePerm E d := by
    simp only [read,Equiv.trans_apply,Equiv.symm_apply_apply]
  have turns (d : Dart E) :
      number (rows.rotation d) = out.rotationPermutation valid (number d) := by
    rw [MapCode.rotationPermutation_apply]
    exact (ofNumberedPermutations_rotation number rows.rotation (reversePerm E) d).symm
  have atHost (d : Dart E) : G.dartVertex (reversePerm E d) = (G.dartPair d).1 := by
    rcases d with ⟨e,b⟩
    cases b <;> rfl
  refine ⟨read,?_,?_⟩
  · intro a
    obtain ⟨d,rfl⟩ := number.surjective a
    change read (out.pairing (number d)) = ((read (number d)).1, !(read (number d)).2)
    rw [show out.pairing (number d) = number (reversePerm E d) from
      ofNumberedPermutations_pairing _ _ _ _,atFlag,atFlag]
    rfl
  · intro a b
    obtain ⟨d,rfl⟩ := number.surjective a
    obtain ⟨e,rfl⟩ := number.surjective b
    change (out.rotationPermutation valid).SameCycle (number d) (number e) ↔
      G.dartVertex (read (number d)) = G.dartVertex (read (number e))
    rw [← SymPlGH.Source.Permutation.sameCycle_congr number turns,atFlag,atFlag,atHost,atHost]
    exact rows.sameCycle_iff_host d e

variable [Fintype E] [Fintype V] in
/-- The alignment built from numbered rotation rows has the given rotation dart numbering. -/
@[simp] theorem ofNumberedRotationRows_rotationDartNumber :
    (ofNumberedRotationRows rows number).rotationDartNumber = number := by
  apply Equiv.ext
  intro d
  change number ((reversePerm E).symm (reversePerm E d)) = number d
  rw [Equiv.symm_apply_apply]

end SymPlGH.Source.MapCode.EdgeOccurrenceAlignment
