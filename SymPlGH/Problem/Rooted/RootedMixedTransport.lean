module

public import SymPlGH.Problem.Rooted.RootedFiniteSubset
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Rooted value transport through the mixed-code inverse

The inverse public graph has the identical one-label mixed code. The
transport lemma makes the dependent vertex and edge index changes
explicit before applying the public finite-rooted-set identity.
-/

namespace PlanarHom.Complexity.MixedCode

variable {C R : Type*} [Fintype C] [CommSemiring R]

/-- The root restricted value depends only on the code and the root index, not on validity proofs. -/
theorem rootRestricted_eq_of_code_eq
    (g h : MixedCode)
    (heq : g = h)
    (hg : g.Valid 1 0) (hh : h.Valid 1 0)
    (r : Fin g.vertices) (s : Fin h.vertices)
    (hrs : r.val = s.val)
    (M : Matrix C C R) (w : C → R) (X : Set C) :
    (g.toMultiGraph hg).rootRestricted r M w X =
      (h.toMultiGraph hh).rootRestricted s M w X := by
  subst h
  have hroot : r = s := Fin.ext hrs
  subst s
  rfl

end PlanarHom.Complexity.MixedCode

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- Selected public rooted GH values equal the literal rooted mixed
evaluation after the checked inverse public conversion. -/
theorem selectedRootedValue_ofPlanarHomMixed
    {q : ℕ} (P : Presentation q)
    (input : {g : MixedCode // g.PlanarValid 1 0})
    (hn : 0 < input.val.vertices)
    (selected : Finset (Fin q)) :
    (∑ colour ∈ selected,
      rootedValueAt P
        (PlaneGraphInput.ofPlanarHomMixedInput input)
        ⟨0, hn⟩ colour) =
      (input.val.toMultiGraph input.property.1).rootRestricted
        ⟨0, hn⟩ P.interaction.table (fun _ => 1)
        (↑selected : Set (Fin q)) := by
  classical
  let publicGraph := PlaneGraphInput.ofPlanarHomMixedInput input
  calc
    (∑ colour ∈ selected,
      rootedValueAt P publicGraph ⟨0, hn⟩ colour) =
        (publicGraph.val.toPlanarHomMixedCode.toMultiGraph
          (publicGraph.val.toPlanarHomMixedCode_valid
            (Classical.choose publicGraph.property))).rootRestricted
          ⟨0, hn⟩ P.interaction.table (fun _ => 1)
          (↑selected : Set (Fin q)) :=
      selectedRootedValue_eq_planarHomRootRestricted
        P publicGraph ⟨0, hn⟩ selected
    _ = _ := by
      exact MixedCode.rootRestricted_eq_of_code_eq
        publicGraph.val.toPlanarHomMixedCode input.val
        (PlaneGraphInput.ofPlanarHomMixedInput_roundtrip input)
        (publicGraph.val.toPlanarHomMixedCode_valid
          (Classical.choose publicGraph.property))
        input.property.1
        ⟨0, hn⟩ ⟨0, hn⟩ rfl
        P.interaction.table (fun _ => 1)
        (↑selected : Set (Fin q))

end SymPlGH.GHStatement
