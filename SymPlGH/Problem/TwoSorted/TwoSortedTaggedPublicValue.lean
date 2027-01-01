module

public import SymPlGH.Problem.TwoSorted.TwoSortedTaggedPublicWriter

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Value of the costed tagged-component public query

The public writer erases only intrinsic shore metadata. The displayed
public graph is the one used by the rooted restriction theorem, so its
selected-root sum is the exact connected component value.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.HomogeneousSourceOrientation

noncomputable section

/-- The tagged component value is the selected rooted value at the root side's colour set. -/
theorem TaggedComponent.value_eq_publicRooted
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (code : TaggedComponent) :
    taggedComponentValue P code.val =
      selectedRootedValueAtZero
        P.symmetricBlockPresentation
        (sideColourSet (leftColours := leftColours)
          (rightColours := rightColours)
          (rootSide code.val))
        code.publicRootInput := by
  obtain ⟨g, hg, δ, hn, hcode, hroot, hvalue⟩ :=
    taggedComponentValue_eq_rootRestricted
      P code.val code.property
  have hbase : g = code.erasedInput.val := by
    change g = eraseDomains code.val
    rw [hcode]
    exact (eraseDomains_withDomains g hg.1 δ).symm
  let selected :=
    sideColourSet (leftColours := leftColours)
      (rightColours := rightColours)
      (rootSide code.val)
  have hset :
      (↑selected : Set (Fin (leftColours + rightColours))) =
        PlanarHom.FixedRealRootRestrictions.Bipartite.domains
          (colourSide (leftColours := leftColours)
            (rightColours := rightColours))
          (δ ⟨0, hn⟩) := by
    change (↑(sideColourSet (leftColours := leftColours)
      (rightColours := rightColours)
      (rootSide code.val)) : Set (Fin (leftColours + rightColours))) = _
    rw [hroot]
    exact sideColourSet_coe (leftColours := leftColours)
      (rightColours := rightColours) (δ ⟨0, hn⟩)
  have hselected :=
    selectedRootedValue_ofPlanarHomMixed
      P.symmetricBlockPresentation
      code.erasedInput code.erasedInput_nonempty selected
  rw [hset] at hselected
  calc
    taggedComponentValue P code.val =
        (g.toMultiGraph hg.1).rootRestricted
          ⟨0, hn⟩
          P.symmetricBlockPresentation.interaction.table
          (fun _ => 1)
          (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
            (colourSide (leftColours := leftColours)
              (rightColours := rightColours))
            (δ ⟨0, hn⟩)) := hvalue
    _ =
        (code.erasedInput.val.toMultiGraph
          code.erasedInput.property.1).rootRestricted
          ⟨0, code.erasedInput_nonempty⟩
          P.symmetricBlockPresentation.interaction.table
          (fun _ => 1)
          (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
            (colourSide (leftColours := leftColours)
              (rightColours := rightColours))
            (δ ⟨0, hn⟩)) := by
      exact MixedCode.rootRestricted_eq_of_code_eq
        g code.erasedInput.val hbase
        hg.1 code.erasedInput.property.1
        ⟨0, hn⟩ ⟨0, code.erasedInput_nonempty⟩ rfl
        P.symmetricBlockPresentation.interaction.table
        (fun _ => 1)
        (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
          (colourSide (leftColours := leftColours)
            (rightColours := rightColours))
          (δ ⟨0, hn⟩))
    _ = _ := by
      simpa only [selectedRootedValueAtZero,
        TaggedComponent.publicRootInput, selected] using
          hselected.symm

end
end SymPlGH.TwoSorted
