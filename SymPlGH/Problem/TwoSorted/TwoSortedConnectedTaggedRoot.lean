module

public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedComponents
public import SymPlGH.Problem.Rooted.RootedFiniteSubset
public import PlanarHom.HomogeneousSourceOrientationSemantics

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The root-side value of one tagged component

A connected tagged component is an ordinary one-label graph with a
proper intrinsic shore assignment. The symmetric off-diagonal matrix
forces every nonzero assignment to propagate that shore from vertex
zero. The checked domain evaluator therefore equals a single rooted
colour-side restriction without any positivity hypothesis.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation

noncomputable section

/-- The fixed-domain value of one canonical tagged component. -/
def taggedComponentValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (code : MixedCode) : P.field.K :=
  code.totalEvaluation
    (fun _ : Fin 1 =>
      P.symmetricBlockPresentation.interaction.table)
    (extendedUnaries
      (fun u : Fin 0 => Fin.elim0 u)
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => 1)

/-- The bare value of a plane input is the product of the tagged values of its marked components. -/
theorem bareValue_eq_taggedComponentProduct
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    bareValue P input =
      ((markedComponentCodes input).map
        (taggedComponentValue P)).prod := by
  exact bareValue_eq_markedComponentProduct P input

/-- The root's intrinsic record selects the unique shore orientation
contributing to this connected component's value. -/
theorem taggedComponentValue_eq_rootRestricted
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (code : MixedCode)
    (hc : connectedTypedGraph code) :
    ∃ (g : MixedCode) (hg : g.PlanarValid 1 0)
      (δ : Fin g.vertices → Fin 2)
      (hn : 0 < g.vertices),
      code = withDomains (unaryTypes := 0) g δ ∧
      rootSide code = decide (δ ⟨0, hn⟩ = 1) ∧
      taggedComponentValue P code =
        (g.toMultiGraph hg.1).rootRestricted
          ⟨0, hn⟩
          P.symmetricBlockPresentation.interaction.table
          (fun _ => 1)
          (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
            (colourSide (leftColours := leftColours)
              (rightColours := rightColours))
            (δ ⟨0, hn⟩)) := by
  obtain ⟨hencoded, hconnected, hnonempty⟩ := hc
  obtain ⟨g, hg, δ, htyped, hplane, hdecode⟩ := hencoded
  rw [MixedCode.encoding.decode_encode] at hdecode
  have hcode : code = withDomains (unaryTypes := 0) g δ :=
    Option.some.inj hdecode
  have hconn : (PlanarHom.GraphComponentCode.support g).Connected := by
    rw [hcode] at hconnected
    exact hconnected
  have hn : 0 < g.vertices := by
    simpa only [hcode, withDomains] using hnonempty
  have hsymmetric :
      ∀ i j,
        P.symmetricBlockPresentation.interaction.table i j =
          P.symmetricBlockPresentation.interaction.table j i := by
    intro i j
    exact symmetricBlock_symmetric P.block i j
  have hcross :
      ∀ i j,
        P.symmetricBlockPresentation.interaction.table i j ≠ 0 →
          colourSide i ≠ colourSide j := by
    intro i j hnz heq
    exact hnz (symmetricBlock_zero_of_sameSide P.block i j heq)
  refine ⟨g, ⟨hg, hplane⟩, δ, hn, hcode, ?_, ?_⟩
  · rw [hcode]
    exact rootSide_withDomains g hg δ hn
  · rw [hcode]
    unfold taggedComponentValue
    rw [MixedCode.totalEvaluation_valid]
    exact evaluate_withDomains_eq_rootRestricted
      g hg hconn ⟨0, hn⟩
      P.symmetricBlockPresentation.interaction.table
      hsymmetric (fun _ => 1)
      (colourSide (leftColours := leftColours)
        (rightColours := rightColours))
      hcross δ (typed_proper g hg δ htyped)

end
end SymPlGH.TwoSorted
