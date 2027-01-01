module

public import SymPlGH.Problem.Rooted.RootedAttachment

/-!
# Finite products of planar rooted GH tests

Identifying the roots of two fixed planar tests multiplies their rooted
signatures. A finite nonempty product therefore needs only one planar
attachment query. The empty product is the original graph.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom
open scoped Classical
set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The planar rooted graph formed by identifying two distinguished
roots, with canonical finite vertex and edge labels. -/
def glueFiniteRootedPlanar
    (left right : FiniteRootedPlanar) : FiniteRootedPlanar :=
  RootedGraph.finitePresentation
    (RootedGraph.glue left.2.2.val right.2.2.val)
    (RootedGraph.glue_planar left.2.2.property right.2.2.property)

/-- Rooted signatures multiply pointwise under root identification. -/
theorem signature_glueFiniteRootedPlanar {q : ℕ}
    (P : Presentation q) (left right : FiniteRootedPlanar)
    (colour : Fin q) :
    FiniteRootedPlanar.signature
        (glueFiniteRootedPlanar left right) P.interaction.table
          (fun _ => 1) colour =
      FiniteRootedPlanar.signature left P.interaction.table
          (fun _ => 1) colour *
        FiniteRootedPlanar.signature right P.interaction.table
          (fun _ => 1) colour := by
  rw [glueFiniteRootedPlanar,
    RootedGraph.signature_finitePresentation,
    RootedGraph.signature_glue]
  rfl

/-- A nonempty list of fixed tests is merged into one planar test. -/
def gluedRootedTests : List FiniteRootedPlanar →
    Option FiniteRootedPlanar
  | [] => none
  | first :: rest =>
      match gluedRootedTests rest with
      | none => some first
      | some tail => some (glueFiniteRootedPlanar first tail)

/-- The merged test has the product of all constituent signatures. -/
theorem gluedRootedTests_signature {q : ℕ}
    (P : Presentation q) (tests : List FiniteRootedPlanar)
    (colour : Fin q) :
    (match gluedRootedTests tests with
      | none => 1
      | some H => FiniteRootedPlanar.signature H
          P.interaction.table (fun _ => 1) colour) =
      (tests.map (fun H => FiniteRootedPlanar.signature H
        P.interaction.table (fun _ => 1) colour)).prod := by
  induction tests with
  | nil => rfl
  | cons first rest ih =>
      cases hrest : gluedRootedTests rest with
      | none =>
          have ih' : (1 : P.field.K) =
              (rest.map (fun H => FiniteRootedPlanar.signature H
                P.interaction.table (fun _ => 1) colour)).prod := by
            simpa only [hrest] using ih
          simp [gluedRootedTests, hrest, ← ih']
      | some tail =>
          have ih' : FiniteRootedPlanar.signature tail
              P.interaction.table (fun _ => 1) colour =
              (rest.map (fun H => FiniteRootedPlanar.signature H
                P.interaction.table (fun _ => 1) colour)).prod := by
            simpa only [hrest] using ih
          simp [gluedRootedTests, hrest,
            signature_glueFiniteRootedPlanar, ← ih']

/-- A monomial uses the original query when there are no rooted tests,
and otherwise attaches their planar root identification. -/
def attachRootedTests (tests : List FiniteRootedPlanar)
    (input : PlaneGraphInput) (root : Fin input.val.vertices) :
    PlaneGraphInput :=
  match gluedRootedTests tests with
  | none => input
  | some H => attachFiniteRootedPlanar H input root

/-- One ordinary planar GH query evaluates a finite product of fixed
rooted test signatures against the host's rooted value vector. -/
theorem value_attachRootedTests {q : ℕ}
    (P : Presentation q) (tests : List FiniteRootedPlanar)
    (input : PlaneGraphInput) (root : Fin input.val.vertices) :
    value P (attachRootedTests tests input root) =
      ∑ colour : Fin q, rootedValueAt P input root colour *
        (tests.map (fun H => FiniteRootedPlanar.signature H
          P.interaction.table (fun _ => 1) colour)).prod := by
  unfold attachRootedTests
  cases h : gluedRootedTests tests with
  | none =>
      simp only [h]
      rw [← sum_rootedValueAt_eq_value P input root]
      apply Finset.sum_congr rfl
      intro colour _
      have hs := gluedRootedTests_signature P tests colour
      simp only [h] at hs
      rw [← hs]
      simp
  | some H =>
      simp only [h]
      rw [value_attachFiniteRootedPlanar]
      apply Finset.sum_congr rfl
      intro colour _
      have hs := gluedRootedTests_signature P tests colour
      simp only [h] at hs
      rw [← hs]

end
end SymPlGH.GHStatement
