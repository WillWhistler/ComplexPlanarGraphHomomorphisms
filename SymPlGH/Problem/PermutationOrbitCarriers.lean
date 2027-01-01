module

public import SymPlGH.Problem.EmbeddedPermutationLoop
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Individual drawn supports of the closed curves

The orbit classes select actual vertices and edge occurrences.
Their images are disjoint and partition the support of the original
drawing. Each image has the checked simple loop parametrization.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval
open Equiv.Perm

variable {A : Type} (P : Equiv.Perm A)

/-- The orbits of a permutation, as classes of the same-cycle relation. -/
abbrev PermutationOrbit := Quotient (SameCycle.setoid P)

/-- Select the exact vertices and occurrences of one successor orbit. -/
def permutationOrbitSubgraph (orbit : PermutationOrbit P) : SelectedSubgraph (permutationArrows P) where
  vertices := {a | Quotient.mk (SameCycle.setoid P) a = orbit}
  edges := {a | Quotient.mk (SameCycle.setoid P) a = orbit}
  source_mem := fun _ live => live
  target_mem := by
    intro a live
    have move : P.SameCycle (P a) a := SameCycle.rfl.apply_left
    exact (Quotient.sound move).trans live

variable (D : PlaneDrawing (permutationArrows P))

/-- The geometric image of one literal closed curve. -/
def permutationOrbitCarrier (orbit : PermutationOrbit P) : Set Plane :=
  D.selectedImage (permutationOrbitSubgraph P orbit)

/-- The carrier of a permutation orbit is the union of the curves of its members. -/
theorem permutationOrbitCarrier_mk_eq (a : A) :
    permutationOrbitCarrier P D (Quotient.mk (SameCycle.setoid P) a) =
      ⋃ b : {b // P.SameCycle a b}, Set.range (D.curve b.val) := by
  let orbit := Quotient.mk (SameCycle.setoid P) a
  let selected := permutationOrbitSubgraph P orbit
  ext p
  change p ∈ D.selectedImage selected ↔ _
  rw [D.mem_selectedImage_iff]
  constructor
  · rintro (⟨b,named,rfl⟩ | ⟨b,named,t,rfl⟩)
    · have reaches : P.SameCycle a b := (Quotient.exact named).symm
      exact Set.mem_iUnion.mpr ⟨⟨b,reaches⟩,0,D.curve_zero b⟩
    · have reaches : P.SameCycle a b := (Quotient.exact named).symm
      exact Set.mem_iUnion.mpr ⟨⟨b,reaches⟩,t,rfl⟩
  · intro mem
    obtain ⟨⟨b,reaches⟩,t,h⟩ := Set.mem_iUnion.mp mem
    exact Or.inr ⟨b,Quotient.sound reaches.symm,t,h⟩

/-- Distinct quotient classes use disjoint geometric curves, even if
their original face walks visited the same original centre. -/
theorem pairwise_disjoint_permutationOrbitCarrier :
    Pairwise fun a b : PermutationOrbit P => Disjoint (permutationOrbitCarrier P D a) (permutationOrbitCarrier P D b) := by
  intro a b distinct
  apply D.disjoint_selectedImage
  exact Set.disjoint_left.mpr fun _ (first : Quotient.mk (SameCycle.setoid P) _ = a)
    (second : Quotient.mk (SameCycle.setoid P) _ = b) => distinct (first.symm.trans second)

/-- The finite closed curves cover precisely the directed drawing. -/
theorem iUnion_permutationOrbitCarrier :
    (⋃ o : PermutationOrbit P, permutationOrbitCarrier P D o) = D.support := by
  ext p
  constructor
  · intro mem
    obtain ⟨o,located⟩ := Set.mem_iUnion.mp mem
    rcases (D.mem_selectedImage_iff (permutationOrbitSubgraph P o) p).mp located with
      ⟨a,_,rfl⟩ | ⟨e,_,t,rfl⟩
    · exact Or.inl ⟨a,rfl⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨e,t,rfl⟩)
  · rintro (⟨a,rfl⟩ | onEdge)
    · exact Set.mem_iUnion.mpr ⟨Quotient.mk (SameCycle.setoid P) a,
        D.point_mem_selectedImage _ rfl⟩
    · obtain ⟨a,t,rfl⟩ := Set.mem_iUnion.mp onEdge
      exact Set.mem_iUnion.mpr ⟨Quotient.mk (SameCycle.setoid P) a,
        D.curve_mem_selectedImage _ rfl t⟩

/-- Each individual carrier is a Jordan curve in the unit-interval
form, with the original orbit as its entire trace. -/
theorem exists_permutationOrbitCarrierLoop [Finite A] (o : PermutationOrbit P) :
    ∃ f : ℝ → Plane, ContinuousOn f unitInterval ∧ f 0 = f 1 ∧
      Set.InjOn f (Ico 0 1) ∧ f '' unitInterval = permutationOrbitCarrier P D o := by
  induction o using Quotient.inductionOn with
  | h a =>
    rw [permutationOrbitCarrier_mk_eq]
    exact exists_permutationOrbitLoop P D a

end PlanarHom.MultiGraph
