module

public import SymPlGH.Problem.Rooted.RootedOrbitIndicator
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import PlanarHom.RootedHomogeneousSemantics
public import PlanarHom.RootedConditionalSemantics

/-!
# Rooted planar GH attachments

The fixed rooted tests used for orbit pinning can be compiled as actual
planar one-label queries. A root attachment preserves every original
edge occurrence and has the rooted dot-product value.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local instance (priority := 10000) rootedAttachmentDecEq
    (α : Type*) : DecidableEq α := Classical.decEq α

/-- The public rooted sum is the one-label graph's rooted sum. -/
theorem rootedValueAt_eq_planarHomRootRestricted {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices) (colour : Fin q) :
    rootedValueAt P input root colour =
      (input.val.toPlanarHomMixedCode.toMultiGraph
        (input.val.toPlanarHomMixedCode_valid
          (Classical.choose input.property))).rootRestricted root
        P.interaction.table (fun _ => 1) ({colour} : Set (Fin q)) := by
  classical
  unfold rootedValueAt PlanarHom.MultiGraph.rootRestricted
    PlanarHom.MultiGraph.assignmentWeight
  simp only [Finset.prod_const_one, one_mul, Set.mem_singleton_iff]
  apply Finset.sum_congr (by ext; simp)
  intro assignment _
  split_ifs with h
  · let edgeEquiv : Fin input.val.edges.length ≃
        Fin input.val.toPlanarHomMixedCode.edges.length :=
      finCongr (by simp [GraphCode.toPlanarHomMixedCode])
    apply Fintype.prod_equiv edgeEquiv
    intro edge
    congr 1 <;>
      simp [edgeEquiv, GraphCode.toPlanarHomMixedCode,
        GraphCode.toGraph, MixedCode.toMultiGraph]
  · rfl

/-- The selected root value is the signature of the same graph viewed
as a rooted planar occurrence graph. -/
theorem rootedValueAt_eq_planarHomSignature {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (root : Fin input.val.vertices) (colour : Fin q) :
    rootedValueAt P input root colour =
      RootedGraph.signature
        ((input.val.toPlanarHomMixedCode.toMultiGraph
          (input.val.toPlanarHomMixedCode_valid
            (Classical.choose input.property))).atRoot root)
        P.interaction.table (fun _ => 1) colour := by
  rw [rootedValueAt_eq_planarHomRootRestricted]
  rw [← PlanarHom.MultiGraph.atRoot_restricted]
  simp [RootedGraph.restricted]

/-- A fixed rooted public test has a canonical finite rooted planar
presentation, usable by the copied attachment compiler. -/
noncomputable def RootedConnectedInput.finiteRootedPlanar
    (input : RootedConnectedInput) : FiniteRootedPlanar := by
  let g := input.graph.val.toPlanarHomMixedCode
  let hg := input.graph.val.toPlanarHomMixedCode_valid
    (Classical.choose input.graph.property)
  let G := g.toMultiGraph hg
  have hp : G.Planar :=
    (MixedCode.planarValid_iff g hg).mp
      input.graph.to_planar_hom_mixed_planar_valid
  exact RootedGraph.finitePresentation (G.atRoot input.root)
    ((G.atRoot_planar_iff input.root).mpr hp)

/-- Finite presentation does not change the rooted test's value. -/
theorem RootedConnectedInput.finiteRootedPlanar_signature
    {q : ℕ} (P : Presentation q) (input : RootedConnectedInput)
    (colour : Fin q) :
    FiniteRootedPlanar.signature input.finiteRootedPlanar
        P.interaction.table (fun _ => 1) colour =
      rootedValueAt P input.graph input.root colour := by
  rw [RootedConnectedInput.finiteRootedPlanar,
    RootedGraph.signature_finitePresentation]
  exact (rootedValueAt_eq_planarHomSignature P input.graph
    input.root colour).symm

/-- Attach one fixed rooted planar test to a public plane graph at its
specified vertex. The copied code compiler supplies the literal edge
list, and its geometric theorem supplies the public plane promise. -/
def attachFiniteRootedPlanar (H : FiniteRootedPlanar)
    (input : PlaneGraphInput) (root : Fin input.val.vertices) :
    PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomMixedInput
    ⟨PlanarHom.RootedCodeMachines.attach H.2.2.val 0
      (root.val, input.val.toPlanarHomMixedCode),
      PlanarHom.RootedCodeMachines.attach_planarValid H.2.2.val
        H.2.2.property 0 input.val.toPlanarHomMixedCode
        input.to_planar_hom_mixed_planar_valid root (by decide)⟩

/-- Root attachment evaluates as the dot product of the host's rooted
values and the fixed test's rooted signature. -/
theorem value_attachFiniteRootedPlanar {q : ℕ}
    (P : Presentation q) (H : FiniteRootedPlanar)
    (input : PlaneGraphInput) (root : Fin input.val.vertices) :
    value P (attachFiniteRootedPlanar H input root) =
      ∑ colour : Fin q, rootedValueAt P input root colour *
        FiniteRootedPlanar.signature H P.interaction.table
          (fun _ => 1) colour := by
  let g := input.val.toPlanarHomMixedCode
  let hg := input.val.toPlanarHomMixedCode_valid
    (Classical.choose input.property)
  let attached := PlanarHom.RootedCodeMachines.attach H.2.2.val 0
    (root.val, g)
  let hattached := PlanarHom.RootedCodeMachines.attach_planarValid
    H.2.2.val H.2.2.property 0 g
    input.to_planar_hom_mixed_planar_valid root (by decide)
  have hpublic := planarHomMixed_value_eq_public P
    (⟨attached, hattached⟩ : {code : MixedCode // code.PlanarValid 1 0})
  change attached.evaluate hattached.1
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1) =
    value P (attachFiniteRootedPlanar H input root) at hpublic
  rw [← hpublic, MixedCode.evaluate_homogeneous]
  have hinc := PlanarHom.RootedCodeMachines.attachIncidenceEquiv
    H.2.2.val 0 g hg root (by decide : 0 < 1)
  rw [hinc.partition P.interaction.table (fun _ => 1)]
  rw [PlanarHom.MultiGraph.partition_attachRooted]
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro colour _
  rw [rootedValueAt_eq_planarHomSignature P input root colour]
  rfl

end
end SymPlGH.GHStatement
