module

public import SymPlGH.Paper.Witnesses.FaceSurgeryStarInput
public import SymPlGH.Hardness.Sorted.PlanarClassQuotient

/-!
# Merging vertices of one face

Vertices with corners on one face of a connected genus-zero map can be merged
into a single vertex, keeping every edge occurrence, without losing planarity:
draw a star in the face through one corner of each and contract its spokes
(as in the proof of Theorem 49.1). Edges between merged vertices become loops and
parallel edges stay parallel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open Classical
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationCycles
open SymPlGH.Bridge.RotationContour

variable {V E W : Type} [DecidableEq E] [DecidableEq V] [Fintype V] [Fintype E]
variable {G : PlanarHom.MultiGraph V E}

/-- **Merging vertices of one face** (as in the proof of Theorem 49.1, a star and its contraction).
Let `G` be connected with a genus-zero rotation system, and let
the vertices satisfying `P` each have a corner on the face of `b₀`. If `q`
identifies exactly the vertices satisfying `P` with each other, the quotient
multigraph, with all edge occurrences of `G`, is planar. -/
theorem quotientGraph_planar_of_face (R : RotationRows G)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler : Fintype.card V + count R.facePerm = Fintype.card E + 2)
    (b₀ : Dart E) (P : V → Prop)
    (hface : ∀ v, P v → ∃ a : Dart E, (G.dartPair a).1 = v ∧ R.faceOf a = R.faceOf b₀)
    (q : V → W) (hsurj : Function.Surjective q) (hq : ∀ u v, q u = q v ↔ u = v ∨ (P u ∧ P v)) :
    (G.quotientGraph q id).Planar := by
  have hG : G.Planar := planar_of_connectedEulerRotation R b₀ connected euler
  by_cases hP : ∃ v, P v
  · obtain ⟨v₀, hv₀⟩ := hP
    let spoke : {v // P v} → V := Subtype.val
    have star : (starGraph G spoke).Planar :=
      starGraph_planar R connected euler b₀ spoke Subtype.val_injective (fun i => hface i.1 i.2)
    let q' : Option V → W
      | none => q v₀
      | some v => q v
    have hq'surj : Function.Surjective q' := fun w => by
      obtain ⟨v, rfl⟩ := hsurj w
      exact ⟨some v, rfl⟩
    let H := starGraph G spoke
    let S : E ⊕ {v // P v} → Prop := fun e => e.isRight
    have toCentre : ∀ v, P v → Relation.EqvGen (H.SJoin S) none (some v) := fun v hv =>
      Relation.EqvGen.rel _ _ ⟨.inr ⟨v, hv⟩, rfl, rfl, rfl⟩
    have hclass : ∀ u v, q' u = q' v ↔ Relation.EqvGen (H.SJoin S) u v := by
      intro u v
      constructor
      · intro h
        have toNone : ∀ x : Option V, q' x = q v₀ → Relation.EqvGen (H.SJoin S) x none := by
          rintro (_ | x) hx
          · exact Relation.EqvGen.refl _
          · rcases (hq x v₀).mp hx with rfl | ⟨hx', -⟩
            · exact Relation.EqvGen.symm _ _ (toCentre x hv₀)
            · exact Relation.EqvGen.symm _ _ (toCentre x hx')
        rcases u with _ | a <;> rcases v with _ | b
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.symm _ _ (toNone (some b) h.symm)
        · exact toNone (some a) h
        · rcases (hq a b).mp h with rfl | ⟨ha, hb⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (toCentre a ha))
                (toCentre b hb)
      · intro h
        induction h with
        | rel x y step =>
          obtain ⟨e, he, hs, hd⟩ := step
          rcases e with e | ⟨v, hv⟩
          · exact absurd he (by simp [S])
          · rw [← hs, ← hd]
            exact (hq v₀ v).mpr (Or.inr ⟨hv₀, hv⟩)
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have quot := planar_quotient_of_classes _ H star S le_rfl q' hq'surj hclass
      (Sum.inl : E → E ⊕ {v // P v}) Sum.inl_injective (fun f => by simp [S])
    exact quot
  · push Not at hP
    have hinj : Function.Injective q := fun u v h => by
      rcases (hq u v).mp h with h | ⟨hu, -⟩
      · exact h
      · exact absurd hu (hP u)
    exact planar_quotient_of_bijective hG q ⟨hinj, hsurj⟩ id Function.injective_id

/-- **Merging pins of one face** (as in the proof of Theorem 49.1). For a pinned
plane input and a set `P` of pinned vertices, identifying exactly the vertices
of `P` with each other gives a planar multigraph with all edge occurrences. -/
theorem PinnedFaceInput.quotientGraph_planar {q : ℕ} (input : PinnedFaceInput q)
    (P : Fin input.graph.vertices → Prop) (hP : ∀ v, P v → v ∈ input.pinnedVertices)
    (merge : Fin input.graph.vertices → W) (hsurj : Function.Surjective merge)
    (hq : ∀ u v, merge u = merge v ↔ u = v ∨ (P u ∧ P v)) :
    ((codeGraph input.graph input.valid).quotientGraph merge id).Planar := by
  apply quotientGraph_planar_of_face input.rotation input.connected (by
      rw [Fintype.card_fin, Fintype.card_fin]
      change _ + Nat.card _ = _
      rw [Nat.card_eq_fintype_card]
      exact input.genusZero input.edges_pos)
    input.face P _ merge hsurj hq
  intro v hv
  obtain ⟨c, hc⟩ := (input.mem_pinnedVertices v).mp (hP v hv)
  exact input.cofacial _ hc input.edges_pos

end SymPlGH.Paper.Witnesses
