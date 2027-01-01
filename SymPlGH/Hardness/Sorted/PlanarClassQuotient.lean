module

public import PlanarHom.PlanarEdgeContractionExistence
public import PlanarHom.PlanarSeparatedTreeQuotient
public import PlanarHom.ReplicationPlanarity
public import PlanarHom.PlanarTransport
public import PlanarHom.PlanarRibbonExistence
public import PlanarHom.OccurrenceEdgeContractionComponents

/-!
# Contracting the classes of a set of edges keeps planarity

Let `S` be a set of edges of a finite plane multigraph and `q` identify
exactly the vertices joined by paths of `S`-edges. The quotient by `q`,
keeping any family of edges outside `S`, is plane
(`planar_quotient_of_classes`). The proof contracts the non-loop `S`-edges one
at a time (`Planar.contractEdge`); once only `S`-loops remain, `q`
is a bijection and the quotient is a subgraph, plane as an occurrence
replication with copy counts zero and one
(`Planar.replicateOccurrences`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace PlanarHom.MultiGraph

open scoped Classical

/-- Two vertices joined by an `S`-edge. -/
def SJoin {V E : Type*} (G : MultiGraph V E) (S : E → Prop) (x y : V) : Prop :=
  ∃ e, S e ∧ G.src e = x ∧ G.dst e = y

/-- A subgraph on an injective family of edges, with a bijection of vertices, is plane. -/
theorem planar_quotient_of_bijective {V E W F : Type*} [Finite V] [Finite E] {G : MultiGraph V E}
    (hG : G.Planar) (q : V → W) (hq : Function.Bijective q) (keep : F → E)
    (hkeep : Function.Injective keep) : (G.quotientGraph q keep).Planar := by
  let count : E → ℕ := fun e => if e ∈ Set.range keep then 1 else 0
  have hrep := Planar.replicateOccurrences hG count
  let toSig : F → Σ e : E, Fin (count e) := fun f => ⟨keep f, ⟨0, by simp [count]⟩⟩
  have bij : Function.Bijective toSig := by
    constructor
    · intro f f' h
      exact hkeep (congrArg Sigma.fst h)
    · rintro ⟨e, i⟩
      have hi := i.isLt
      by_cases he : e ∈ Set.range keep
      · obtain ⟨f, rfl⟩ := he
        refine ⟨f, ?_⟩
        have : i = ⟨0, by simp [count]⟩ := by
          apply Fin.ext
          have : count (keep f) = 1 := by simp [count]
          omega
        subst this
        rfl
      · have h0 : count e = 0 := ite_eq_right he
        omega
  let iso : IncidenceEquiv (G.replicateOccurrences count) (G.quotientGraph q keep) :=
    { vertex := Equiv.ofBijective q hq
      edge := (Equiv.ofBijective toSig bij).symm
      src_eq := fun p => by
        obtain ⟨f, rfl⟩ := bij.2 p
        simp only [quotientGraph, replicateOccurrences, Equiv.ofBijective_apply]
        rw [Equiv.ofBijective_symm_apply_apply]
      dst_eq := fun p => by
        obtain ⟨f, rfl⟩ := bij.2 p
        simp only [quotientGraph, replicateOccurrences, Equiv.ofBijective_apply]
        rw [Equiv.ofBijective_symm_apply_apply] }
  exact iso.planar_iff.mp hrep

section Classes

variable {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E) (S : E → Prop) (e : E)

/-- Each vertex is joined by `S`-edges to its image under contraction of an `S`-edge. -/
theorem eqvGen_contractVertex (he : S e) (hne : G.src e ≠ G.dst e) (x : V) :
    Relation.EqvGen (G.SJoin S) x (G.contractVertex e hne x).1 := by
  unfold contractVertex
  split_ifs with h
  · subst h
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩)
  · exact Relation.EqvGen.refl _

/-- An `S`-connection in the contracted graph lifts to one in the original graph. -/
theorem eqvGen_contract_down (he : S e) (hne : G.src e ≠ G.dst e) {u v : {v : V // v ≠ G.dst e}}
    (h : Relation.EqvGen ((G.contractEdge e hne).SJoin (fun f => S f.1)) u v) :
    Relation.EqvGen (G.SJoin S) u.1 v.1 := by
  induction h with
  | rel u v hj =>
    obtain ⟨f, hf, hs, hd⟩ := hj
    subst hs hd
    exact ((eqvGen_contractVertex G S e he hne _).symm _ _ |>.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨f.1, hf, rfl, rfl⟩)).trans _ _ _
      (eqvGen_contractVertex G S e he hne _)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- An `S`-connection in the original graph maps to one in the contracted graph. -/
theorem eqvGen_contract_up (hne : G.src e ≠ G.dst e) {x y : V} (h : Relation.EqvGen (G.SJoin S) x y) :
    Relation.EqvGen ((G.contractEdge e hne).SJoin (fun f => S f.1))
      (G.contractVertex e hne x) (G.contractVertex e hne y) := by
  induction h with
  | rel x y hj =>
    obtain ⟨f, hf, hs, hd⟩ := hj
    subst hs hd
    by_cases hfe : f = e
    · subst hfe
      rw [contractVertex_src, contractVertex_dst]
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨⟨f, hfe⟩, hf, rfl, rfl⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

end Classes

/-- **Quotients by the classes of a set of edges are plane.** -/
theorem planar_quotient_of_classes : ∀ (n : ℕ) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph V E), G.Planar → ∀ (S : E → Prop),
    Nat.card {e // S e ∧ G.src e ≠ G.dst e} ≤ n → ∀ {W F : Type} (q : V → W),
    Function.Surjective q → (∀ u v, q u = q v ↔ Relation.EqvGen (G.SJoin S) u v) →
    ∀ (keep : F → E), Function.Injective keep → (∀ f, ¬ S (keep f)) →
    (G.quotientGraph q keep).Planar := by
  intro n
  induction n with
  | zero =>
    intro V E _ _ G hG S hcard W F q hsurj hq keep hkeep _
    have hempty : ∀ e, S e → G.src e = G.dst e := fun e hS => by
      by_contra hne
      have : Nonempty {e // S e ∧ G.src e ≠ G.dst e} := ⟨⟨e, hS, hne⟩⟩
      have := Nat.card_pos (α := {e // S e ∧ G.src e ≠ G.dst e})
      omega
    have hinj : Function.Injective q := fun u v h => by
      have hrel := (hq u v).mp h
      clear h
      induction hrel with
      | rel x y hj =>
        obtain ⟨f, hf, hs, hd⟩ := hj
        rw [← hs, ← hd]
        exact hempty f hf
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact planar_quotient_of_bijective hG q ⟨hinj, hsurj⟩ keep hkeep
  | succ n ih =>
    intro V E _ _ G hG S hcard W F q hsurj hq keep hkeep hkS
    by_cases hz : Nat.card {e // S e ∧ G.src e ≠ G.dst e} = 0
    · have hempty : ∀ e, S e → G.src e = G.dst e := fun e hS => by
        by_contra hne
        have : Nonempty {e // S e ∧ G.src e ≠ G.dst e} := ⟨⟨e, hS, hne⟩⟩
        have := Nat.card_pos (α := {e // S e ∧ G.src e ≠ G.dst e})
        omega
      have hinj : Function.Injective q := fun u v h => by
        have hrel := (hq u v).mp h
        clear h
        induction hrel with
        | rel x y hj =>
          obtain ⟨f, hf, hs, hd⟩ := hj
          rw [← hs, ← hd]
          exact hempty f hf
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact planar_quotient_of_bijective hG q ⟨hinj, hsurj⟩ keep hkeep
    obtain ⟨⟨e, he, hne⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hz)).1
    let G' := G.contractEdge e hne
    let S' : {f : E // f ≠ e} → Prop := fun f => S f.1
    have hG' : G'.Planar := Planar.contractEdge hG e hne
    have hcard' : Nat.card {f // S' f ∧ G'.src f ≠ G'.dst f} ≤ n := by
      let φ : {f // S' f ∧ G'.src f ≠ G'.dst f} → {e // S e ∧ G.src e ≠ G.dst e} :=
        fun f => ⟨f.1.1, f.2.1, fun h => f.2.2 (by
          change G.contractVertex e hne (G.src f.1.1) = G.contractVertex e hne (G.dst f.1.1)
          rw [h])⟩
      have hφ : Function.Injective φ := fun f f' h =>
        Subtype.ext (Subtype.ext (by simpa [φ] using congrArg Subtype.val h))
      have hlt := Fintype.card_lt_of_injective_of_notMem φ hφ (b := ⟨e, he, hne⟩)
        (by rintro ⟨f, hf⟩; exact f.1.2 (congrArg Subtype.val hf))
      have h1 : Nat.card {f // S' f ∧ G'.src f ≠ G'.dst f} =
          Fintype.card {f // S' f ∧ G'.src f ≠ G'.dst f} := Nat.card_eq_fintype_card
      have h2 : Nat.card {e // S e ∧ G.src e ≠ G.dst e} =
          Fintype.card {e // S e ∧ G.src e ≠ G.dst e} := Nat.card_eq_fintype_card
      omega
    let q' : {v : V // v ≠ G.dst e} → W := fun v => q v.1
    have hqcv : ∀ x, q (G.contractVertex e hne x).1 = q x := fun x =>
      ((hq _ _).mpr (eqvGen_contractVertex G S e he hne x)).symm
    have hsurj' : Function.Surjective q' := fun w => by
      obtain ⟨x, rfl⟩ := hsurj w
      exact ⟨G.contractVertex e hne x, hqcv x⟩
    have hq' : ∀ u v, q' u = q' v ↔ Relation.EqvGen (G'.SJoin S') u v := fun u v => by
      constructor
      · intro h
        have := eqvGen_contract_up G S e hne ((hq u.1 v.1).mp h)
        simpa only [contractVertex_subtype] using this
      · intro h
        exact (hq u.1 v.1).mpr (eqvGen_contract_down G S e he hne h)
    let keep' : F → {f : E // f ≠ e} := fun f => ⟨keep f, fun h => hkS f (h ▸ he)⟩
    have hkeep' : Function.Injective keep' := fun f f' h => hkeep (congrArg Subtype.val h)
    have hplanar := ih G' hG' S' hcard' q' hsurj' hq' keep' hkeep' (fun f => hkS f)
    have heq : G'.quotientGraph q' keep' = G.quotientGraph q keep := by
      simp only [quotientGraph, G', contractEdge, q', keep', hqcv]
    rwa [heq] at hplanar

end PlanarHom.MultiGraph
