module

public import SymPlGH.Source.Map.MapDisjointSumJoinVertexSeparation
public import SymPlGH.Problem.ComputedRotationVertexOrbits
public import PlanarHom.FisherRotationOrdering
public import PlanarHom.RootedAttachment
public import PlanarHom.Tensor

/-!
# Edge-occurrence alignment for rooted map attachments

A map represents the two ends of every edge occurrence. Its vertex
cycles are the incident vertices of the graph. A corner join has the
incidence relation of a rooted graph attachment at the prescribed
vertex, including the numbered old and new edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.Source.Permutation
open scoped Classical

variable {V W E F : Type*}

/-- Incidence data on the actual edge occurrences. Pairing exchanges
the two ends of that occurrence, and the rotation cycles identify
exactly the darts at one vertex. The graph carrier also records
vertices without any dart. -/
structure EdgeOccurrenceAlignment (map : MapCode) (hmap : map.WellFormed)
    (graph : MultiGraph V E) where
  dart : Fin map.dartCount ≃ E × Bool
  pairing_eq : ∀ d, dart (map.pairing d) = ((dart d).1, !(dart d).2)
  sameCycle_iff : ∀ d e,
    (map.rotationPermutation hmap).SameCycle d e ↔
      graph.dartVertex (dart d) = graph.dartVertex (dart e)

namespace EdgeOccurrenceAlignment

variable {map : MapCode} {hmap : map.WellFormed} {G : MultiGraph V E}

def dartsToIncidentVertex (align : EdgeOccurrenceAlignment map hmap G) :
    OrbitQuotient (map.rotationPermutation hmap) →
      Set.range G.dartVertex :=
  Quotient.lift
    (fun d => ⟨G.dartVertex (align.dart d), ⟨align.dart d, rfl⟩⟩)
    (fun d e h => Subtype.ext ((align.sameCycle_iff d e).mp h))

/-- Vertex orbits recover exactly the incident part of the declared
vertex carrier. -/
def vertexEquiv (align : EdgeOccurrenceAlignment map hmap G) :
    OrbitQuotient (map.rotationPermutation hmap) ≃ Set.range G.dartVertex :=
  Equiv.ofBijective align.dartsToIncidentVertex (by
    constructor
    · intro a b h
      obtain ⟨d, rfl⟩ := Quotient.exists_rep a
      obtain ⟨e, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((align.sameCycle_iff d e).mpr (congrArg Subtype.val h))
    · rintro ⟨v, d, rfl⟩
      exact ⟨⟦align.dart.symm d⟧, by
        apply Subtype.ext
        change G.dartVertex (align.dart (align.dart.symm d)) = G.dartVertex d
        rw [Equiv.apply_symm_apply]⟩)

/-- The vertex equivalence sends a vertex orbit to the vertex of its dart. -/
@[simp] theorem vertexEquiv_mk (align : EdgeOccurrenceAlignment map hmap G)
    (dart : Fin map.dartCount) :
    (align.vertexEquiv ⟦dart⟧).val = G.dartVertex (align.dart dart) := rfl

/-- Renumber the actual occurrences and their endpoint labels through
an incidence equivalence. -/
def transport (align : EdgeOccurrenceAlignment map hmap G)
    {G' : MultiGraph W F} (numbering : G.IncidenceEquiv G') :
    EdgeOccurrenceAlignment map hmap G' where
  dart := align.dart.trans (Equiv.prodCongr numbering.edge (Equiv.refl Bool))
  pairing_eq d := by
    change (numbering.edge (align.dart (map.pairing d)).1, (align.dart (map.pairing d)).2) =
      (numbering.edge (align.dart d).1, !(align.dart d).2)
    rw [align.pairing_eq]
  sameCycle_iff d e := by
    have endpoint (a : E × Bool) :
        G'.dartVertex (numbering.edge a.1, a.2) = numbering.vertex (G.dartVertex a) := by
      rcases a with ⟨edge, side⟩
      cases side
      · exact numbering.src_eq edge
      · exact numbering.dst_eq edge
    change (map.rotationPermutation hmap).SameCycle d e ↔
      G'.dartVertex (numbering.edge (align.dart d).1, (align.dart d).2) =
        G'.dartVertex (numbering.edge (align.dart e).1, (align.dart e).2)
    rw [endpoint (align.dart d), endpoint (align.dart e)]
    exact (align.sameCycle_iff d e).trans numbering.vertex.injective.eq_iff.symm

section SumDarts

variable {left right : MapCode} {hl : left.WellFormed} {hr : right.WellFormed}
variable {H : MultiGraph W F}
variable (old : EdgeOccurrenceAlignment left hl G) (added : EdgeOccurrenceAlignment right hr H)

def sumDarts : Fin (left.disjointSum right).dartCount ≃ (E ⊕ F) × Bool :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr old.dart added.dart).trans
    (Equiv.sumProdDistrib E F Bool).symm)

private theorem sumDarts_left (d : Fin left.dartCount) :
    old.sumDarts added (finSumFinEquiv (Sum.inl d)) = (Sum.inl (old.dart d).1, (old.dart d).2) := by
  change (Equiv.sumCongr old.dart added.dart).trans (Equiv.sumProdDistrib E F Bool).symm
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sumDarts_right (d : Fin right.dartCount) :
    old.sumDarts added (finSumFinEquiv (Sum.inr d)) = (Sum.inr (added.dart d).1, (added.dart d).2) := by
  change (Equiv.sumCongr old.dart added.dart).trans (Equiv.sumProdDistrib E F Bool).symm
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr d))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem sumDarts_pairing (d : Fin (left.disjointSum right).dartCount) :
    old.sumDarts added ((left.disjointSum right).pairing d) =
      ((old.sumDarts added d).1, !(old.sumDarts added d).2) := by
  obtain ⟨x | x, rfl⟩ :=
    (finSumFinEquiv : Fin left.dartCount ⊕ Fin right.dartCount ≃
      Fin (left.disjointSum right).dartCount).surjective d
  · simp only [left.disjointSum_pairing_left, sumDarts_left, old.pairing_eq]
  · simp only [left.disjointSum_pairing_right, sumDarts_right, added.pairing_eq]

def summedVertex (d : Fin (left.disjointSum right).dartCount) : V ⊕ W :=
  (finSumFinEquiv.symm d).elim
    (fun d => Sum.inl (G.dartVertex (old.dart d)))
    (fun d => Sum.inr (H.dartVertex (added.dart d)))

theorem summedVertex_left (d : Fin left.dartCount) :
    old.summedVertex added (finSumFinEquiv (Sum.inl d)) = Sum.inl (G.dartVertex (old.dart d)) := by
  simp [summedVertex]

theorem summedVertex_right (d : Fin right.dartCount) :
    old.summedVertex added (finSumFinEquiv (Sum.inr d)) = Sum.inr (H.dartVertex (added.dart d)) := by
  simp [summedVertex]

set_option backward.isDefEq.respectTransparency false in
theorem summedVertex_sameCycle_iff (d e : Fin (left.disjointSum right).dartCount) :
    ((left.disjointSum right).rotationPermutation
      (left.disjointSum_wellFormed right hl hr)).SameCycle d e ↔
      old.summedVertex added d = old.summedVertex added e := by
  obtain ⟨x | x, rfl⟩ :=
    (finSumFinEquiv : Fin left.dartCount ⊕ Fin right.dartCount ≃
      Fin (left.disjointSum right).dartCount).surjective d
  all_goals
    obtain ⟨y | y, rfl⟩ :=
      (finSumFinEquiv : Fin left.dartCount ⊕ Fin right.dartCount ≃
        Fin (left.disjointSum right).dartCount).surjective e
  · simpa only [summedVertex_left, Sum.inl.injEq] using
      (left.disjointSum_sameVertex_left_iff right hl hr x y).trans (old.sameCycle_iff x y)
  · rw [summedVertex_left, summedVertex_right]
    exact ⟨fun h => (left.disjointSum_not_sameVertex_left_right right hl hr x y h).elim,
      fun h => (Sum.inl_ne_inr h).elim⟩
  · rw [summedVertex_right, summedVertex_left]
    exact ⟨fun h => (left.disjointSum_not_sameVertex_left_right right hl hr y x h.symm).elim,
      fun h => (Sum.inr_ne_inl h).elim⟩
  · simpa only [summedVertex_right, Sum.inr.injEq] using
      (left.disjointSum_sameVertex_right_iff right hl hr x y).trans (added.sameCycle_iff x y)

section DisjointSum

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
theorem disjointSum_dartVertex (d : Fin (left.disjointSum right).dartCount) :
    (G.disjointUnion H).dartVertex (old.sumDarts added d) = old.summedVertex added d := by
  obtain ⟨x | x, rfl⟩ :=
    (finSumFinEquiv : Fin left.dartCount ⊕ Fin right.dartCount ≃
      Fin (left.disjointSum right).dartCount).surjective d
  · rw [sumDarts_left, summedVertex_left]
    rcases old.dart x with ⟨edge, side⟩
    cases side <;> rfl
  · rw [sumDarts_right, summedVertex_right]
    rcases added.dart x with ⟨edge, side⟩
    cases side <;> rfl

/-- The disjoint sum of alignments keeps the numbered dart intervals and the
disjoint vertex and edge labels of both inputs. -/
def disjointSum : EdgeOccurrenceAlignment (left.disjointSum right)
    (left.disjointSum_wellFormed right hl hr) (G.disjointUnion H) where
  dart := old.sumDarts added
  pairing_eq := old.sumDarts_pairing added
  sameCycle_iff d e := by
    rw [disjointSum_dartVertex, disjointSum_dartVertex]
    exact old.summedVertex_sameCycle_iff added d e

end DisjointSum

end SumDarts

variable {left right : MapCode} {hl : left.WellFormed} {hr : right.WellFormed}
variable {H : RootedGraph W F}
variable (old : EdgeOccurrenceAlignment left hl G) (added : EdgeOccurrenceAlignment right hr H)

private theorem attachedVertex_eq (root : V) (d : Fin (left.disjointSum right).dartCount) :
    (G.attachRooted H root).dartVertex (old.sumDarts added d) =
      (old.summedVertex added d).elim Sum.inl (attachRootedVertex root) := by
  obtain ⟨x | x, rfl⟩ :=
    (finSumFinEquiv : Fin left.dartCount ⊕ Fin right.dartCount ≃
      Fin (left.disjointSum right).dartCount).surjective d
  · rw [sumDarts_left, summedVertex_left]
    rcases old.dart x with ⟨edge, side⟩
    cases side <;> rfl
  · rw [sumDarts_right, summedVertex_right]
    rcases added.dart x with ⟨edge, side⟩
    cases side <;> rfl

theorem sameCycle_swap_mul_iff_collapsed_labels
    {D B : Type*} [Fintype D] [DecidableEq D]
    (permutation : Equiv.Perm D) (label : D → B)
    (hlabel : ∀ d e, permutation.SameCycle d e ↔ label d = label e)
    (a b : D) (hne : label a ≠ label b) (d e : D) :
    let merged (x : D) := if label x = label b then label a else label x
    (Equiv.swap a b * permutation).SameCycle d e ↔ merged d = merged e := by
  let merged (x : D) := if label x = label b then label a else label x
  let joined := Equiv.swap a b * permutation
  change joined.SameCycle d e ↔ merged d = merged e
  have hswap (x : D) : merged (Equiv.swap a b x) = merged x := by
    by_cases hxa : x = a
    · subst x
      simp [merged]
    by_cases hxb : x = b
    · subst x
      simp [merged]
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hstable (x : D) : merged (joined x) = merged x := by
    change merged (Equiv.swap a b (permutation x)) = _
    rw [hswap]
    have hx := (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl permutation x)
    have h := (hlabel x (permutation x)).mp hx
    simp [merged, ← h]
  constructor
  · intro hcycle
    obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq
    have hpow (i : ℕ) : merged ((joined ^ i) d) = merged d := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstable, ih]
    exact (hpow n).symm.trans (congrArg merged hn)
  · intro hmerged
    have hsep : ¬ permutation.SameCycle a b := fun h => hne ((hlabel a b).mp h)
    have keep {x y : D} (h : label x = label y) : joined.SameCycle x y :=
      sameCycle_swap_mul_of_sameCycle_of_not_sameCycle hsep ((hlabel x y).mpr h)
    have hjoin : joined.SameCycle a b := sameCycle_swap_mul_of_not_sameCycle hsep
    by_cases hd : label d = label b <;> by_cases he : label e = label b
    · exact keep (hd.trans he.symm)
    · have hae : label a = label e := by simpa [merged, hd, he] using hmerged
      exact (keep hd).trans (hjoin.symm.trans (keep hae))
    · have hda : label d = label a := by simpa [merged, hd, he] using hmerged
      exact (keep hda).trans (hjoin.trans (keep he.symm))
    · exact keep (by simpa [merged, hd, he] using hmerged)

def includeUnmergedVertices : V ⊕ W ↪ V ⊕ (PUnit ⊕ W) where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  inj' := by rintro (a | a) (b | b) h <;> simp_all [Function.comp_def]

theorem include_attachedVertex_eq (root : V) (d : Fin (left.disjointSum right).dartCount) :
    includeUnmergedVertices ((G.attachRooted H root).dartVertex (old.sumDarts added d)) =
      if old.summedVertex added d = Sum.inr (Sum.inl PUnit.unit) then
        Sum.inl root else old.summedVertex added d := by
  rw [attachedVertex_eq]
  generalize old.summedVertex added d = v
  rcases v with v | (_ | v) <;> simp [includeUnmergedVertices, attachRootedVertex] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Joining the two actual root corners gives the incidence data of the
rooted occurrence graph. No new edge is created by the corner join. -/
def atCorners (root : V) (first : Fin left.dartCount) (second : Fin right.dartCount)
    (hfirst : G.dartVertex (old.dart first) = root)
    (hsecond : H.dartVertex (added.dart second) = Sum.inl PUnit.unit) :
    EdgeOccurrenceAlignment
      ((left.disjointSum right).joinVertexCorners
        (finSumFinEquiv (Sum.inl first)) (finSumFinEquiv (Sum.inr second)))
      ((left.disjointSum right).joinVertexCorners_wellFormed
        (left.disjointSum_wellFormed right hl hr)
        (finSumFinEquiv (Sum.inl first)) (finSumFinEquiv (Sum.inr second)))
      (G.attachRooted H root) where
  dart := old.sumDarts added
  pairing_eq := old.sumDarts_pairing added
  sameCycle_iff d e := by
    rw [joinVertexCorners_rotationPermutation,
      left.disjointSum_rotation_left right first,
      left.disjointSum_rotation_right right second]
    have hfst : old.summedVertex added (finSumFinEquiv (Sum.inl (left.rotation first))) =
        Sum.inl root := by
      rw [summedVertex_left, ← hfirst]
      have h := (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl (left.rotationPermutation hl) first)
      exact congrArg Sum.inl ((old.sameCycle_iff first (left.rotation first)).mp h).symm
    have hsnd : old.summedVertex added (finSumFinEquiv (Sum.inr (right.rotation second))) =
        Sum.inr (Sum.inl PUnit.unit) := by
      rw [summedVertex_right, ← hsecond]
      have h := (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl (right.rotationPermutation hr) second)
      exact congrArg Sum.inr ((added.sameCycle_iff second (right.rotation second)).mp h).symm
    have hne : old.summedVertex added (finSumFinEquiv (Sum.inl (left.rotation first))) ≠
        old.summedVertex added (finSumFinEquiv (Sum.inr (right.rotation second))) :=
      fun h => Sum.inl_ne_inr (hfst.symm.trans (h.trans hsnd))
    have hcycles := sameCycle_swap_mul_iff_collapsed_labels _
      (old.summedVertex added) (old.summedVertex_sameCycle_iff added) _ _ hne d e
    dsimp only at hcycles
    simp only [hfst, hsnd, ← include_attachedVertex_eq old added root] at hcycles
    exact hcycles.trans includeUnmergedVertices.injective.eq_iff


/-- Left darts keep their alignment after attaching at corners. -/
@[simp] theorem atCorners_dart_left (root : V)
    (first : Fin left.dartCount) (second : Fin right.dartCount)
    (hfirst : G.dartVertex (old.dart first) = root)
    (hsecond : H.dartVertex (added.dart second) = Sum.inl PUnit.unit)
    (d : Fin left.dartCount) :
    (old.atCorners added root first second hfirst hsecond).dart
      (finSumFinEquiv (Sum.inl d)) = (Sum.inl (old.dart d).1, (old.dart d).2) :=
  old.sumDarts_left added d

/-- Right darts keep their alignment after attaching at corners. -/
@[simp] theorem atCorners_dart_right (root : V)
    (first : Fin left.dartCount) (second : Fin right.dartCount)
    (hfirst : G.dartVertex (old.dart first) = root)
    (hsecond : H.dartVertex (added.dart second) = Sum.inl PUnit.unit)
    (d : Fin right.dartCount) :
    (old.atCorners added root first second hfirst hsecond).dart
      (finSumFinEquiv (Sum.inr d)) = (Sum.inr (added.dart d).1, (added.dart d).2) :=
  old.sumDarts_right added d

end EdgeOccurrenceAlignment
end SymPlGH.Source.MapCode

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom PlanarHom.Complexity PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly

end SymPlGH.Medial
