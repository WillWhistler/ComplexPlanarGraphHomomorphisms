module

public import SymPlGH.Evaluation.Parity.OpenLeafGraph

/-!
# Right leaves at left vertices of a two-sorted code

Given a two-sorted graph code and a list of its left vertices, `withLeaves` appends one new right
vertex for each entry of the list, joined by one edge to that left vertex; `addLeaves Q c` puts
`c v` such leaves at every left vertex `v`. The new code is valid
(`withLeaves_valid`), keeps the connectivity of the multigraph (`withLeaves_connected`), and keeps
an ordered boundary drawing at the same left ports (`withLeaves_hasOrderedBoundary`): the leaves
are rooted single pendants attached in the sectors of their roots. Summing out the colour of a
leaf at `v` gives the row sum of the block at the colour of `v` (`withLeaves_value`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted (weightedEdgeTableValue PlaneInput)
open scoped BigOperators

namespace Leaves

variable (Q : SymPlGH.TwoSorted.GraphCode)

/-- The code with one new right vertex `r + i` for the `i`-th entry `v` of the list, joined to `v`
by the edge `(v, r + i)`, listed after the old edges. -/
def withLeaves (L : List (Fin Q.leftVertices)) : SymPlGH.TwoSorted.GraphCode :=
  ⟨Q.leftVertices, Q.rightVertices + L.length,
    Q.edges ++ List.ofFn fun i : Fin L.length => ((L.get i).val, Q.rightVertices + i.val)⟩

/-- The roots of `c v` leaves at every left vertex `v`, in the order of the left vertices. -/
def rootList (l : ℕ) (c : ℕ → ℕ) : List (Fin l) :=
  (List.finRange l).flatMap fun v => List.replicate (c v.val) v

/-- **Leaves at the left vertices**: `c v` new right vertices at every left vertex `v`, each joined
to `v` by one edge. -/
def addLeaves (c : ℕ → ℕ) : SymPlGH.TwoSorted.GraphCode := withLeaves Q (rootList Q.leftVertices c)

theorem rootList_count (l : ℕ) (c : ℕ → ℕ) (v : Fin l) : (rootList l c).count v = c v.val := by
  unfold rootList
  rw [List.count_flatMap]
  have h : (List.count v ∘ fun u : Fin l => List.replicate (c u.val) u) =
      fun u => if u = v then c u.val else 0 := by
    funext u
    simp [List.count_replicate]
  rw [h, ← Fin.sum_univ_def]
  simp

variable (L : List (Fin Q.leftVertices))

theorem withLeaves_length : (withLeaves Q L).edges.length = Q.edges.length + L.length := by
  simp [withLeaves]

/-- The edges of the code with leaves: the old edges, then one edge per leaf. -/
def leafEdge : Fin Q.edges.length ⊕ Fin L.length ≃ Fin (withLeaves Q L).edges.length :=
  finSumFinEquiv.trans (finCongr (withLeaves_length Q L).symm)

theorem get_old (e : Fin Q.edges.length) :
    (withLeaves Q L).edges.get (leafEdge Q L (.inl e)) = Q.edges.get e := by
  simp only [List.get_eq_getElem, leafEdge, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finCongr_apply,
    Fin.val_cast, Fin.val_castAdd]
  exact List.getElem_append_left _

theorem get_leaf (i : Fin L.length) :
    (withLeaves Q L).edges.get (leafEdge Q L (.inr i)) =
        ((L.get i).val, Q.rightVertices + i.val) := by
  simp only [List.get_eq_getElem, leafEdge, Equiv.trans_apply, finSumFinEquiv_apply_right,
    finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  simp [withLeaves, List.getElem_append_right]

variable {Q}

theorem withLeaves_valid (hQ : Q.Valid) : (withLeaves Q L).Valid := by
  intro e
  obtain ⟨f, rfl⟩ := (leafEdge Q L).surjective e
  rcases f with f | i
  · rw [get_old]
    have := hQ f
    exact ⟨this.1, by show _ < Q.rightVertices + L.length; omega⟩
  · rw [get_leaf]
    exact ⟨(L.get i).isLt, by show Q.rightVertices + i.val < Q.rightVertices + L.length; omega⟩

theorem addLeaves_valid (hQ : Q.Valid) (c : ℕ → ℕ) : (addLeaves Q c).Valid :=
  withLeaves_valid _ hQ

variable {L} (hQ : Q.Valid) (hv : (withLeaves Q L).Valid)

theorem old_fst (e : Fin Q.edges.length) :
    (⟨((withLeaves Q L).edges.get (leafEdge Q L (.inl e))).1, (hv _).1⟩ :
      Fin Q.leftVertices) = ⟨(Q.edges.get e).1, (hQ e).1⟩ :=
  Fin.ext (congrArg Prod.fst (get_old Q L e))

theorem old_snd (e : Fin Q.edges.length) :
    (⟨((withLeaves Q L).edges.get (leafEdge Q L (.inl e))).2, (hv _).2⟩ :
      Fin (Q.rightVertices + L.length)) = Fin.castAdd L.length ⟨(Q.edges.get e).2, (hQ e).2⟩ :=
  Fin.ext (congrArg Prod.snd (get_old Q L e))

theorem leaf_fst (i : Fin L.length) :
    (⟨((withLeaves Q L).edges.get (leafEdge Q L (.inr i))).1, (hv _).1⟩ :
      Fin Q.leftVertices) = L.get i :=
  Fin.ext (congrArg Prod.fst (get_leaf Q L i))

theorem leaf_snd (i : Fin L.length) :
    (⟨((withLeaves Q L).edges.get (leafEdge Q L (.inr i))).2, (hv _).2⟩ :
      Fin (Q.rightVertices + L.length)) = Fin.natAdd Q.rightVertices i :=
  Fin.ext (congrArg Prod.snd (get_leaf Q L i))

/-! ### Connectivity -/

/-- An old vertex as a vertex of the code with leaves. -/
def oldVertex : Fin Q.leftVertices ⊕ Fin Q.rightVertices →
    Fin (withLeaves Q L).leftVertices ⊕ Fin (withLeaves Q L).rightVertices :=
  Sum.map id (Fin.castAdd L.length)

theorem src_old (e : Fin Q.edges.length) :
    ((withLeaves Q L).toGraph hv).src (leafEdge Q L (.inl e)) = oldVertex ((Q.toGraph hQ).src e) :=
  congrArg Sum.inl (old_fst hQ hv e)

theorem dst_old (e : Fin Q.edges.length) :
    ((withLeaves Q L).toGraph hv).dst (leafEdge Q L (.inl e)) = oldVertex ((Q.toGraph hQ).dst e) :=
  congrArg Sum.inr (old_snd hQ hv e)

theorem src_leaf (i : Fin L.length) :
    ((withLeaves Q L).toGraph hv).src (leafEdge Q L (.inr i)) = Sum.inl (L.get i) :=
  congrArg Sum.inl (leaf_fst hv i)

theorem dst_leaf (i : Fin L.length) :
    ((withLeaves Q L).toGraph hv).dst (leafEdge Q L (.inr i)) =
      Sum.inr (Fin.natAdd Q.rightVertices i) :=
  congrArg Sum.inr (leaf_snd hv i)

theorem component_old {u v : Fin Q.leftVertices ⊕ Fin Q.rightVertices}
    (huv : (toPlanarHomGraph (Q.toGraph hQ)).componentSetoid Finset.univ u v) :
    (toPlanarHomGraph ((withLeaves Q L).toGraph hv)).componentSetoid Finset.univ
      (oldVertex u) (oldVertex v) := by
  induction huv with
  | rel u v h =>
    obtain ⟨e, -, rfl, rfl⟩ := h
    exact Relation.EqvGen.rel _ _
      ⟨leafEdge Q L (.inl e), Finset.mem_univ _, src_old hQ hv e, dst_old hQ hv e⟩
  | refl => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem exists_component_old (w : Fin (withLeaves Q L).leftVertices ⊕ Fin
    (withLeaves Q L).rightVertices) :
    ∃ u, (toPlanarHomGraph ((withLeaves Q L).toGraph hv)).componentSetoid Finset.univ w
      (oldVertex u) := by
  rcases w with a | j
  · exact ⟨.inl a, Relation.EqvGen.refl _⟩
  · induction j using Fin.addCases (m := Q.rightVertices) (n := L.length) with
    | left j => exact ⟨.inr j, Relation.EqvGen.refl _⟩
    | right i =>
      refine ⟨.inl (L.get i), Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)⟩
      exact ⟨leafEdge Q L (.inr i), Finset.mem_univ _, src_leaf hv i, dst_leaf hv i⟩

/-- **Leaves keep connectivity.** -/
theorem withLeaves_connected
    (h : ∀ u v, (toPlanarHomGraph (Q.toGraph hQ)).componentSetoid Finset.univ u v) :
    ∀ u v, (toPlanarHomGraph ((withLeaves Q L).toGraph hv)).componentSetoid Finset.univ u v := by
  intro u v
  obtain ⟨u₀, hu⟩ := exists_component_old hv u
  obtain ⟨v₀, hv₀⟩ := exists_component_old hv v
  exact Relation.EqvGen.trans _ _ _ hu
    (Relation.EqvGen.trans _ _ _ (component_old hQ hv (h u₀ v₀)) (Relation.EqvGen.symm _ _ hv₀))

/-! ### The ordered boundary -/

/-- The code with leaves is the attachment of one rooted single pendant per leaf. -/
def attachEquiv :
    IncidenceEquiv ((toPlanarHomGraph (Q.toGraph hQ)).attachFamily
        (fun s : Fin L.length => Sum.inl (L.get s)) (fun _ => RootedGraph.singlePendant))
      (toPlanarHomGraph ((withLeaves Q L).toGraph hv)) where
  vertex := (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique (Fin L.length) fun _ => Fin 1)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))
  edge := (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaUnique (Fin L.length) fun _ => Fin 1)).trans
    (leafEdge Q L)
  src_eq := by
    rintro (e | ⟨i, f⟩)
    · exact src_old hQ hv e
    · exact src_leaf hv i
  dst_eq := by
    rintro (e | ⟨i, f⟩)
    · exact dst_old hQ hv e
    · exact dst_leaf hv i

/-- **Leaves keep an ordered boundary drawing** at left ports, and the code with leaves is plane. -/
theorem withLeaves_hasOrderedBoundary (input : PlaneInput) {n : ℕ}
    (ports : Fin n ↪ Fin input.val.leftVertices)
    (ordered : input.HasOrderedBoundary (ports.trans Function.Embedding.inl))
    (L : List (Fin input.val.leftVertices)) :
    ∃ plane : ∃ h : (withLeaves input.val L).Valid, ((withLeaves input.val L).toGraph h).IsPlane,
      PlaneInput.HasOrderedBoundary ⟨withLeaves input.val L, plane⟩
          (ports.trans Function.Embedding.inl) := by
  obtain ⟨d, nonnegative, inside, axis, order⟩ := ordered
  let hQ := Classical.choose input.property
  let D₁ : SymPlGH.OrderedPortDrawing (toPlanarHomGraph (input.val.toGraph hQ))
      (ports.trans Function.Embedding.inl) := ⟨d, nonnegative, inside, axis, order⟩
  obtain ⟨D₂⟩ := D₁.nonempty_attachFamily (fun s : Fin L.length => Sum.inl (L.get s))
    (fun _ => RootedGraph.singlePendant) (fun _ => ⟨SymPlGH.Evaluation.Parity.pendantPortDrawing⟩)
  have hv := withLeaves_valid L hQ
  let D₃ := D₂.transport (attachEquiv hQ hv)
  refine ⟨⟨hv, ⟨fromPlanarHomDrawing D₃.drawing⟩⟩, D₃.drawing, D₃.nonnegative, D₃.curves,
    fun i => D₃.axis i, D₃.order⟩

/-- `withLeaves_connected` for `c v` leaves at every left vertex `v`. -/
theorem addLeaves_connected (c : ℕ → ℕ) (hv : (addLeaves Q c).Valid)
    (h : ∀ u v, (toPlanarHomGraph (Q.toGraph hQ)).componentSetoid Finset.univ u v) :
    ∀ u v, (toPlanarHomGraph ((addLeaves Q c).toGraph hv)).componentSetoid Finset.univ u v :=
  withLeaves_connected (L := rootList Q.leftVertices c) hQ hv h

/-- `withLeaves_hasOrderedBoundary` for `c v` leaves at every left vertex `v`. -/
theorem addLeaves_hasOrderedBoundary (input : PlaneInput) {n : ℕ}
    (ports : Fin n ↪ Fin input.val.leftVertices)
    (ordered : input.HasOrderedBoundary (ports.trans Function.Embedding.inl)) (c : ℕ → ℕ) :
    ∃ plane : ∃ h : (addLeaves input.val c).Valid, ((addLeaves input.val c).toGraph h).IsPlane,
      PlaneInput.HasOrderedBoundary ⟨addLeaves input.val c, plane⟩
          (ports.trans Function.Embedding.inl) :=
  withLeaves_hasOrderedBoundary input ports ordered _

/-! ### The value -/

theorem prod_get_eq_prod_pow_count {M : Type*} [CommMonoid M] {l : ℕ} (L : List (Fin l))
    (g : Fin l → M) : ∏ i : Fin L.length, g (L.get i) = ∏ v, g v ^ L.count v := by
  simp only [List.get_eq_getElem]
  rw [Fin.prod_univ_fun_getElem, Finset.prod_list_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro v _ hv
  rw [List.count_eq_zero.2 (by simpa using hv), pow_zero]

theorem leaf_summand {C R K : Type*} [CommSemiring K] (A : C → R → K)
    (w : Fin Q.leftVertices → C → K)
    (a : Fin Q.leftVertices → C) (b : Fin Q.rightVertices → R) (d : Fin L.length → R) :
    (∏ e : Fin (withLeaves Q L).edges.length,
        A (a ⟨((withLeaves Q L).edges.get e).1, (hv e).1⟩)
          (Fin.appendEquiv Q.rightVertices L.length (b, d)
            ⟨((withLeaves Q L).edges.get e).2, (hv e).2⟩)) *
      (∏ v : Fin Q.leftVertices, w v (a v)) *
        ∏ _v : Fin (withLeaves Q L).rightVertices, (1 : K) =
      ((∏ e : Fin Q.edges.length,
          A (a ⟨(Q.edges.get e).1, (hQ e).1⟩) (b ⟨(Q.edges.get e).2, (hQ e).2⟩)) *
        (∏ v : Fin Q.leftVertices, w v (a v))) * ∏ i, A (a (L.get i)) (d i) := by
  rw [← Fintype.prod_equiv (leafEdge Q L) _ _ (fun _ => rfl), Fintype.prod_sum_type]
  simp only [old_fst hQ hv, old_snd hQ hv, leaf_fst hv, leaf_snd hv, Fin.appendEquiv_apply,
    Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one]
  ring

/-- **Summing out the leaves**: with a constant block, left weights `w` and right weights `1`, the
value of the code with leaves is the value of the code with left weight `w v x` times the
`count v`-th power of the row sum `∑ α, A x α`, `count v` being the number of leaves at `v`. -/
theorem withLeaves_value {C R K : Type*} [Fintype C] [Fintype R] [CommSemiring K]
    (A : C → R → K) (w : Fin Q.leftVertices → C → K) :
    weightedEdgeTableValue (withLeaves Q L) hv (fun _ => A) w (fun _ _ => 1) =
      weightedEdgeTableValue Q hQ (fun _ => A)
        (fun v x => w v x * (∑ α, A x α) ^ L.count v) (fun _ _ => 1) := by
  unfold weightedEdgeTableValue
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Fintype.sum_equiv (Fin.appendEquiv Q.rightVertices L.length) _ _
      (fun _ => rfl)).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine (Fintype.sum_congr _ _ (leaf_summand hQ hv A w a b)).trans ?_
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i α => A (a (L.get i)) α),
    prod_get_eq_prod_pow_count L (fun x => ∑ α, A (a x) α)]
  simp only [Finset.prod_mul_distrib, Finset.prod_const_one, mul_one]
  ring

/-- `withLeaves_value` for `c v` leaves at every left vertex `v`. -/
theorem addLeaves_value {C R K : Type*} [Fintype C] [Fintype R] [CommSemiring K] (c : ℕ → ℕ)
    (hv : (addLeaves Q c).Valid) (A : C → R → K) (w : Fin Q.leftVertices → C → K) :
    weightedEdgeTableValue (addLeaves Q c) hv (fun _ => A) w (fun _ _ => 1) =
      weightedEdgeTableValue Q hQ (fun _ => A)
        (fun v x => w v x * (∑ α, A x α) ^ c v.val) (fun _ _ => 1) := by
  have := withLeaves_value (L := rootList Q.leftVertices c) hQ hv A w
  simp only [rootList_count] at this
  exact this

end Leaves

end SymPlGH.Paper.Witnesses
