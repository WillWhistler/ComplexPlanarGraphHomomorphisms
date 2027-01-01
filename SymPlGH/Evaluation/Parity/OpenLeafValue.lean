module

public import SymPlGH.Evaluation.Parity.OpenLeafGraph
public import SymPlGH.Evaluation.Parity.OpenClass

/-!
# The value of the leaf graph

See Section 16. The sorted tensor of
the leaf graph at two row-shore marks with physical colours `x` is the sum over
physical colours `X` of the left vertices, pinned at the ports, and colours `Y`
of the right vertices, of the edge products, each leaf contributing the row sum
of `B` at its root (`leafTensor_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph SymPlGH SymPlGH.FiniteType
open SymPlGH.TwoSorted
open scoped BigOperators

open SymPlGH.TypedBoundaryPadding (pinWeight)
open SymPlGH (sortWeight boundaryWeightGraph)

/-- The typed value of a graph with ordered ports, as a pinned sum over
colourings of the original vertices. -/
theorem typed_reindexOrderedPorts {VS E' C K : Type} [Fintype VS] [Fintype E'] [Fintype C]
    [DecidableEq VS] [DecidableEq C]
    [CommSemiring K] (S : PlanarHom.MultiGraph VS E') (pS : Fin 2 ↪ VS) (W : E' → Matrix C C K)
    (tag : C → Fin 2) (sortS : VS → Fin 2) (hport : ∀ i, sortS (pS i) = 0) (pins : Fin 2 → C) :
    typedBoundaryGraphValue (reindexOrderedPorts S pS) W tag
        (Sum.elim (fun _ => 0) (fun v => sortS v.val)) pins =
      ∑ c : VS → C, (∏ i, if c (pS i) = pins i then (1 : K) else 0) *
        ((∏ v, if tag (c v) = sortS v then (1 : K) else 0) * ∏ e, W e (c (S.src e)) (c (S.dst e))) := by
  simp only [typedBoundaryGraphValue, SymPlGH.GHStatement.vertexWeightedGraphSum]
  have key : ∀ (F : (Fin 2 ⊕ {v // v ∉ Set.range pS} → C) → K),
      @Finset.sum _ _ _ (@Finset.univ _ (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a = b)) _
        fun _ => inferInstance)) F = ∑ x, F x := fun F => by
    congr
    exact Subsingleton.elim _ _
  rw [key]
  apply Fintype.sum_equiv (Equiv.arrowCongr (SymPlGH.orderedPortVertexEquiv pS) (Equiv.refl C))
  intro f
  rw [← (SymPlGH.orderedPortVertexEquiv pS).prod_comp (fun v =>
    if tag ((Equiv.arrowCongr (SymPlGH.orderedPortVertexEquiv pS) (Equiv.refl C) f) v) = sortS v then (1 : K) else 0)]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Equiv.symm_apply_apply,
    Fintype.prod_sum_type, SymPlGH.orderedPortVertexEquiv_port, SymPlGH.orderedPortVertexEquiv_private, hport]
  simp only [boundaryWeightGraph, sortWeight, pinWeight, Sum.elim_inl, Sum.elim_inr, mul_one,
    Finset.prod_mul_distrib, reindexOrderedPorts, PlanarHom.MultiGraph.reindex, Equiv.coe_refl,
    Equiv.refl_symm, id]
  have hp (i : Fin 2) : (SymPlGH.orderedPortVertexEquiv pS).symm (pS i) = Sum.inl i :=
    (SymPlGH.orderedPortVertexEquiv pS).symm_apply_apply (.inl i)
  simp only [hp]
  rw [show ∀ a b c d : K, a * b * c * d = b * (a * c * d) from fun a b c d => by ring]
  have it {p : Prop} (d₁ d₂ : Decidable p) : @ite K p d₁ 1 0 = @ite K p d₂ 1 0 :=
    ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  congr 1
  · exact Finset.prod_congr rfl fun _ _ => it _ _
  · congr 2 <;> exact Finset.prod_congr rfl fun _ _ => it _ _

/-- Summing colourings constrained to the image of an injection. -/
theorem sum_tagged {A B C K : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [Field K] (j : B → C) (hj : Function.Injective j) (P : C → Prop) [DecidablePred P]
    (hP : ∀ c, P c ↔ c ∈ Set.range j) (G : (A → C) → K) :
    (∑ c : A → C, (∏ a, if P (c a) then (1 : K) else 0) * G c) = ∑ X : A → B, G (fun a => j (X a)) := by
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have inj : Function.Injective (fun X : A → B => fun a => j (X a)) :=
    fun X Y h => funext fun a => hj (congrFun h a)
  rw [← Finset.sum_image (fun X _ Y _ h => inj h)]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hP]
  constructor
  · intro h
    choose X hX using h
    exact ⟨X, funext hX⟩
  · rintro ⟨X, rfl⟩ a
    exact ⟨X a, rfl⟩

variable (query : PlaneInput) (ports : Fin 2 ↪ Fin query.val.leftVertices)
  (k : Fin query.val.leftVertices → ℕ)

/-- The left end of a query edge. -/
abbrev qleft (e : Fin query.val.edges.length) : Fin query.val.leftVertices :=
  ⟨(query.val.edges.get e).1, (Classical.choose query.property e).1⟩

/-- The right end of a query edge. -/
abbrev qright (e : Fin query.val.edges.length) : Fin query.val.rightVertices :=
  ⟨(query.val.edges.get e).2, (Classical.choose query.property e).2⟩

/-- The `i`-th port of the leaf graph is the `i`-th query port. -/
theorem leafPorts_apply (i : Fin 2) : leafPorts query ports k i = Sum.inl (Sum.inl (ports i)) := rfl

/-- The source of an original edge `f` of the leaf graph is its left end in the query. -/
theorem leafGraph_src_inl (f : Fin query.val.edges.length) :
    (leafGraph query k).src (Sum.inl f) = Sum.inl (Sum.inl (qleft query f)) := rfl

/-- The target of an original edge `f` of the leaf graph is its right end in the query. -/
theorem leafGraph_dst_inl (f : Fin query.val.edges.length) :
    (leafGraph query k).dst (Sum.inl f) = Sum.inl (Sum.inr (qright query f)) := rfl

/-- The source of a leaf edge is the vertex of its leaf site. -/
theorem leafGraph_src_inr (s : Σ _ : LeafSite query k, Fin 1) :
    (leafGraph query k).src (Sum.inr s) = Sum.inl (Sum.inl s.1.1) := rfl

/-- The target of a leaf edge is the new leaf vertex. -/
theorem leafGraph_dst_inr (s : Σ _ : LeafSite query k, Fin 1) :
    (leafGraph query k).dst (Sum.inr s) = Sum.inr s := by
  obtain ⟨t, j⟩ := s
  fin_cases j
  rfl

/-- **The pinned sum of the leaf graph**: physical colours of the left
vertices pinned at the ports, colours of the right vertices, and one row sum
of `B` for every leaf. -/
theorem leaf_sum {L R K : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Field K]
    (Bm : Matrix L R K) (x : Fin 2 → L) :
    (∑ c : ShoreVertices query.val ⊕ (Σ _ : LeafSite query k, Fin 1) → L ⊕ R,
      (∏ i, if c (leafPorts query ports k i) = Sum.inl (x i) then (1 : K) else 0) *
        ((∏ v, if shoreOf (c v) = leafSort query k v then (1 : K) else 0) *
          ∏ e, doubleTable Bm (c ((leafGraph query k).src e)) (c ((leafGraph query k).dst e)))) =
      ∑ X : Fin query.val.leftVertices → L, (∏ i, if X (ports i) = x i then (1 : K) else 0) *
        ((∑ Y : Fin query.val.rightVertices → R, ∏ e, Bm (X (qleft query e)) (Y (qright query e))) *
          ∏ s : LeafSite query k, ∑ α, Bm (X s.1) α) := by
  let e := (Equiv.sumArrowEquivProdArrow (ShoreVertices query.val) (Σ _ : LeafSite query k, Fin 1) (L ⊕ R)).trans
    (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow (Fin query.val.leftVertices)
      (Fin query.val.rightVertices) (L ⊕ R)) (Equiv.refl _))
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have term (cl : Fin query.val.leftVertices → L ⊕ R) (cr : Fin query.val.rightVertices → L ⊕ R)
      (c1 : (Σ _ : LeafSite query k, Fin 1) → L ⊕ R) :
      ((∏ i, if e.symm ((cl, cr), c1) (leafPorts query ports k i) = Sum.inl (x i) then (1 : K) else 0) *
        ((∏ v, if shoreOf (e.symm ((cl, cr), c1) v) = leafSort query k v then (1 : K) else 0) *
          ∏ f, doubleTable Bm (e.symm ((cl, cr), c1) ((leafGraph query k).src f))
            (e.symm ((cl, cr), c1) ((leafGraph query k).dst f)))) =
      (∏ a, if shoreOf (cl a) = 0 then (1 : K) else 0) *
        ((∏ b, if shoreOf (cr b) = 1 then (1 : K) else 0) *
          ((∏ s, if shoreOf (c1 s) = 1 then (1 : K) else 0) *
            ((∏ i, if cl (ports i) = Sum.inl (x i) then (1 : K) else 0) *
              ((∏ f, doubleTable Bm (cl (qleft query f)) (cr (qright query f))) *
                ∏ s : Σ _ : LeafSite query k, Fin 1, doubleTable Bm (cl s.1.1) (c1 s))))) := by
    have ev : ∀ u, e.symm ((cl, cr), c1) u = Sum.elim (Sum.elim cl cr) c1 u := by
      rintro ((a | b) | s) <;> rfl
    simp only [ev, Fintype.prod_sum_type, leafSort, Sum.elim_inl, Sum.elim_inr, leafPorts_apply,
      leafGraph_src_inl, leafGraph_dst_inl, leafGraph_src_inr, leafGraph_dst_inr]
    ac_rfl
  simp only [term, ← Finset.mul_sum]
  have left0 : ∀ c : L ⊕ R, shoreOf c = 0 ↔ c ∈ Set.range (Sum.inl : L → L ⊕ R) := by
    rintro (a | b) <;> simp [shoreOf]
  have right1 : ∀ c : L ⊕ R, shoreOf c = 1 ↔ c ∈ Set.range (Sum.inr : R → L ⊕ R) := by
    rintro (a | b) <;> simp [shoreOf]
  rw [sum_tagged Sum.inl Sum.inl_injective _ left0]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sum_tagged Sum.inr Sum.inr_injective _ right1]
  simp only [sum_tagged Sum.inr Sum.inr_injective _ right1]
  simp only [doubleTable, Matrix.fromBlocks_apply₁₂, Sum.inl.injEq]
  simp only [← Finset.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Fintype.prod_sum (fun (s : Σ _ : LeafSite query k, Fin 1) α => Bm (X s.1.1) α), Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun t _ => by rw [Fin.prod_univ_one]

end SymPlGH.Evaluation.Parity
