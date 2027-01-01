module

public import SymPlGH.Evaluation.Parity.OpenClass
public import SymPlGH.Evaluation.Parity.OpenSpider
public import SymPlGH.Evaluation.Parity.OpenWhite
public import SymPlGH.Problem.Reverse.ReverseFaceOrderedTensor
public import SymPlGH.Statement.FiniteGraphCode

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Eulerian source of the open face comparison

See Lemma 16.7: the faces of a connected Eulerian graph with edges are coloured
black and white with the outside white. A connected two-mark
graph with an ordered boundary drawing, all degrees even and an edge between
the two marks is written as the public Eulerian source (`eulerSource`): the
numbered graph code, plane by the drawing, with no conjugate edges. Its
computed checkerboard rows carry a white face visiting the two marks in order
(`exists_whiteRoot_visits` at the added mark edge), and the signed source
tensor at those visits, with the moment `W(deg v)` at every inner vertex, is
the class tensor `classTwoMark` (`signedTensor_eq_classTwoMark`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarCounting.Statement SymPlGH.ProjectingSpider SymPlGH.FiniteType
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [Fintype E] (Γ : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)

/-- The numbered code of the graph. -/
abbrev eulerCode : GraphCode := (fromPlanarHomGraph Γ).finiteCode

/-- Vertex numbers. -/
abbrev vnum : Fin 2 ⊕ V ≃ Fin (eulerCode Γ).vertices := Fintype.equivFin _

/-- The Eulerian code of a graph is valid. -/
theorem eulerCode_valid : (eulerCode Γ).Valid := (fromPlanarHomGraph Γ).finiteCode_valid

/-- Edge numbers in the mixed code. -/
def enum : E ≃ Fin (eulerCode Γ).toPlanarHomMixedCode.edges.length :=
  (fromPlanarHomGraph Γ).finiteCodeEdgeEquiv.trans
    (finCongr (by simp [GraphCode.toPlanarHomMixedCode]))

/-- The edge of the mixed code at `enum Γ e` joins the numbered source and target of `e`, with
    label `0`. -/
theorem mixed_get (e : E) :
    (eulerCode Γ).toPlanarHomMixedCode.edges.get (enum Γ e) =
      ((vnum Γ (Γ.src e)).val, ((vnum Γ (Γ.dst e)).val, 0)) := by
  have h := (fromPlanarHomGraph Γ).finiteCode_get e
  rw [List.get_eq_getElem] at h ⊢
  change (List.map (fun ends : ℕ × ℕ => (ends.1, (ends.2, 0))) (eulerCode Γ).edges)[(enum Γ e).val] = _
  rw [List.getElem_map]
  have h' : (eulerCode Γ).edges[(enum Γ e).val]'(by
      have := (enum Γ e).isLt
      simpa [GraphCode.toPlanarHomMixedCode] using this) =
      (((Fintype.equivFin (Fin 2 ⊕ V)) (Γ.src e)).val, ((Fintype.equivFin (Fin 2 ⊕ V)) (Γ.dst e)).val) := h
  rw [h']
  rfl

/-- The mixed multigraph of the code. -/
abbrev mixedGraph (valid : (eulerCode Γ).Valid) :=
  (eulerCode Γ).toPlanarHomMixedCode.toMultiGraph ((eulerCode Γ).toPlanarHomMixedCode_valid valid)

/-- The sources of the mixed graph are the numbered sources. -/
theorem mixedGraph_src (valid : (eulerCode Γ).Valid) (e : E) :
    (mixedGraph Γ valid).src (enum Γ e) = vnum Γ (Γ.src e) := by
  apply Fin.ext
  change ((eulerCode Γ).toPlanarHomMixedCode.edges.get (enum Γ e)).1 = _
  rw [mixed_get]

/-- The targets of the mixed graph are the numbered targets. -/
theorem mixedGraph_dst (valid : (eulerCode Γ).Valid) (e : E) :
    (mixedGraph Γ valid).dst (enum Γ e) = vnum Γ (Γ.dst e) := by
  apply Fin.ext
  change ((eulerCode Γ).toPlanarHomMixedCode.edges.get (enum Γ e)).2.1 = _
  rw [mixed_get]

/-- Edge numbers in the numbered code. -/
abbrev cnum : E ≃ Fin (eulerCode Γ).edges.length := (fromPlanarHomGraph Γ).finiteCodeEdgeEquiv

/-- The source of the code graph edge `cnum Γ e` is the numbered source of `e`. -/
theorem codeGraph_src (h : (eulerCode Γ).Valid) (e : E) :
    ((eulerCode Γ).toGraph h).src (cnum Γ e) = vnum Γ (Γ.src e) := by
  apply Fin.ext
  change ((eulerCode Γ).edges.get (cnum Γ e)).1 = _
  rw [(fromPlanarHomGraph Γ).finiteCode_get e]
  rfl

/-- The target of the code graph edge `cnum Γ e` is the numbered target of `e`. -/
theorem codeGraph_dst (h : (eulerCode Γ).Valid) (e : E) :
    ((eulerCode Γ).toGraph h).dst (cnum Γ e) = vnum Γ (Γ.dst e) := by
  apply Fin.ext
  change ((eulerCode Γ).edges.get (cnum Γ e)).2 = _
  rw [(fromPlanarHomGraph Γ).finiteCode_get e]
  rfl

/-- Degrees of the numbered code are those of the graph. -/
theorem codeGraph_degree (h : (eulerCode Γ).Valid) (u : Fin 2 ⊕ V) :
    ((eulerCode Γ).toGraph h).degree (vnum Γ u) = Γ.degree u := by
  unfold PlanarCounting.Statement.MultiGraph.degree PlanarHom.MultiGraph.degree
  congr 1
  · symm
    refine Finset.card_equiv (cnum Γ) fun e => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, codeGraph_src,
      EmbeddingLike.apply_eq_iff_eq]
  · symm
    refine Finset.card_equiv (cnum Γ) fun e => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, codeGraph_dst,
      EmbeddingLike.apply_eq_iff_eq]

/-- The public plane input of a planar graph. -/
abbrev eulerInput (planar : Γ.Planar) : PlaneGraphInput :=
  (fromPlanarHomGraph Γ).finitePlaneInput (fromPlanarHomGraph_isPlane planar)

/-- A planar graph with even degrees gives an Eulerian input. -/
theorem eulerInput_even (planar : Γ.Planar) (even : ∀ u, Even (Γ.degree u)) (h : (eulerCode Γ).Valid) :
    SymPlGH.GHStatement.GraphCode.EvenDegree (eulerInput Γ planar).val h := by
  intro v
  obtain ⟨u, rfl⟩ := (vnum Γ).surjective v
  change Even (((eulerCode Γ).toGraph h).degree (vnum Γ u))
  rw [codeGraph_degree]
  exact even u

/-- **The Eulerian source** of a planar graph with even degrees: the numbered
code with no conjugate edge. -/
abbrev eulerSource (planar : Γ.Planar) (even : ∀ u, Even (Γ.degree u)) : ReverseFaceEvenSource :=
  ⟨⟨eulerInput Γ planar, []⟩, eulerInput_even Γ planar even _⟩

/-- A connected graph has a connected numbered code. -/
theorem eulerCode_connected (conn : GraphConnected Γ) :
    (GraphComponentCode.support (eulerCode Γ).toPlanarHomMixedCode).Connected := by
  have adj (e : E) (hne : vnum Γ (Γ.src e) ≠ vnum Γ (Γ.dst e)) :
      (GraphComponentCode.support (eulerCode Γ).toPlanarHomMixedCode).Adj
        (vnum Γ (Γ.src e)) (vnum Γ (Γ.dst e)) := by
    refine ⟨fun h => hne (Fin.ext h), _, List.get_mem _ (enum Γ e), Or.inl ?_⟩
    rw [mixed_get]
    exact ⟨rfl, rfl⟩
  have reach : ∀ u v, Relation.EqvGen (SymPlGH.Algorithm.Pfaffian.EndpointStep Γ.src Γ.dst) u v →
      (GraphComponentCode.support (eulerCode Γ).toPlanarHomMixedCode).Reachable (vnum Γ u) (vnum Γ v) := by
    intro u v h
    induction h with
    | rel u v step =>
      obtain ⟨e, rfl, rfl⟩ := step
      by_cases same : vnum Γ (Γ.src e) = vnum Γ (Γ.dst e)
      · rw [same]
        exact SimpleGraph.Reachable.refl _
      · exact (adj e same).reachable
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨vnum Γ (.inl 0)⟩⟩
  obtain ⟨u, rfl⟩ := (vnum Γ).surjective a
  obtain ⟨v, rfl⟩ := (vnum Γ).surjective b
  exact reach u v (conn u v)

open SymPlGH.ProjectingSpider.ReverseFaceOrderedTensor (pinRows originalGraph)

/-- Pinning the first slots of a sum over colourings of `Fin 2 ⊕ V`. -/
theorem sum_pinned_marks {n : ℕ} (w : Fin 2 ⊕ V → Fin n → ℂ) (F : (Fin 2 ⊕ V → Fin n) → ℂ)
    (pin : Fin 2 → Fin n) :
    (∑ c : Fin 2 ⊕ V → Fin n, F c * ∏ u, (w u (c u) *
        ∏ i : Fin 2, if (Sum.inl i : Fin 2 ⊕ V) = u then (if pin i = c u then (1 : ℂ) else 0) else 1)) =
      ∑ a : V → Fin n, (∏ v, w (.inr v) (a v)) * ((∏ i, w (.inl i) (pin i)) * F (Sum.elim pin a)) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) V (Fin n)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have split (b : Fin 2 → Fin n) :
      (∏ u, (w u ((Equiv.sumArrowEquivProdArrow (Fin 2) V (Fin n)).symm (b, a) u) *
        ∏ i : Fin 2, if (Sum.inl i : Fin 2 ⊕ V) = u then
          (if pin i = (Equiv.sumArrowEquivProdArrow (Fin 2) V (Fin n)).symm (b, a) u then (1 : ℂ) else 0)
          else 1)) =
      (∏ i, (w (.inl i) (b i) * if pin i = b i then 1 else 0)) * ∏ v, w (.inr v) (a v) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Sum.inl.injEq]
      rw [Finset.prod_ite_eq' Finset.univ i]
      by_cases h : pin i = b i <;> simp [h]
    · refine Finset.prod_congr rfl fun v _ => ?_
      simp
  simp only [split]
  rw [Finset.sum_eq_single pin]
  · simp only [ite_true, mul_one]
    change F (Sum.elim pin a) * ((∏ i, w (.inl i) (pin i)) * ∏ v, w (.inr v) (a v)) = _
    ring
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ne.symm hi]), zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The signed source tensor is the class tensor** of the graph, at ports
on the two marks, with any vertex weights. -/
theorem signedTensor_eq {n : ℕ} (P : ProjectingHalf n) (planar : Γ.Planar) (even : ∀ u, Even (Γ.degree u))
    (valid : (eulerSource Γ planar even).val.1.val.Valid) (w : Fin 2 ⊕ V → Fin n → ℂ)
    (ports : Fin 2 ↪ Fin (eulerSource Γ planar even).val.1.val.vertices)
    (hports : ∀ i, ports i = vnum Γ (.inl i)) (pin : Fin 2 → Fin n) :
    reverseFaceSignedTensor P (eulerSource Γ planar even) valid ports (fun v => w ((vnum Γ).symm v)) pin =
      ∑ a : V → Fin n, (∏ v, w (.inr v) (a v)) *
        ((∏ i, w (.inl i) (pin i)) * ∏ e, P.H (Sum.elim pin a (Γ.src e)) (Sum.elim pin a (Γ.dst e))) := by
  rw [← sum_pinned_marks w (fun c => ∏ e, P.H (c (Γ.src e)) (c (Γ.dst e))) pin]
  simp only [reverseFaceSignedTensor, pinRows]
  have huniv : @Finset.univ (Fin (eulerCode Γ).vertices → Fin n)
      (@Pi.instFintype _ _ (Classical.decEq _) _ fun _ => Fin.fintype n) =
      @Finset.univ (Fin (eulerCode Γ).vertices → Fin n)
      (@Pi.instFintype _ _ (instDecidableEqFin _) _ fun _ => Fin.fintype n) := by
    congr
    exact Subsingleton.elim _ _
  erw [huniv]
  apply Fintype.sum_equiv (Equiv.arrowCongr (vnum Γ).symm (Equiv.refl (Fin n)))
  intro old
  have hsrc (e : E) : (originalGraph (eulerSource Γ planar even) valid).src (enum Γ e) = vnum Γ (Γ.src e) :=
    mixedGraph_src Γ valid e
  have hdst (e : E) : (originalGraph (eulerSource Γ planar even) valid).dst (enum Γ e) = vnum Γ (Γ.dst e) :=
    mixedGraph_dst Γ valid e
  congr 1
  · refine Fintype.prod_equiv (M := ℂ) (enum Γ).symm _ _ fun e' => ?_
    obtain ⟨e, rfl⟩ := (enum Γ).surjective e'
    have hs : reverseFacePublicSign (eulerSource Γ planar even).val.1.val
        (eulerSource Γ planar even).val.2 (enum Γ e) = false := rfl
    rw [hs]
    simp only [faceEdgeSign, Bool.false_eq_true, ite_false, Equiv.arrowCongr_apply, Equiv.coe_refl,
      Function.comp_apply, id, Equiv.symm_apply_apply, Equiv.symm_symm]
    rw [hsrc, hdst]
  · refine Fintype.prod_equiv (M := ℂ) (vnum Γ).symm _ _ fun v' => ?_
    obtain ⟨u, rfl⟩ := (vnum Γ).surjective v'
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id, Equiv.symm_apply_apply,
      Equiv.symm_symm, hports]
    refine congrArg (HMul.hMul _) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ite_congr (propext ⟨fun h => (vnum Γ).injective h, fun h => by rw [h]⟩) (fun _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)

end SymPlGH.Evaluation.Parity
