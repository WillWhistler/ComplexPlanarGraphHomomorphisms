module

public import SymPlGH.Structure.Primary.PlaneNetworkGadget
public import SymPlGH.Geometry.ApexSublist

/-!
# The tensor of the actual gadget of a plane network

See Section 10. The tensor of `PlaneNetwork.realGadget` is the occurrence sum of the
realized graph (`ResidueBoundaryGadget.occurrenceSum_eq_tensor`). Read on colours of the two
shores (`weightedPinned_eq_shoreSum`), the copies of an edge multiply to the power of its
exponent and the sum over the colour of the middle vertex of a path is the path table, so
the tensor is exactly the tensor of the network (`realGadget_tensor`).

* `sublistNetworkGadgets`, `planeNetworkGadgets`: every legal network with sublist or exact
  apex rows is the tensor of an actual gadget, through the realization of apex rows
  as ordered drawings (`SymPlGH.orderedBoundaryDrawing_of_apexRows_sublist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag)
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

variable {l r : ℕ}

/-- **Occurrence sums on the two shores.** On a graph whose edges run from side `false` to
side `true`, the side-supported occurrence sum of the symmetric block is the sum over
colourings by the two shores, with the fields read on the declared shores. -/
theorem weightedPinned_eq_shoreSum {P : Presentation l r} {X Ed : Type} [Fintype X] [Fintype Ed]
    (G : MultiGraph X Ed) (side : X → Bool) (hs : ∀ e, side (G.src e) = false)
    (hd : ∀ e, side (G.dst e) = true) (W : X → Fin l ⊕ Fin r → P.field.K) {n : ℕ}
    (ports : Fin n → X) (x : Fin n → Fin l ⊕ Fin r) :
    weightedPinnedGraphValue G (symmetricBlock P.block)
        (fun u => sideSupportedWeight (side u) (fun z => W u (finSumFinEquiv.symm z))) ports
        (finSumFinEquiv ∘ x) =
      ∑ c : X → Fin l ⊕ Fin r, (∏ i, if c (ports i) = x i then (1 : P.field.K) else 0) *
        (∏ u, if shoreSide (c u) = side u then W u (c u) else 0) *
        ∏ e, PlaneNetwork.edgeTable P (c (G.src e)) (c (G.dst e)) := by
  unfold weightedPinnedGraphValue
  refine Fintype.sum_equiv (M := P.field.K) (Equiv.arrowCongr (Equiv.refl X) finSumFinEquiv.symm) _ _
    (fun a => ?_)
  let c : X → Fin l ⊕ Fin r := fun u => finSumFinEquiv.symm (a u)
  have ha (u : X) : a u = finSumFinEquiv (c u) := (Equiv.apply_symm_apply _ _).symm
  change _ = (∏ i, if c (ports i) = x i then (1 : P.field.K) else 0) *
      (∏ u, if shoreSide (c u) = side u then W u (c u) else 0) *
      ∏ e, PlaneNetwork.edgeTable P (c (G.src e)) (c (G.dst e))
  have weights : (∏ u, sideSupportedWeight (side u) (fun z => W u (finSumFinEquiv.symm z)) (a u)) =
      ∏ u, if shoreSide (c u) = side u then W u (c u) else 0 := by
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [ha, sideSupportedWeight, TwinPhaseCompletionData.nativeColourTag_finSumFinEquiv,
      Equiv.symm_apply_apply]
    by_cases h : shoreSide (c u) = side u
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (fun eq => h (boolShoreTag_injective eq)), ite_eq_right h]
  by_cases typed : ∀ u, shoreSide (c u) = side u
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ weights) ?_
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [ha, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [ha, ha]
      have s1 := (typed (G.src e)).trans (hs e)
      have s2 := (typed (G.dst e)).trans (hd e)
      rcases hc1 : c (G.src e) with a1 | b1 <;> rcases hc2 : c (G.dst e) with a2 | b2 <;>
        rw [hc1] at s1 <;> rw [hc2] at s2 <;> simp_all [shoreSide, PlaneNetwork.edgeTable, symmetricBlock]
  · push Not at typed
    obtain ⟨u, hu⟩ := typed
    have zero : (∏ u, if shoreSide (c u) = side u then W u (c u) else (0 : P.field.K)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)
    have zero' : (∏ u, sideSupportedWeight (side u) (fun z => W u (finSumFinEquiv.symm z)) (a u)) = 0 :=
      weights.trans zero
    simp only [zero', zero, mul_zero, zero_mul]

namespace PlaneNetwork

variable {P : Presentation l r} {n : ℕ} (N : PlaneNetwork P n)

/-- The fields of a realized vertex at a colour of either shore. -/
def realMark (u : N.RVertex) : Fin l ⊕ Fin r → P.field.K
  | .inl a => gradedProductTable P.leftFields (N.realLeftWord u) a
  | .inr b => gradedProductTable P.rightFields (N.realRightWord u) b

/-- The occurrence field at a vertex is the merged shore weight of its word. -/
theorem occurrence_field (u : N.RVertex) :
    sideSupportedWeight (shoreSide (N.occurrence.vertexNumber u))
        (mergeShoreWeights
          (fun a => gradedProductTable P.leftFields (N.realLeftWord (N.occurrence.leftNumber.symm a).val))
          (fun b => gradedProductTable P.rightFields (N.realRightWord (N.occurrence.rightNumber.symm b).val))
          (N.occurrence.vertexNumber u)) =
      sideSupportedWeight (N.realSide u) (fun z => N.realMark u (finSumFinEquiv.symm z)) := by
  have hs : shoreSide (N.occurrence.vertexNumber u) = N.realSide u := N.occurrence.vertexNumber_side u
  rw [hs]
  funext z
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective z
  unfold sideSupportedWeight
  rw [TwinPhaseCompletionData.nativeColourTag_finSumFinEquiv]
  simp only [Equiv.symm_apply_apply]
  by_cases h : shoreSide w = N.realSide u
  · rw [ite_eq_left (by rw [h]), ite_eq_left (by rw [h])]
    cases hu : N.realSide u
    · have read := N.occurrence.vertexNumber_left ⟨u, hu⟩
      change N.occurrence.vertexNumber u = _ at read
      rw [read]
      rcases w with a | b
      · simp only [mergeShoreWeights_left, Equiv.symm_apply_apply, realMark]
      · rw [hu] at h; cases h
    · have read := N.occurrence.vertexNumber_right ⟨u, hu⟩
      change N.occurrence.vertexNumber u = _ at read
      rw [read]
      rcases w with a | b
      · rw [hu] at h; cases h
      · simp only [mergeShoreWeights_right, Equiv.symm_apply_apply, realMark]
  · rw [ite_eq_right (fun eq => h (boolShoreTag_injective eq)),
      ite_eq_right (fun eq => h (boolShoreTag_injective eq))]

/-- The tensor of the realized gadget as a sum over colourings of the realized graph. -/
theorem realGadget_tensor_eq_shoreSum (R : ResiduePalette P) (legal : N.Legal R)
    (D : OrderedPortDrawing N.realGraph N.realPorts) (x : Fin n → Fin l ⊕ Fin r) :
    (N.realGadget R legal D).tensor x =
      ∑ c : N.RVertex → Fin l ⊕ Fin r, (∏ i, if c (N.realPorts i) = x i then (1 : P.field.K) else 0) *
        (∏ u, if shoreSide (c u) = N.realSide u then N.realMark u (c u) else 0) *
        ∏ e, edgeTable P (c (N.realGraph.src e)) (c (N.realGraph.dst e)) := by
  rw [← (N.realGadget R legal D).occurrenceSum_eq_tensor x]
  refine (weightedPinnedGraphValue_reindex N.occurrence.numbering.symm _ _ _ _).trans ?_
  have ports : N.occurrence.numbering.symm.vertex ∘ (N.realGadget R legal D).ports = N.realPorts := by
    funext i
    exact N.occurrence.vertexNumber.symm_apply_apply (N.realPorts i)
  have fields : (fun v => sideSupportedWeight (shoreSide v)
      (mergeShoreWeights
        (fun a => gradedProductTable P.leftFields ((N.realGadget R legal D).input.leftMarks a))
        (fun b => gradedProductTable P.rightFields ((N.realGadget R legal D).input.rightMarks b)) v)) ∘
      N.occurrence.numbering.symm.vertex.symm =
      fun u => sideSupportedWeight (N.realSide u) (fun z => N.realMark u (finSumFinEquiv.symm z)) := by
    funext u
    exact N.occurrence_field u
  rw [ports]
  convert (congrArg (fun f => weightedPinnedGraphValue N.realGraph (symmetricBlock P.block) f N.realPorts
    (finSumFinEquiv ∘ x)) fields).trans (weightedPinned_eq_shoreSum N.realGraph N.realSide
    N.realSide_src N.realSide_dst N.realMark N.realPorts x) using 2
  all_goals first | rfl | (congr 1; exact Subsingleton.elim _ _)

/-- A product of indicators is the indicator of the conjunction. -/
theorem prod_indicator {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : P.field.K) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ite_eq_right (fun all => hi (all i))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The copies of a realized edge multiply to the power of its exponent. -/
theorem real_edges (c : N.RVertex → Fin l ⊕ Fin r) :
    (∏ e, edgeTable P (c (N.realGraph.src e)) (c (N.realGraph.dst e))) =
      ∏ e : N.E ⊕ N.Site, edgeTable P (c (N.orientedGraph.src e)) (c (N.orientedGraph.dst e)) ^ N.count e := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [realGraph, MultiGraph.replicateOccurrences, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The sum over the colour of the middle vertex of a path is its path table. -/
theorem site_sum (cb : Fin n ⊕ N.V → Fin l ⊕ Fin r) (s : N.Site) :
    (∑ z : Fin l ⊕ Fin r, (if shoreSide z = N.realSide (.inr s) then (1 : P.field.K) else 0) *
      (edgeTable P (Sum.elim cb (fun _ => z) (N.orientedGraph.src (.inl s.val)))
          (Sum.elim cb (fun _ => z) (N.orientedGraph.dst (.inl s.val))) ^ N.count (.inl s.val) *
        edgeTable P (Sum.elim cb (fun _ => z) (N.orientedGraph.src (.inr s)))
          (Sum.elim cb (fun _ => z) (N.orientedGraph.dst (.inr s))) ^ N.count (.inr s))) =
      kindTable P (N.kind s.val) (N.side (N.src s.val)) (cb (N.src s.val)) (cb (N.dst s.val)) := by
  obtain ⟨α, β, hk⟩ := s.property
  have hp : N.IsPath s.val := s.property
  simp only [count, hk, EdgeKind.ends]
  rw [Fintype.sum_sum_type]
  cases hs : N.side (N.src s.val)
  · have f1 : N.flip (.inl s.val) = false := by simp [flip, hs]
    have f2 : N.flip (.inr s) = true := by simp [flip, hs]
    simp only [orientedGraph, f1, f2, Bool.false_eq_true, ite_false, ite_true, subGraph_src_inl,
      subGraph_dst_inl, dite_eq_left hp, subGraph_src_inr, subGraph_dst_inr, realSide, Sum.elim_inl,
      Sum.elim_inr, hs, Bool.not_false, shoreSide, kindTable]
    simp
  · have f1 : N.flip (.inl s.val) = true := by simp [flip, hp, hs]
    have f2 : N.flip (.inr s) = false := by simp [flip, hs]
    simp only [orientedGraph, f1, f2, Bool.false_eq_true, ite_false, ite_true, subGraph_src_inl,
      subGraph_dst_inl, dite_eq_left hp, subGraph_src_inr, subGraph_dst_inr, realSide, Sum.elim_inl,
      Sum.elim_inr, hs, Bool.not_true, shoreSide, kindTable]
    simp

/-- Both ends of a site edge are base vertices or the site. -/
theorem orientedEnds_site (s : N.Site) (e0 : N.E ⊕ N.Site) (he : e0 = .inl s.val ∨ e0 = .inr s) :
    (∃ u, N.orientedGraph.src e0 = .inl u ∨ N.orientedGraph.src e0 = .inr s) ∧
    (∃ u, N.orientedGraph.dst e0 = .inl u ∨ N.orientedGraph.dst e0 = .inr s) := by
  have hp : N.IsPath s.val := s.property
  rcases he with rfl | rfl
  · simp only [orientedGraph, subGraph_src_inl, subGraph_dst_inl, dite_eq_left hp]
    cases N.flip (.inl s.val)
    · exact ⟨⟨N.src s.val, .inl rfl⟩, ⟨N.src s.val, .inr rfl⟩⟩
    · exact ⟨⟨N.src s.val, .inr rfl⟩, ⟨N.src s.val, .inl rfl⟩⟩
  · simp only [orientedGraph, subGraph_src_inr, subGraph_dst_inr]
    cases N.flip (.inr s)
    · exact ⟨⟨N.dst s.val, .inr rfl⟩, ⟨N.dst s.val, .inl rfl⟩⟩
    · exact ⟨⟨N.dst s.val, .inl rfl⟩, ⟨N.dst s.val, .inr rfl⟩⟩

/-- A colouring on the base and one site is read through the site colour. -/
theorem elim_site (cb : Fin n ⊕ N.V → Fin l ⊕ Fin r) (cs : N.Site → Fin l ⊕ Fin r) (s : N.Site)
    (v : N.RVertex) (hv : (∃ u, v = .inl u) ∨ v = .inr s) :
    Sum.elim cb cs v = Sum.elim cb (fun _ => cs s) v := by
  rcases hv with ⟨u, rfl⟩ | rfl <;> rfl

/-- The edges of a direct kind read the network table. -/
theorem direct_factor (c : N.RVertex → Fin l ⊕ Fin r) (e : N.E) (hp : ¬ N.IsPath e) :
    edgeTable P (c (N.orientedGraph.src (.inl e))) (c (N.orientedGraph.dst (.inl e))) ^ N.count (.inl e) =
      kindTable P (N.kind e) (N.side (N.src e)) (c (.inl (N.src e))) (c (.inl (N.dst e))) := by
  obtain ⟨p, hk⟩ : ∃ p, N.kind e = .direct p := by
    rcases hk : N.kind e with p | ⟨α, β⟩
    · exact ⟨p, rfl⟩
    · exact absurd (N.isPath_of_kind hk) hp
  have fl : N.flip (.inl e) = false := by simp [flip, hp]
  simp only [orientedGraph, fl, Bool.false_eq_true, ite_false, subGraph_src_inl, subGraph_dst_inl,
    dite_eq_right hp, count, hk, EdgeKind.ends, kindTable]

/-- The left word value is the mark value on the left. -/
theorem leftWord_value (s : Bool) (w : List (ShoreMark P s)) (a : Fin l) (h : s = false) :
    gradedProductTable P.leftFields (leftWord s w) a = markValue P s w (.inl a) := by
  subst h
  rw [gradedProductTable_apply]
  rfl

/-- The right word value is the mark value on the right. -/
theorem rightWord_value (s : Bool) (w : List (ShoreMark P s)) (b : Fin r) (h : s = true) :
    gradedProductTable P.rightFields (rightWord s w) b = markValue P s w (.inr b) := by
  subst h
  rw [gradedProductTable_apply]
  rfl

/-- The fields at a private vertex on its declared shore. -/
theorem mark_factor (v : N.V) (z : Fin l ⊕ Fin r) :
    (if shoreSide z = N.realSide (.inl (.inr v)) then N.realMark (.inl (.inr v)) z else 0) =
      (if shoreSide z = N.side (.inr v) then (1 : P.field.K) else 0) *
        markValue P (N.side (.inr v)) (N.marks v) z := by
  change (if shoreSide z = N.side (.inr v) then N.realMark (.inl (.inr v)) z else 0) = _
  by_cases h : shoreSide z = N.side (.inr v)
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    rcases z with a | b
    · change gradedProductTable P.leftFields (leftWord (N.side (.inr v)) (N.marks v)) a = _
      exact leftWord_value _ _ _ h.symm
    · change gradedProductTable P.rightFields (rightWord (N.side (.inr v)) (N.marks v)) b = _
      exact rightWord_value _ _ _ h.symm
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- A product over the edges splits into the direct edges and the paths. -/
theorem prod_edges (g : N.E → P.field.K) :
    (∏ e, g e) = (∏ e ∈ Finset.univ.filter (fun e => ¬ N.IsPath e), g e) * ∏ t : N.Site, g t.val := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ N.IsPath g, mul_comm]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.filter N.IsPath) (fun e => by simp) g)

/-- **The sum over the middle vertices** of all paths gives the product of the network
tables. -/
theorem sites_sum (cb : Fin n ⊕ N.V → Fin l ⊕ Fin r) :
    (∑ cs : N.Site → Fin l ⊕ Fin r,
      (∏ t, if shoreSide (cs t) = N.realSide (.inr t) then N.realMark (.inr t) (cs t) else 0) *
      ∏ e0 : N.E ⊕ N.Site, edgeTable P (Sum.elim cb cs (N.orientedGraph.src e0))
        (Sum.elim cb cs (N.orientedGraph.dst e0)) ^ N.count e0) =
      ∏ e, kindTable P (N.kind e) (N.side (N.src e)) (cb (N.src e)) (cb (N.dst e)) := by
  let g (cs : N.Site → Fin l ⊕ Fin r) (e0 : N.E ⊕ N.Site) : P.field.K :=
    edgeTable P (Sum.elim cb cs (N.orientedGraph.src e0)) (Sum.elim cb cs (N.orientedGraph.dst e0)) ^
      N.count e0
  let D := ∏ e ∈ Finset.univ.filter (fun e => ¬ N.IsPath e),
    kindTable P (N.kind e) (N.side (N.src e)) (cb (N.src e)) (cb (N.dst e))
  let h (t : N.Site) (z : Fin l ⊕ Fin r) : P.field.K :=
    (if shoreSide z = N.realSide (.inr t) then (1 : P.field.K) else 0) *
      (edgeTable P (Sum.elim cb (fun _ => z) (N.orientedGraph.src (.inl t.val)))
          (Sum.elim cb (fun _ => z) (N.orientedGraph.dst (.inl t.val))) ^ N.count (.inl t.val) *
        edgeTable P (Sum.elim cb (fun _ => z) (N.orientedGraph.src (.inr t)))
          (Sum.elim cb (fun _ => z) (N.orientedGraph.dst (.inr t))) ^ N.count (.inr t))
  have term (cs : N.Site → Fin l ⊕ Fin r) :
      (∏ t, if shoreSide (cs t) = N.realSide (.inr t) then N.realMark (.inr t) (cs t) else 0) *
        ∏ e0, g cs e0 = D * ∏ t, h t (cs t) := by
    rw [Fintype.prod_sum_type, prod_edges]
    have direct : (∏ e ∈ Finset.univ.filter (fun e => ¬ N.IsPath e), g cs (.inl e)) = D := by
      refine Finset.prod_congr rfl fun e he => ?_
      exact N.direct_factor (Sum.elim cb cs) e (Finset.mem_filter.mp he).2
    rw [direct]
    have marks (t : N.Site) : (if shoreSide (cs t) = N.realSide (.inr t) then N.realMark (.inr t) (cs t) else 0) =
        if shoreSide (cs t) = N.realSide (.inr t) then (1 : P.field.K) else 0 := by
      split_ifs
      · rcases cs t with a | b <;> simp [realMark, realLeftWord, realRightWord, gradedProductTable]
      · rfl
    have local_ (t : N.Site) (e0 : N.E ⊕ N.Site) (he : e0 = .inl t.val ∨ e0 = .inr t) :
        g cs e0 = edgeTable P (Sum.elim cb (fun _ => cs t) (N.orientedGraph.src e0))
          (Sum.elim cb (fun _ => cs t) (N.orientedGraph.dst e0)) ^ N.count e0 := by
      obtain ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩ := N.orientedEnds_site t e0 he
      have e1 := N.elim_site cb cs t (N.orientedGraph.src e0) (h1.imp (fun h => ⟨u1, h⟩) id)
      have e2 := N.elim_site cb cs t (N.orientedGraph.dst e0) (h2.imp (fun h => ⟨u2, h⟩) id)
      simp only [g, e1, e2]
    simp only [marks]
    have hread (t : N.Site) : h t (cs t) = (if shoreSide (cs t) = N.realSide (.inr t) then (1 : P.field.K) else 0) *
        (g cs (.inl t.val) * g cs (.inr t)) := by
      rw [local_ t _ (.inl rfl), local_ t _ (.inr rfl)]
    simp only [hread, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun cs _ => term cs, ← Finset.mul_sum, ← Fintype.prod_sum, prod_edges]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  exact N.site_sum cb t

/-- **The occurrence sum of the realized graph is the network tensor.** -/
theorem shoreSum_eq_tensor (x : Fin n → Fin l ⊕ Fin r) :
    (∑ c : N.RVertex → Fin l ⊕ Fin r, (∏ i, if c (N.realPorts i) = x i then (1 : P.field.K) else 0) *
        (∏ u, if shoreSide (c u) = N.realSide u then N.realMark u (c u) else 0) *
        ∏ e, edgeTable P (c (N.realGraph.src e)) (c (N.realGraph.dst e))) = N.tensor x := by
  let F : (N.RVertex → Fin l ⊕ Fin r) → P.field.K := fun c =>
    (∏ i, if c (N.realPorts i) = x i then (1 : P.field.K) else 0) *
      (∏ u, if shoreSide (c u) = N.realSide u then N.realMark u (c u) else 0) *
      ∏ e, edgeTable P (c (N.realGraph.src e)) (c (N.realGraph.dst e))
  let siteF (cs : N.Site → Fin l ⊕ Fin r) : P.field.K :=
    ∏ t, if shoreSide (cs t) = N.realSide (.inr t) then N.realMark (.inr t) (cs t) else 0
  let edgesF (cb : Fin n ⊕ N.V → Fin l ⊕ Fin r) (cs : N.Site → Fin l ⊕ Fin r) : P.field.K :=
    ∏ e0 : N.E ⊕ N.Site, edgeTable P (Sum.elim cb cs (N.orientedGraph.src e0))
      (Sum.elim cb cs (N.orientedGraph.dst e0)) ^ N.count e0
  let typedF (cp : Fin n → Fin l ⊕ Fin r) : P.field.K :=
    ∏ i, if shoreSide (cp i) = N.side (.inl i) then (1 : P.field.K) else 0
  let privF (cv : N.V → Fin l ⊕ Fin r) : P.field.K :=
    (∏ v, if shoreSide (cv v) = N.side (.inr v) then (1 : P.field.K) else 0) *
      ∏ v, markValue P (N.side (.inr v)) (N.marks v) (cv v)
  have portMark (i : Fin n) (z : Fin l ⊕ Fin r) :
      (if shoreSide z = N.realSide (.inl (.inl i)) then N.realMark (.inl (.inl i)) z else 0) =
        if shoreSide z = N.side (.inl i) then (1 : P.field.K) else 0 := by
    change (if shoreSide z = N.side (.inl i) then N.realMark (.inl (.inl i)) z else 0) = _
    split_ifs
    · rcases z with a | b <;> simp [realMark, realLeftWord, realRightWord, gradedProductTable]
    · rfl
  have hF (cp : Fin n → Fin l ⊕ Fin r) (cv : N.V → Fin l ⊕ Fin r) (cs : N.Site → Fin l ⊕ Fin r) :
      F (Sum.elim (Sum.elim cp cv) cs) = (∏ i, if cp i = x i then (1 : P.field.K) else 0) *
        (typedF cp * (privF cv * (siteF cs * edgesF (Sum.elim cp cv) cs))) := by
    have e1 : (∏ i, if shoreSide (cp i) = N.realSide (.inl (.inl i)) then
        N.realMark (.inl (.inl i)) (cp i) else 0) = typedF cp :=
      Finset.prod_congr rfl fun i _ => portMark i (cp i)
    have e2 : (∏ v, if shoreSide (cv v) = N.realSide (.inl (.inr v)) then
        N.realMark (.inl (.inr v)) (cv v) else 0) = privF cv := by
      change _ = (∏ v, if shoreSide (cv v) = N.side (.inr v) then (1 : P.field.K) else 0) *
        ∏ v, markValue P (N.side (.inr v)) (N.marks v) (cv v)
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => N.mark_factor v (cv v)
    simp only [F, real_edges]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    change (∏ i, if Sum.elim (Sum.elim cp cv) cs (N.realPorts i) = x i then (1 : P.field.K) else 0) *
      (((∏ i, if shoreSide (cp i) = N.realSide (.inl (.inl i)) then
        N.realMark (.inl (.inl i)) (cp i) else 0) *
        ∏ v, if shoreSide (cv v) = N.realSide (.inl (.inr v)) then
          N.realMark (.inl (.inr v)) (cv v) else 0) * siteF cs) * edgesF (Sum.elim cp cv) cs = _
    have e0 : (∏ i, if Sum.elim (Sum.elim cp cv) cs (N.realPorts i) = x i then (1 : P.field.K) else 0) =
        ∏ i, if cp i = x i then (1 : P.field.K) else 0 := rfl
    rw [e0, e1, e2]
    ring
  have split : (∑ c : N.RVertex → Fin l ⊕ Fin r, F c) =
      ∑ cp : Fin n → Fin l ⊕ Fin r, ∑ cv : N.V → Fin l ⊕ Fin r, ∑ cs : N.Site → Fin l ⊕ Fin r,
        F (Sum.elim (Sum.elim cp cv) cs) := by
    rw [← (Equiv.sumArrowEquivProdArrow (Fin n ⊕ N.V) N.Site (Fin l ⊕ Fin r)).symm.sum_comp,
      Fintype.sum_prod_type,
      ← (Equiv.sumArrowEquivProdArrow (Fin n) N.V (Fin l ⊕ Fin r)).symm.sum_comp,
      Fintype.sum_prod_type]
    rfl
  change (∑ c, F c) = _
  rw [split]
  simp only [hF, ← Finset.mul_sum]
  have pins (cp : Fin n → Fin l ⊕ Fin r) :
      (∏ i, if cp i = x i then (1 : P.field.K) else 0) = if cp = x then 1 else 0 := by
    by_cases h : cp = x
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, cp i ≠ x i := by
        by_contra all
        push Not at all
        exact h (funext all)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp only [pins, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sites_sum, edgesF, siteF]
  unfold tensor
  by_cases typed : ∀ i, shoreSide (x i) = N.side (.inl i)
  · have one : typedF x = 1 := Finset.prod_eq_one fun i _ => ite_eq_left (typed i)
    rw [ite_eq_left typed, one, one_mul]
    refine Finset.sum_congr rfl fun cv _ => ?_
    change ((∏ v, if shoreSide (cv v) = N.side (.inr v) then (1 : P.field.K) else 0) *
      ∏ v, markValue P (N.side (.inr v)) (N.marks v) (cv v)) * _ = _
    ring
  · push Not at typed
    obtain ⟨i, hi⟩ := typed
    have zero : typedF x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [ite_eq_right (fun all => hi (all i)), zero, zero_mul]

/-- **The realized gadget has the tensor of the network.** -/
theorem realGadget_tensor (R : ResiduePalette P) (legal : N.Legal R)
    (D : OrderedPortDrawing N.realGraph N.realPorts) :
    (N.realGadget R legal D).tensor = N.tensor :=
  funext fun x => (N.realGadget_tensor_eq_shoreSum R legal D x).trans (N.shoreSum_eq_tensor x)

end PlaneNetwork

/-- The ordered drawing of the edges away from the apex, read on the network edges. -/
def PlaneNetwork.SublistRows.baseDrawing {P : Presentation l r} {n : ℕ} {N : PlaneNetwork P n}
    (cert : N.SublistRows) (D : OrderedBoundaryDrawing (SymPlGH.apexFreeGraph cert.graph)) :
    OrderedBoundaryDrawing (baseGraph N.src N.dst) where
  drawing := D.drawing.transport
    { vertex := Equiv.refl _
      edge := cert.inner.symm
      src_eq := fun e => by
        apply Option.some_injective
        change some (N.src (cert.inner.symm e)) = some (SymPlGH.ApexCut.unwrap e.property.1)
        rw [SymPlGH.ApexCut.some_unwrap, ← cert.innerSrc, Equiv.apply_symm_apply]
      dst_eq := fun e => by
        apply Option.some_injective
        change some (N.dst (cert.inner.symm e)) = some (SymPlGH.ApexCut.unwrap e.property.2)
        rw [SymPlGH.ApexCut.some_unwrap, ← cert.innerDst, Equiv.apply_symm_apply] }
  boundaryAxis p := D.boundaryAxis p
  boundaryOrder := D.boundaryOrder
  privateVertices v := D.privateVertices v
  privateCurves e t ht := D.privateCurves _ t ht

/-- **Plane networks with sublist rows are gadgets** (for Lemma 10.4). The scalar is one. -/
theorem sublistNetworkGadgets {P : Presentation l r} (R : ResiduePalette P) : SublistNetworkGadgets R := by
  intro n N ⟨cert⟩ legal
  let _ := cert.finA
  let _ := cert.decA
  obtain ⟨D0⟩ := SymPlGH.orderedBoundaryDrawing_of_apexRows_sublist cert.graph cert.rows cert.plane
    cert.outerEdge cert.shift cert.sub cert.outer_dst
  obtain ⟨D⟩ := N.real_ordered (cert.baseDrawing D0)
  exact ⟨N.realGadget R legal D, 1, one_ne_zero, N.realGadget_unmarked R legal D,
    by rw [one_smul]; exact N.realGadget_tensor R legal D⟩

/-- Exact apex rows are sublist rows. -/
def PlaneNetwork.Rows.toSublist {P : Presentation l r} {n : ℕ} {N : PlaneNetwork P n} (cert : N.Rows) :
    N.SublistRows where
  A := Fin n ⊕ N.E
  graph := apexGraph N.src N.dst
  rows := cert.rows
  plane := cert.plane
  outerEdge i := .inl i
  shift := 0
  sub := by rw [List.rotate_zero, cert.apexRow]
  outer_dst _ := rfl
  inner :=
    { toFun := fun e => ⟨.inr e, by simp [apexGraph]⟩
      invFun := fun e => match e with
        | ⟨.inl _, h⟩ => absurd rfl h.1
        | ⟨.inr e, _⟩ => e
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨(i | e), h⟩ <;> [exact absurd rfl h.1; rfl] }
  innerSrc _ := rfl
  innerDst _ := rfl

end SymPlGH.Structure.Primary
