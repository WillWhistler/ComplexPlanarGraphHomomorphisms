module

public import SymPlGH.Paper.Witnesses.PinnedIsingFaceCode
public import SymPlGH.Paper.Witnesses.FaceSurgeryStarInput

/-!
# The value of the four-weight Ising code of a pinned plane input

Section 48. For a pinned plane input the gadget code of
`PinnedIsingFaceCode` is a planar code with four labels and site bits
(`faceGadget_code`), and the pinned Ising sum of the input with the pins and
sites read as bits is `1/2 · (2/3)^{#pins to 1}` times its labelled Ising sum
with the weights `![κ, 0, 2, -1/2]` (`faceGadget_value`).

The graph of the code is identified with the star of the input graph over the
first pins, with every edge subdivided (`faceVertexEquiv`, `faceEdgeEquiv`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open scoped BigOperators

/-- The two halves of every edge as two copies of the edges. -/
def halfEquiv (F : Type) : F × Bool ≃ F ⊕ F where
  toFun h := if h.2 then Sum.inr h.1 else Sum.inl h.1
  invFun := Sum.elim (fun f => (f, false)) (fun f => (f, true))
  left_inv := by rintro ⟨f, _ | _⟩ <;> rfl
  right_inv := by rintro (f | f) <;> rfl

theorem length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter fun i => p i = true).card := by
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, List.toFinset_finRange]

theorem prod_gadgetFactor_list {K : Type} [Field K] (l : List (ℕ × Bool)) :
    ((l.map fun s => (gadgetFactor s.2 : K)).prod) = (3 / 2 : K) ^
        (l.filter fun s => s.2).length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    rcases s with ⟨a, _ | _⟩
    · simp [gadgetFactor]
    · simp [gadgetFactor, pow_succ, mul_comm]

/-! ### Entries of the code lists -/

section Lists

variable (pinBit : ℕ → Bool) (siteBit : ℕ → ℕ → Bool) (g : MixedCode) (pins : List (ℕ × ℕ))

theorem faceSites_lo (i : ℕ) (hi : i < g.vertices) :
    (faceSites pinBit siteBit g pins)[i]? = some (faceFree pinBit siteBit g pins i) := by
  unfold faceSites
  rw [List.getElem?_append_left (by
    simp only [faceFreeList, List.length_append, List.length_map, List.length_range,
        List.length_singleton]; omega)]
  rw [List.getElem?_append_left (by
    simp only [faceFreeList, List.length_map, List.length_range]; omega)]
  simp [faceFreeList, hi]

theorem faceSites_apex (k : ℕ) (hk : k = g.vertices) :
    (faceSites pinBit siteBit g pins)[k]? =
      some (decide (Odd ((faceFreeList pinBit siteBit g pins).filter id).length)) := by
  subst hk
  unfold faceSites
  rw [List.getElem?_append_left (by
    simp only [faceFreeList, List.length_append, List.length_map, List.length_range,
        List.length_singleton]; omega)]
  rw [List.getElem?_append_right (by
    simp only [faceFreeList, List.length_map, List.length_range]; omega)]
  simp [faceFreeList]

theorem faceSites_hi (j : ℕ) (hj : j < (faceStarEdges pinBit g pins).length) (k : ℕ)
    (hk : k = g.vertices + 1 + j) :
    (faceSites pinBit siteBit g pins)[k]? = some false := by
  subst hk
  unfold faceSites
  rw [List.getElem?_append_right (by
    simp only [faceFreeList, List.length_append, List.length_map, List.length_range,
        List.length_singleton]; omega)]
  have hidx : g.vertices + 1 + j - (faceFreeList pinBit siteBit g pins ++
      [decide (Odd ((faceFreeList pinBit siteBit g pins).filter id).length)]).length = j := by
    simp only [faceFreeList, List.length_append, List.length_map, List.length_range,
        List.length_singleton]
    omega
  rw [hidx]
  simp [hj]

theorem faceLabels_old_lo (k : ℕ) (hk : k < g.edges.length) :
    (faceLabels pinBit g pins)[k]? = some 0 := by
  unfold faceLabels
  rw [List.getElem?_append_left (by
    simp only [List.length_append, List.length_map]; omega)]
  rw [List.getElem?_append_left (by
    simp only [List.length_map]; omega)]
  simp [hk]

theorem faceLabels_spoke_lo (j : ℕ) (hj : j < (faceSpokes pinBit pins).length) (k : ℕ)
    (hk : k = g.edges.length + j) :
    (faceLabels pinBit g pins)[k]? =
      some (if ((faceSpokes pinBit pins)[j]).2 then 2 else 1) := by
  subst hk
  unfold faceLabels
  rw [List.getElem?_append_left (by
    simp only [List.length_append, List.length_map]; omega)]
  rw [List.getElem?_append_right (by
    simp only [List.length_map]; omega)]
  simp [hj]

theorem faceLabels_old_hi (j : ℕ) (hj : j < g.edges.length) (k : ℕ)
    (hk : k = g.edges.length + (faceSpokes pinBit pins).length + j) :
    (faceLabels pinBit g pins)[k]? = some 1 := by
  subst hk
  unfold faceLabels
  rw [List.getElem?_append_right (by
    simp only [List.length_append, List.length_map]; omega)]
  rw [List.getElem?_append_left (by
    simp only [List.length_append, List.length_map]; omega)]
  simp [hj]

theorem faceLabels_spoke_hi (j : ℕ) (hj : j < (faceSpokes pinBit pins).length) (k : ℕ)
    (hk : k = g.edges.length + (faceSpokes pinBit pins).length + (g.edges.length + j)) :
    (faceLabels pinBit g pins)[k]? =
      some (if ((faceSpokes pinBit pins)[j]).2 then 3 else 1) := by
  subst hk
  unfold faceLabels
  rw [List.getElem?_append_right (by
    simp only [List.length_append, List.length_map]; omega)]
  rw [List.getElem?_append_right (by
    simp only [List.length_append, List.length_map]; omega)]
  simp [hj]

end Lists

namespace PinnedFaceInput

variable {q : ℕ} (input : PinnedFaceInput q) (pinBit : ℕ → Bool) (siteBit : ℕ → ℕ → Bool)

theorem mixed_edges_length : input.mixed.edges.length = input.graph.edges.length := by
  simp [mixed, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]

theorem starEdges_length :
    (faceStarEdges pinBit input.mixed input.pinPairs).length =
      input.graph.edges.length + input.spokeCount pinBit := by
  simp [faceStarEdges, faceEnds, mixed, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
    spokeCount]

theorem gadgetEdges_length :
    (faceGadgetEdges pinBit input.mixed input.pinPairs).length =
      (faceStarEdges pinBit input.mixed input.pinPairs).length +
        (faceStarEdges pinBit input.mixed input.pinPairs).length := by
  simp [faceGadgetEdges]

theorem starEdges_get_left (i : ℕ) (hi : i < input.graph.edges.length)
    (h : i < (faceStarEdges pinBit input.mixed input.pinPairs).length) :
    (faceStarEdges pinBit input.mixed input.pinPairs)[i] =
      ((input.graph.edges[i]).1, (input.graph.edges[i]).2) := by
  simp [faceStarEdges, faceEnds, mixed,
    PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode, hi]

theorem starEdges_get_right (j : Fin (input.spokeCount pinBit))
    (h : input.graph.edges.length + j.val < (faceStarEdges pinBit input.mixed
        input.pinPairs).length) :
    (faceStarEdges pinBit input.mixed input.pinPairs)[input.graph.edges.length + j.val] =
      (input.graph.vertices, ((faceSpokes pinBit input.pinPairs)[j]).1) := by
  simp [faceStarEdges, faceEnds, mixed,
    PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]

theorem gadget_get_lo (k : Fin (faceGadgetCode pinBit input.mixed input.pinPairs).edges.length)
    (i : ℕ)
    (hi : i < (faceStarEdges pinBit input.mixed input.pinPairs).length) (hk : k.val = i) :
    (faceGadgetCode pinBit input.mixed input.pinPairs).edges.get k =
      (((faceStarEdges pinBit input.mixed input.pinPairs)[i]).1, input.graph.vertices + 1 + i) := by
  obtain ⟨k, hk'⟩ := k
  simp only at hk
  subst hk
  have hv : input.mixed.vertices = input.graph.vertices := rfl
  simp [faceGadgetCode, faceGadgetEdges, List.getElem_zipIdx, hi, hv]

theorem gadget_get_hi (k : Fin (faceGadgetCode pinBit input.mixed input.pinPairs).edges.length)
    (i : ℕ)
    (hi : i < (faceStarEdges pinBit input.mixed input.pinPairs).length)
    (hk : k.val = (faceStarEdges pinBit input.mixed input.pinPairs).length + i) :
    (faceGadgetCode pinBit input.mixed input.pinPairs).edges.get k =
      (input.graph.vertices + 1 + i, ((faceStarEdges pinBit input.mixed input.pinPairs)[i]).2) := by
  obtain ⟨k, hk'⟩ := k
  simp only at hk
  subst hk
  have hv : input.mixed.vertices = input.graph.vertices := rfl
  simp [faceGadgetCode, faceGadgetEdges, List.getElem_zipIdx, hv]

/-! ### The identification -/

/-- The star edges in the order of the code. -/
def faceIdx :
    Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit) ≃
      Fin (faceStarEdges pinBit input.mixed input.pinPairs).length :=
  finSumFinEquiv.trans (finCongr (input.starEdges_length pinBit).symm)

theorem faceIdx_inl (e : Fin input.graph.edges.length) : (input.faceIdx pinBit (.inl e)).val =
    e.val := rfl

theorem faceIdx_inr (j : Fin (input.spokeCount pinBit)) :
    (input.faceIdx pinBit (.inr j)).val = input.graph.edges.length + j.val := rfl

/-- The vertices of the subdivided star in the order of the code. -/
def faceVertexEquiv :
    Option (Fin input.graph.vertices) ⊕
        (Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) ≃
      Fin (faceGadgetCode pinBit input.mixed input.pinPairs).vertices :=
  (Equiv.sumCongr finSuccEquivLast.symm (input.faceIdx pinBit)).trans finSumFinEquiv

theorem faceVertex_some (i : Fin input.graph.vertices) :
    (input.faceVertexEquiv pinBit (.inl (some i))).val = i.val := by
  change (finSuccEquivLast.symm (some i) : Fin (input.graph.vertices + 1)).val = i.val
  rw [finSuccEquivLast_symm_some]
  rfl

theorem faceVertex_none :
    (input.faceVertexEquiv pinBit (.inl none)).val = input.graph.vertices := by
  rfl

theorem faceVertex_inr (f : Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) :
    (input.faceVertexEquiv pinBit (.inr f)).val =
      input.graph.vertices + 1 + (input.faceIdx pinBit f).val := by
  rfl

/-- The halves of the subdivided star in the order of the code. -/
def faceEdgeEquiv :
    (Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) × Bool ≃
      Fin (faceGadgetCode pinBit input.mixed input.pinPairs).edges.length :=
  (halfEquiv _).trans ((Equiv.sumCongr (input.faceIdx pinBit) (input.faceIdx pinBit)).trans
    (finSumFinEquiv.trans (finCongr (input.gadgetEdges_length pinBit).symm)))

theorem faceEdge_false (f : Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) :
    (input.faceEdgeEquiv pinBit (f, false)).val = (input.faceIdx pinBit f).val := by
  rfl

theorem faceEdge_true (f : Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) :
    (input.faceEdgeEquiv pinBit (f, true)).val =
      (faceStarEdges pinBit input.mixed input.pinPairs).length + (input.faceIdx pinBit f).val := by
  rfl

/-- The star of the input graph over the first pins, as a multigraph of the
planarity library. -/
abbrev starMG := starGraph (codeGraph input.graph input.valid) (input.spoke pinBit)

theorem starEdges_faceIdx (f : Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) :
    (faceStarEdges pinBit input.mixed input.pinPairs)[(input.faceIdx pinBit f).val] =
      ((input.faceVertexEquiv pinBit (.inl ((input.starMG pinBit).src f))).val,
        (input.faceVertexEquiv pinBit (.inl ((input.starMG pinBit).dst f))).val) := by
  rcases f with e | j
  · simp only [faceIdx_inl]
    rw [starEdges_get_left input pinBit e.val e.isLt]
    simp [starMG, starGraph, faceVertex_some, codeGraph, GraphCode.toGraph]
  · simp only [faceIdx_inr]
    rw [starEdges_get_right]
    simp [starMG, starGraph, faceVertex_some, faceVertex_none, spoke]

theorem gadget_src (h : (Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) × Bool) :
    ((faceGadgetCode pinBit input.mixed input.pinPairs).edges.get (input.faceEdgeEquiv pinBit h)).1
        =
      (input.faceVertexEquiv pinBit ((input.starMG pinBit).subdivide.src h)).val := by
  rcases h with ⟨f, _ | _⟩
  · rw [gadget_get_lo _ _ _ _ (input.faceIdx pinBit f).isLt (input.faceEdge_false pinBit f),
      starEdges_faceIdx]
    rfl
  · rw [gadget_get_hi _ _ _ _ (input.faceIdx pinBit f).isLt (input.faceEdge_true pinBit f)]
    simp [PlanarHom.MultiGraph.subdivide, faceVertex_inr]

theorem gadget_dst (h : (Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) × Bool) :
    ((faceGadgetCode pinBit input.mixed input.pinPairs).edges.get (input.faceEdgeEquiv pinBit h)).2
        =
      (input.faceVertexEquiv pinBit ((input.starMG pinBit).subdivide.dst h)).val := by
  rcases h with ⟨f, _ | _⟩
  · rw [gadget_get_lo _ _ _ _ (input.faceIdx pinBit f).isLt (input.faceEdge_false pinBit f)]
    simp [PlanarHom.MultiGraph.subdivide, faceVertex_inr]
  · rw [gadget_get_hi _ _ _ _ (input.faceIdx pinBit f).isLt (input.faceEdge_true pinBit f),
      starEdges_faceIdx]
    rfl

theorem gadget_valid : (faceGadgetCode pinBit input.mixed input.pinPairs).Valid := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨h, hh⟩ := (input.faceEdgeEquiv pinBit).surjective ⟨k, hk⟩
  have hget : (faceGadgetCode pinBit input.mixed input.pinPairs).edges[k] =
      (faceGadgetCode pinBit input.mixed input.pinPairs).edges.get
          (input.faceEdgeEquiv pinBit h) := by
    rw [hh]
    rfl
  rw [hget, gadget_src, gadget_dst]
  exact ⟨Fin.isLt _, Fin.isLt _⟩

/-- The graph of the gadget code is the subdivided star. -/
def gadgetIncidence :
    PlanarHom.MultiGraph.IncidenceEquiv (input.starMG pinBit).subdivide
      ((faceGadgetCode pinBit input.mixed input.pinPairs).toMultiGraph (input.gadget_valid pinBit))
          where
  vertex := input.faceVertexEquiv pinBit
  edge := input.faceEdgeEquiv pinBit
  src_eq h := Fin.ext (input.gadget_src pinBit h)
  dst_eq h := Fin.ext (input.gadget_dst pinBit h)

theorem spoke_cofacial (j : Fin (input.spokeCount pinBit)) :
    ∃ a, ((codeGraph input.graph input.valid).dartPair a).1 = input.spoke pinBit j ∧
      input.rotation.faceOf a = input.rotation.faceOf input.face := by
  have hmem : (faceSpokes pinBit input.pinPairs)[j] ∈ faceBitPins pinBit input.pinPairs :=
    (faceSpokes_sublist pinBit _).subset (List.getElem_mem _)
  rw [faceBitPins_eq] at hmem
  obtain ⟨p, hp, hpj⟩ := List.mem_map.mp hmem
  have hv : p.1 = input.spoke pinBit j := Fin.ext (by simp [spoke, ← hpj])
  rw [← hv]
  exact input.cofacial p hp input.edges_pos

/-- **The gadget code is planar.** -/
theorem gadget_planarValid : (faceGadgetCode pinBit input.mixed input.pinPairs).PlanarValid := by
  rw [PlanarHom.Complexity.GraphCode.planarValid_iff _ (input.gadget_valid pinBit)]
  apply (input.gadgetIncidence pinBit).planar_iff.mp
  apply PlanarHom.MultiGraph.Planar.subdivide
  have euler := input.genusZero input.edges_pos
  exact starGraph_planar input.rotation input.connected (by
      rw [Fintype.card_fin, Fintype.card_fin]
      change _ + Nat.card _ = _
      rw [Nat.card_eq_fintype_card]
      exact euler)
    input.face (input.spoke pinBit) (input.spokeFamily pinBit).injective
        (input.spoke_cofacial pinBit)

theorem faceLabels_lt : ∀ l ∈ faceLabels pinBit input.mixed input.pinPairs, l < 4 := by
  intro l hl
  simp only [faceLabels, List.mem_append, List.mem_map] at hl
  rcases hl with ((⟨_, _, rfl⟩ | ⟨s, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨s, _, rfl⟩))
  · omega
  · split <;> omega
  · omega
  · split <;> omega

/-- The gadget data satisfy the promise of a labelled input with sites. -/
theorem faceGadget_code :
    LabelSiteCode 4 (faceGadgetCode pinBit input.mixed input.pinPairs,
      (faceLabels pinBit input.mixed input.pinPairs,
        faceSites pinBit siteBit input.mixed input.pinPairs)) := by
  refine ⟨input.gadget_planarValid pinBit, ?_, input.faceLabels_lt pinBit, ?_⟩
  · simp [faceLabels, faceGadgetCode, faceGadgetEdges, faceStarEdges, faceEnds]
    omega
  · simp [faceSites, faceGadgetCode, faceFreeList, mixed,
      PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
    omega

/-- The labelled input with sites of the gadget. -/
def gadgetInput : LabelSiteInput 4 :=
  ⟨_, input.faceGadget_code pinBit siteBit⟩

/-! ### Labels and sites -/

theorem gadget_label (h : (Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit)) × Bool) :
    (input.gadgetInput pinBit siteBit).label (input.faceEdgeEquiv pinBit h) =
      gadgetLabel (input.spokeBit pinBit) h := by
  apply Fin.ext
  change (faceLabels pinBit input.mixed input.pinPairs)[(input.faceEdgeEquiv pinBit h).val]?.getD 0
      = _
  have hm := input.mixed_edges_length
  rcases h with ⟨e | j, _ | _⟩
  · rw [faceEdge_false, faceIdx_inl, faceLabels_old_lo _ _ _ _ (by rw [hm]; exact e.isLt)]
    rfl
  · rw [faceEdge_true, faceIdx_inl,
      faceLabels_old_hi _ _ _ e.val (by rw [hm]; exact e.isLt) _ (by rw [starEdges_length, hm])]
    rfl
  · rw [faceEdge_false, faceIdx_inr, faceLabels_spoke_lo _ _ _ j.val j.isLt _ (by rw [hm])]
    by_cases hb : ((faceSpokes pinBit input.pinPairs)[j.val]).2 <;> simp [gadgetLabel, spokeBit, hb]
  · rw [faceEdge_true, faceIdx_inr,
      faceLabels_spoke_hi _ _ _ j.val j.isLt _ (by rw [starEdges_length, hm])]
    by_cases hb : ((faceSpokes pinBit input.pinPairs)[j.val]).2 <;> simp [gadgetLabel, spokeBit, hb]

theorem pinBits_isNone (i : Fin input.graph.vertices) :
    (input.pinBits pinBit i).isNone = !decide
        (i.val ∈ (faceSpokes pinBit input.pinPairs).map Prod.fst) := by
  by_cases hi : i.val ∈ (faceSpokes pinBit input.pinPairs).map Prod.fst
  · obtain ⟨s, hs, hsi⟩ := List.mem_map.mp hi
    obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hs
    have hspoke : input.spoke pinBit ⟨j, hj⟩ = i := Fin.ext (by simp [spoke, hjs, hsi])
    have := (input.spokeFamily pinBit).pinned ⟨j, hj⟩
    simp only [spokeFamily] at this
    rw [hspoke] at this
    simp [this, hi]
  · have hfree := (input.spokeFamily pinBit).free i (by
      intro j hj
      apply hi
      rw [← hj]
      exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
    simp [hfree, hi]

/-- The free sites of the input as bits. -/
def freeBits (v : Fin input.graph.vertices) : Bool :=
  freeSites (fun v => siteBit v.val ((input.graph.toGraph input.valid).degree v))
      (input.pinBits pinBit) v

theorem faceFree_eq (i : Fin input.graph.vertices) :
    faceFree pinBit siteBit input.mixed input.pinPairs i.val = input.freeBits pinBit siteBit i := by
  unfold faceFree freeBits freeSites
  rw [pinBits_isNone]
  simp only [publicDegree_eq_mixedDegree]

theorem faceFreeList_eq :
    faceFreeList pinBit siteBit input.mixed input.pinPairs =
      (List.finRange input.graph.vertices).map (input.freeBits pinBit siteBit) := by
  unfold faceFreeList
  rw [show input.mixed.vertices = input.graph.vertices from rfl, ← List.map_coe_finRange_eq_range,
    List.map_map]
  exact List.map_congr_left fun i _ => input.faceFree_eq pinBit siteBit i

theorem gadget_sites (v : Option (Fin input.graph.vertices) ⊕
    (Fin input.graph.edges.length ⊕ Fin (input.spokeCount pinBit))) :
    (input.gadgetInput pinBit siteBit).sites (input.faceVertexEquiv pinBit v) =
      subdivideSites (starSites (input.freeBits pinBit siteBit)) v := by
  change (faceSites pinBit siteBit input.mixed
      input.pinPairs)[(input.faceVertexEquiv pinBit v).val]?.getD
    false = _
  rcases v with (_ | i) | f
  · rw [faceVertex_none, faceSites_apex pinBit siteBit input.mixed input.pinPairs
        input.graph.vertices rfl,
      Option.getD_some]
    simp only [subdivideSites, Sum.elim_inl, starSites]
    rw [faceFreeList_eq, List.filter_map, List.length_map, length_filter_finRange]
    rfl
  · rw [faceVertex_some, faceSites_lo _ _ _ _ _ i.isLt, Option.getD_some, faceFree_eq]
    rfl
  · rw [faceVertex_inr, faceSites_hi pinBit siteBit input.mixed input.pinPairs _
        (input.faceIdx pinBit f).isLt
      (input.graph.vertices + 1 + (input.faceIdx pinBit f).val) rfl, Option.getD_some]
    rfl

/-! ### The value -/

theorem prod_gadgetFactor_spokes {K : Type} [Field K] :
    (∏ j : Fin (input.spokeCount pinBit), (gadgetFactor (input.spokeBit pinBit j) : K)) =
      (3 / 2 : K) ^ ((faceSpokes pinBit input.pinPairs).filter fun s => s.2).length :=
  (Fin.prod_univ_fun_getElem (faceSpokes pinBit input.pinPairs) fun s =>
      (gadgetFactor s.2 : K)).trans
    (prod_gadgetFactor_list _)

/-- **The pinned Ising sum of a pinned plane input by the gadget code**
(Section 48): with sites `siteBit v (deg v)` and the pins read
as bits through `pinBit`, the pinned Ising sum of coupling `κ` is
`1/2 · (2/3)^{#pins to 1}` times the labelled Ising sum of the gadget code
with the weights `![κ, 0, 2, -1/2]`. -/
theorem faceGadget_value {K : Type} [Field K] [CharZero K] (κ : K) :
    pinnedSiteIsingSum (input.graph.toGraph input.valid) κ
        (fun v => siteBit v.val ((input.graph.toGraph input.valid).degree v))
            (input.pinBits pinBit) =
      faceScale pinBit K input.pinPairs *
        labelSiteIsingValue ![κ, 0, 2, -1 / 2] (input.gadgetInput pinBit siteBit) := by
  rw [pinnedSiteIsingSum_eq_gadget _ κ _ _ (input.spokeFamily pinBit)]
  unfold labelSiteIsingValue
  rw [tableIsingSum_congr (subdivideAll (isingStarGraph (input.graph.toGraph input.valid)
      (input.spokeFamily pinBit).spoke)) (input.gadgetInput pinBit siteBit).graph
    (input.faceVertexEquiv pinBit) (input.faceEdgeEquiv pinBit)
    (fun h => ?_) (fun h => ?_) (weightTable (gadgetWeight κ (input.spokeFamily pinBit).bit)) _
    (fun h => ?_) (subdivideSites (starSites (freeSites _ (input.pinBits pinBit)))) _
    (fun v => input.gadget_sites pinBit siteBit v)]
  · unfold faceScale
    have hp := prod_gadgetFactor_spokes (K := K) input pinBit
    simp only [spokeFamily]
    rw [hp, ← inv_pow, show ((3 : K) / 2)⁻¹ = 2 / 3 by norm_num]
  · apply Fin.ext
    have := input.gadget_src pinBit h
    rcases h with ⟨e | j, _ | _⟩ <;> exact this
  · apply Fin.ext
    have := input.gadget_dst pinBit h
    rcases h with ⟨e | j, _ | _⟩ <;> exact this
  · funext d
    simp only [weightTable]
    erw [input.gadget_label pinBit siteBit h]
    rw [gadgetWeight_eq_label]
    rfl

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
