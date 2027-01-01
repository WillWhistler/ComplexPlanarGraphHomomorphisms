module

public import SymPlGH.Evaluation.Odd.Record.CompileCaps

/-!
# The value of the expanded diagram

Lemma 15.7, Lemma 15.18 (the record identity starts from the closed diagram
with the normalized value).

`value_compiledExpr`: for a correct plane tree code of a fielded input that is legal for the
residue palette, the closed expression `compiledExpr` has value `q^{-n_E/2} Z(G)`: the walk
gives the sum over colourings of the entered vertices of the tree edges and the fields, the caps
add the off-tree edges, and the entered vertices are the vertices of the graph, each once. Every
dart of a vertex is met by the walk, so its carrier closes at the charge `deg v - Σ r_i`, a
multiple of the shore order by the residue law (`closable_of_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) (x : FieldedInput Pr)

/-- Every edge has legs. -/
theorem edgeLegs_ne_nil {e : ℕ} (he : e < x.graph.val.edges.length) :
    edgeLegs x.graph.val e ≠ [] := by
  unfold edgeLegs
  rw [List.getElem?_eq_getElem he]
  simp

/-- The cap order lists each off-tree edge once. -/
theorem caps_perm : ∀ (caps : List ℕ) (word : List (ℕ × VertexCode)) (offs : List ℕ),
    CapWord x word offs → (∀ e ∈ offs, e < x.graph.val.edges.length) →
    capRun word caps = some [] → caps.Perm offs
  | [], word, offs, hw, hoffs, hrun => by
    simp only [capRun, Option.some.injEq] at hrun
    subst hrun
    have h := hw.perm
    rcases offs with _ | ⟨e, offs⟩
    · exact List.Perm.refl _
    · exfalso
      have := h.length_eq
      simp only [List.length_nil, List.flatMap_cons, List.length_append] at this
      have h2 := edgeLegs_ne_nil x (hoffs e (by simp))
      have : (edgeLegs x.graph.val e).length = 0 := by omega
      exact h2 (List.length_eq_zero_iff.mp this)
  | e :: rest, word, offs, hw, hoffs, hrun => by
    simp only [capRun] at hrun
    cases hs : capStep word e with
    | none => rw [hs] at hrun; cases hrun
    | some word' =>
      rw [hs] at hrun
      simp only [Option.bind_some] at hrun
      obtain ⟨i, y₁, y₂, hsplit, h₁, h₂, hword', -, -⟩ := capStep_split hs
      obtain ⟨-, -, -, -, hw', he⟩ := capWord_split x hw hsplit h₁ h₂
      have ih := caps_perm rest word' (offs.erase e) (by rw [hword']; exact hw')
        (fun e' he' => hoffs e' (List.mem_of_mem_erase he')) hrun
      exact (ih.cons e).trans (List.perm_cons_erase he).symm

/-- The product of a list over `range n` is a finite product. -/
theorem prod_range_map {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).prod = ∏ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_map f n,
      Fin.prod_univ_castSucc]
    simp

/-- The off-tree edges and the tree edges are all the edges, each once. -/
theorem offs_downs_perm (downs : List ℕ) (hnd : downs.Nodup)
    (hval : ∀ e ∈ downs, e < x.graph.val.edges.length) :
    (((List.range x.graph.val.edges.length).filter fun e => e ∉ downs) ++ downs).Perm
      (List.range x.graph.val.edges.length) := by
  have h1 : ((List.range x.graph.val.edges.length).filter fun e => e ∈ downs).Perm downs := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hnd]
    intro e
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hval e h, h⟩⟩
  refine (List.Perm.append_left _ h1.symm).trans ?_
  have := List.filter_append_perm (fun e => decide (e ∉ downs))
    (List.range x.graph.val.edges.length)
  simpa using this

/-! ## Reindexing by the vertices of the graph -/

variable [NeZero q]

/-- The colour of a vertex code under a pair of colourings of the two shores. -/
def lrColour (p : (Fin x.graph.val.leftVertices → Fin q) × (Fin x.graph.val.rightVertices → Fin q)) :
    VertexCode → Fin q
  | (false, i) => if h : i < x.graph.val.leftVertices then p.1 ⟨i, h⟩ else 0
  | (true, j) => if h : j < x.graph.val.rightVertices then p.2 ⟨j, h⟩ else 0

/-- The colourings of the two shores read from a colouring of the entered vertices. -/
def toLR (E : List VertexCode) (c : Fin E.length → Fin q) :
    (Fin x.graph.val.leftVertices → Fin q) × (Fin x.graph.val.rightVertices → Fin q) :=
  (fun i => kappa E c (false, i.val), fun j => kappa E c (true, j.val))

/-- The colouring of the vertices from a list. -/
theorem kappa_eq_lr (E : List VertexCode) (c : Fin E.length → Fin q) {v : VertexCode}
    (hv : v ∈ vertexCodes x.graph.val) : kappa E c v = lrColour x (toLR x E c) v := by
  obtain ⟨s, i⟩ := v
  unfold vertexCodes at hv
  cases s
  · have hi : i < x.graph.val.leftVertices := by simpa using hv
    simp [lrColour, toLR, hi]
  · have hi : i < x.graph.val.rightVertices := by simpa using hv
    simp [lrColour, toLR, hi]

/-- The colouring of the vertices from a permutation of the vertex codes is bijective. -/
theorem toLR_bijective (E : List VertexCode) (hE : E.Perm (vertexCodes x.graph.val))
    (hnd : E.Nodup) : Function.Bijective (toLR x E (q := q)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro c c' h
    funext k
    have hk : E[k] ∈ vertexCodes x.graph.val := hE.subset (List.getElem_mem _)
    have hidx : E.idxOf E[k.val] = k.val := hnd.idxOf_getElem k.val k.isLt
    have e1 : kappa E c E[k] = c k := by
      simp only [kappa, extend, Fin.getElem_fin, hidx, k.isLt, ↓reduceDIte]
    have e2 : kappa E c' E[k] = c' k := by
      simp only [kappa, extend, Fin.getElem_fin, hidx, k.isLt, ↓reduceDIte]
    rw [← e1, ← e2, kappa_eq_lr x E c hk, kappa_eq_lr x E c' hk, h]
  · have hl : E.length = x.graph.val.leftVertices + x.graph.val.rightVertices := by
      rw [hE.length_eq]
      simp [vertexCodes]
    simp [Fintype.card_prod, hl, pow_add]

omit [NeZero q] in
/-- The legs of an edge are at vertices. -/
theorem edgeLegs_mem {e : ℕ} {y : ℕ × VertexCode} (hy : y ∈ edgeLegs x.graph.val e) :
    y.2 ∈ vertexCodes x.graph.val := by
  obtain ⟨hvalid, -⟩ := x.graph.property
  obtain ⟨-, a, b, hab, hy'⟩ := mem_edgeLegs x hy
  obtain ⟨he, hab'⟩ := List.getElem?_eq_some_iff.mp hab
  have := hvalid ⟨e, he⟩
  simp only [List.get_eq_getElem, hab'] at this
  rcases hy' with rfl | rfl <;> simp [vertexCodes, this.1, this.2]

omit [NeZero q] in
/-- The marks value at a left vertex is the embedded product of the left fields of its marks. -/
theorem marksValue_false (i : Fin x.graph.val.leftVertices) (y : Fin q) :
    marksValue (embed := embed) false (marksAt x (false, i.val)) y =
      embed (((x.leftMarks i).map fun label => Pr.leftFields.get label y).prod) := by
  simp only [marksValue, marksAt, i.isLt, ↓reduceDIte, map_list_prod, List.map_map]
  rfl

omit [NeZero q] in
/-- The marks value at a right vertex is the embedded product of the right fields of its marks. -/
theorem marksValue_true (j : Fin x.graph.val.rightVertices) (y : Fin q) :
    marksValue (embed := embed) true (marksAt x (true, j.val)) y =
      embed (((x.rightMarks j).map fun label => Pr.rightFields.get label y).prod) := by
  simp only [marksValue, marksAt, j.isLt, ↓reduceDIte, map_list_prod, List.map_map]
  rfl

/-- **The sum over colourings of the entered vertices is the graph value.** -/
theorem edgeVal_lr (p : (Fin x.graph.val.leftVertices → Fin q) × (Fin x.graph.val.rightVertices → Fin q))
    (e : Fin x.graph.val.edges.length) :
    T.edgeVal x (lrColour x p) e = T.invRoot * embed (Pr.block
      (p.1 ⟨(x.graph.val.edges.get e).1, (Classical.choose x.graph.property e).1⟩)
      (p.2 ⟨(x.graph.val.edges.get e).2, (Classical.choose x.graph.property e).2⟩)) := by
  have hv := Classical.choose x.graph.property e
  unfold edgeVal
  rw [List.getElem?_eq_getElem e.isLt]
  simp only [lrColour, List.get_eq_getElem] at hv ⊢
  simp [hv.1, hv.2]

/-- The weight sum of the expanded diagram. -/
theorem sum_weight (E : List VertexCode) (downs caps : List ℕ)
    (hE : E.Perm (vertexCodes x.graph.val)) (hnd : E.Nodup)
    (hcd : (caps ++ downs).Perm (List.range x.graph.val.edges.length)) :
    ∑ c : Fin E.length → Fin q, (caps.map (T.edgeVal x (kappa E c))).prod *
        ((downs.map (T.edgeVal x (kappa E c))).prod *
          (E.map (markVal (embed := embed) x (kappa E c))).prod) =
      T.invRoot ^ x.graph.val.edges.length * embed (fieldedValue Pr x) := by
  set S : (Fin x.graph.val.leftVertices → Fin q) × (Fin x.graph.val.rightVertices → Fin q) →
      L.K := fun p => ((List.range x.graph.val.edges.length).map
        (T.edgeVal x (lrColour x p))).prod *
          ((vertexCodes x.graph.val).map (markVal (embed := embed) x (lrColour x p))).prod
    with hS
  have step : ∀ c : Fin E.length → Fin q, (caps.map (T.edgeVal x (kappa E c))).prod *
      ((downs.map (T.edgeVal x (kappa E c))).prod *
        (E.map (markVal (embed := embed) x (kappa E c))).prod) = S (toLR x E c) := by
    intro c
    rw [← mul_assoc, ← List.prod_append, ← List.map_append, ((hcd.map _).prod_eq),
      ((hE.map _).prod_eq), hS]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro e _
      exact T.edgeVal_congr x _ _ e fun y hy => kappa_eq_lr x E c (edgeLegs_mem x hy)
    · congr 1
      apply List.map_congr_left
      intro v hv
      simp only [markVal, kappa_eq_lr x E c hv]
  rw [Finset.sum_congr rfl (fun c _ => step c), (toLR_bijective x E hE hnd).sum_comp S,
    Fintype.sum_prod_type]
  unfold fieldedValue
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  rw [hS]
  simp only [vertexCodes, List.map_append, List.map_map, List.prod_append]
  rw [prod_range_map, prod_range_map, prod_range_map]
  simp only [Function.comp_apply, T.edgeVal_lr x, markVal]
  have hl : ∀ i : Fin x.graph.val.leftVertices, lrColour x (l, r) (false, i.val) = l i := by
    intro i
    simp [lrColour]
  have hr : ∀ j : Fin x.graph.val.rightVertices, lrColour x (l, r) (true, j.val) = r j := by
    intro j
    simp [lrColour]
  simp only [hl, hr, marksValue_false, marksValue_true, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_mul, map_prod]
  ring

omit [NeZero q] in
/-- The vertex codes are distinct. -/
theorem nodup_vertexCodes : (vertexCodes x.graph.val).Nodup := by
  unfold vertexCodes
  rw [List.nodup_append]
  refine ⟨List.nodup_range.map (fun a b h => by simpa using h),
    List.nodup_range.map (fun a b h => by simpa using h), ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha hb
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  simp

/-! ## The charges at which the carriers close -/

omit [NeZero q] in
/-- An edge has one leg at a vertex if it has a far end there, and none otherwise. -/
theorem countProgram_edgeLegs (e : ℕ) (v : VertexCode) :
    (edgeLegs x.graph.val e).countP (fun y => y.2 = v) =
      if (farEnd x.graph.val e v).isSome then 1 else 0 := by
  unfold edgeLegs farEnd
  cases hab : x.graph.val.edges[e]? with
  | none => simp
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only
    by_cases h1 : v = (false, a)
    · subst h1; simp
    · by_cases h2 : v = (true, b)
      · subst h2; simp
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- A sum of indicators is a count. -/
theorem sum_ite_eq_countP {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.map fun a => if p a then 1 else 0).sum = l.countP p
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, sum_ite_eq_countP p l]
    exact Nat.add_comm _ _

omit [NeZero q] in
/-- **Every dart is met**: at the end of a correct walk a vertex has met as many darts as edges
end at it. -/
theorem dartsMet_final (st : WalkState)
    (hlegs : st.legs.Perm (((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs).flatMap
      (edgeLegs x.graph.val)))
    (hnd : st.downs.Nodup) (hval : ∀ e ∈ st.downs, e < x.graph.val.edges.length) (v : VertexCode) :
    dartsMet x.graph.val st v =
      (List.range x.graph.val.edges.length).countP fun e => (farEnd x.graph.val e v).isSome := by
  unfold dartsMet
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, hlegs.countP_eq,
    List.countP_flatMap]
  have h1 : ((((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs).map
      ((List.countP fun y => decide (y.2 = v)) ∘ edgeLegs x.graph.val))) =
      (((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs).map
        fun e => if (farEnd x.graph.val e v).isSome then 1 else 0) :=
    List.map_congr_left fun e _ => countProgram_edgeLegs x e v
  rw [h1, sum_ite_eq_countP, ← List.countP_append]
  exact (offs_downs_perm x st.downs hnd hval).countP_eq _

/-- A count over `range m` is a finite sum. -/
theorem countProgram_range_eq_sum (p : ℕ → Bool) : ∀ m : ℕ,
    (List.range m).countP p = ∑ e : Fin m, if p e then 1 else 0
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.countP_append, countProgram_range_eq_sum p m, Fin.sum_univ_castSucc]
    simp [List.countP_cons]

omit [NeZero q] in
/-- The number of edges at a left vertex. -/
theorem countProgram_left (i : Fin x.graph.val.leftVertices) :
    (List.range x.graph.val.edges.length).countP
        (fun e => (farEnd x.graph.val e (false, i.val)).isSome) =
      x.graph.val.leftDegree i := by
  rw [countProgram_range_eq_sum, GraphCode.leftDegree, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold farEnd
  rw [List.getElem?_eq_getElem e.isLt]
  simp only [List.get_eq_getElem]
  by_cases h : x.graph.val.edges[e.val].1 = i.val
  · simp [h]
  · have h' : ((false, i.val) : VertexCode) ≠ (false, x.graph.val.edges[e.val].1) := by
      intro hh; exact h (by simp at hh; exact hh.symm)
    simp [h, h']

omit [NeZero q] in
/-- The number of edges at a right vertex. -/
theorem countProgram_right (j : Fin x.graph.val.rightVertices) :
    (List.range x.graph.val.edges.length).countP
        (fun e => (farEnd x.graph.val e (true, j.val)).isSome) =
      x.graph.val.rightDegree j := by
  rw [countProgram_range_eq_sum, GraphCode.rightDegree, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold farEnd
  rw [List.getElem?_eq_getElem e.isLt]
  simp only [List.get_eq_getElem]
  by_cases h : x.graph.val.edges[e.val].2 = j.val
  · simp [h]
  · have h' : ((true, j.val) : VertexCode) ≠ (true, x.graph.val.edges[e.val].2) := by
      intro hh; exact h (by simp at hh; exact hh.symm)
    simp [h, h']

omit [NeZero N] in
/-- A degree condition modulo `n` gives a closing charge. -/
theorem closable_of_mod (n deg : ℕ) (gs : List ℕ) (h : gs.sum % n = deg % n) :
    ∃ k : ZMod N, (n : ZMod N) * k = (deg : ZMod N) - (gs.map (Nat.cast : ℕ → ZMod N)).sum := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.mp h)
  refine ⟨(t : ZMod N), ?_⟩
  have e := congrArg (Int.cast : ℤ → ZMod N) ht
  rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at e
  rw [← e, Nat.cast_list_sum]

omit [NeZero N] [NeZero q] in
/-- **The carriers close**: on an input legal for the residue palette, at the end of a correct
walk every vertex has the charge `deg v - Σ r_i`, a multiple of its shore order. -/
theorem closable_of_law (hlaw : Res.Law x) (st : WalkState)
    (hlegs : st.legs.Perm (((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs).flatMap
      (edgeLegs x.graph.val)))
    (hnd : st.downs.Nodup) (hval : ∀ e ∈ st.downs, e < x.graph.val.edges.length)
    (v : VertexCode) (hv : v ∈ vertexCodes x.graph.val) :
    ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v := by
  rw [carrierCharge, dartsMet_final x st hlegs hnd hval v]
  obtain ⟨s, i⟩ := v
  unfold vertexCodes at hv
  cases s
  · have hi : i < x.graph.val.leftVertices := by simpa using hv
    rw [countProgram_left x ⟨i, hi⟩]
    obtain ⟨k, hk⟩ := closable_of_mod (N := N) Res.leftOrder (x.graph.val.leftDegree ⟨i, hi⟩)
      ((x.leftMarks ⟨i, hi⟩).map Res.left_grade) (hlaw.1 ⟨i, hi⟩)
    refine ⟨k, ?_⟩
    have hg : (x.leftMarks ⟨i, hi⟩).map (fieldCharge Res N false) =
        ((x.leftMarks ⟨i, hi⟩).map Res.left_grade).map (Nat.cast : ℕ → ZMod N) := by
      rw [List.map_map]; rfl
    have hm : ExpansionTable.marksAt x (false, i) = x.leftMarks ⟨i, hi⟩ := by
      show (if h : i < x.graph.val.leftVertices then x.leftMarks ⟨i, h⟩ else []) = _
      rw [dite_of_pos hi]
    simp only [vertexGrade, hm]
    rw [hg]
    exact hk
  · have hi : i < x.graph.val.rightVertices := by simpa using hv
    rw [countProgram_right x ⟨i, hi⟩]
    obtain ⟨k, hk⟩ := closable_of_mod (N := N) Res.rightOrder (x.graph.val.rightDegree ⟨i, hi⟩)
      ((x.rightMarks ⟨i, hi⟩).map Res.right_grade) (hlaw.2 ⟨i, hi⟩)
    refine ⟨k, ?_⟩
    have hg : (x.rightMarks ⟨i, hi⟩).map (fieldCharge Res N true) =
        ((x.rightMarks ⟨i, hi⟩).map Res.right_grade).map (Nat.cast : ℕ → ZMod N) := by
      rw [List.map_map]; rfl
    have hm : ExpansionTable.marksAt x (true, i) = x.rightMarks ⟨i, hi⟩ := by
      show (if h : i < x.graph.val.rightVertices then x.rightMarks ⟨i, h⟩ else []) = _
      rw [dite_of_pos hi]
    simp only [vertexGrade, hm]
    rw [hg]
    exact hk

omit [NeZero q] in
/-- The down steps of a walk are below the number of edges. -/
theorem walkRun_downs_lt : ∀ (walk : List WalkStep) (st st' : WalkState),
    walkRun x.graph.val st walk = some st' → (∀ e ∈ st.downs, e < x.graph.val.edges.length) →
      ∀ e ∈ st'.downs, e < x.graph.val.edges.length
  | [], st, st', h, hd => by cases h; exact hd
  | step :: rest, st, st', h, hd => by
    simp only [walkRun] at h
    cases hs : walkStep x.graph.val st step with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      refine walkRun_downs_lt rest st₁ st' h ?_
      obtain ⟨tag, e⟩ := step
      unfold walkStep at hs
      split at hs
      · obtain ⟨w, hf, rfl⟩ := Option.map_eq_some_iff.mp hs
        intro e' he'
        rcases List.mem_append.mp he' with he' | he'
        · exact hd e' he'
        · simp at he'
          subst he'
          exact farEnd_lt x hf
      · cases hs; exact hd
      · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact hd
      · cases hs

omit [NeZero q] in
/-- An indexed map split at a position. -/
theorem mapIdx_split {α β : Type} (f : ℕ → α → β) (l : List α) (p : ℕ) (hp : p < l.length) :
    l.mapIdx f = (l.take p).mapIdx f ++ [f p l[p]] ++ (l.drop (p + 1)).mapIdx (fun j => f (j + (p + 1))) := by
  conv_lhs => rw [← List.take_append_drop p l, List.drop_eq_getElem_cons hp]
  rw [List.mapIdx_append, List.mapIdx_cons]
  have ht : (l.take p).length = p := by simp; omega
  simp only [ht, List.append_assoc, List.singleton_append, Nat.zero_add]
  have hf : (fun i => f (i + 1 + p)) = (fun j => f (j + (p + 1))) :=
    funext fun j => by rw [show j + 1 + p = j + (p + 1) by omega]
  rw [hf]

/-- The vertices and kernels of the legs after the edge maps at the positions below `p`. -/
def edgeLabs (E : List VertexCode) (ws : List (ℕ × VertexCode)) (p : ℕ) :
    List (ℕ × (Fin q → Fin q → L.K)) :=
  ws.mapIdx fun j y => (E.idxOf y.2, if j < p then T.legKernel y.2.1 else deltaK)

/-- **The edge maps of the off-tree legs on a sum over colourings**: every leg of the left shore carries the kernel
`q^{-1/2} H` to the colour of its vertex. -/
theorem represents_edgesUpTo {root : L.K} (TL : T.Laws root) (E : List VertexCode) (ws : List (ℕ × VertexCode))
    (W : (Fin E.length → Fin q) → L.K) (B : T.Build) (hB1 : B.1 = ws.map fun y => legLabel N y.2.1)
    (hB : Represents R.signatureMat B.2 (sumForm (ws.map fun y => E.idxOf y.2) W)) :
    ∀ p, Represents R.signatureMat (T.edgesUpTo B p).2 (sumFormK (T.edgeLabs E ws p) W)
  | 0 => by
    rw [edgesUpTo_zero]
    have e : T.edgeLabs E ws 0 = (ws.map fun y => E.idxOf y.2).map fun i => (i, (deltaK : Fin q → Fin q → L.K)) := by
      apply List.ext_getElem (by simp [edgeLabs])
      intro j h1 h2
      simp [edgeLabs]
    rw [e]
    exact represents_congr R.signatureMat hB fun cs _ => sumForm_eq_sumFormK _ W cs
  | p + 1 => by
    have ih := represents_edgesUpTo TL E ws W B hB1 hB p
    rw [edgesUpTo_succ, edgeStep]
    have hG : ∀ (hu : ∀ b ∈ [T.letter (legLabel N false)], R.letterDim b = q)
        (hv : ∀ b ∈ T.legs [(true, Degree.one)], R.letterDim b = q) yv z,
        R.couponMatrix (T.edgeMap false) T.edgeMap_in_legs T.edgeMap_out_legs yv z =
          T.gEdge false (colours _ hv yv) (colours _ hu z) := by
      rintro hu hv ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
      exact (TL.edgeMap false y x).trans rfl
    have hr := T.represents_growAt (T.edgesUpTo B p) p (legLabel N false) (T.edgeMap false) T.edgeMap_in_legs
      [(true, Degree.one)] T.edgeMap_out_legs _ ih (T.gEdge false) hG
    have hfst : (T.edgesUpTo B p).1[p]? = (ws[p]?).map fun y => legLabel N y.2.1 := by
      rw [T.edgesUpTo_fst, List.getElem?_mapIdx, hB1, List.getElem?_map]
      cases ws[p]? <;> simp
    by_cases hp : p < ws.length
    · have hsplitp := mapIdx_split (fun j (y : ℕ × VertexCode) =>
        (E.idxOf y.2, if j < p then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K))) ws p hp
      have hsplitp1 := mapIdx_split (fun j (y : ℕ × VertexCode) =>
        (E.idxOf y.2, if j < p + 1 then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K))) ws p hp
      have hA : (ws.take p).mapIdx (fun j (y : ℕ × VertexCode) =>
            (E.idxOf y.2, if j < p + 1 then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K))) =
          (ws.take p).mapIdx (fun j (y : ℕ × VertexCode) =>
            (E.idxOf y.2, if j < p then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K))) := by
        rw [List.mapIdx_eq_mapIdx_iff]
        intro j hj
        simp at hj
        simp [show j < p by omega, show j < p + 1 by omega]
      have hB' : (ws.drop (p + 1)).mapIdx (fun j (y : ℕ × VertexCode) =>
            (E.idxOf y.2, if j + (p + 1) < p + 1 then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K))) =
          (ws.drop (p + 1)).mapIdx (fun j (y : ℕ × VertexCode) =>
            (E.idxOf y.2, if j + (p + 1) < p then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K))) := by
        rw [List.mapIdx_eq_mapIdx_iff]
        intro j hj
        simp [show ¬j + (p + 1) < p + 1 by omega, show ¬j + (p + 1) < p by omega]
      have hlenA : ((ws.take p).mapIdx (fun j (y : ℕ × VertexCode) =>
          (E.idxOf y.2, if j < p then T.legKernel y.2.1 else (deltaK : Fin q → Fin q → L.K)))).length = p := by
        simp; omega
      rw [hfst, List.getElem?_eq_getElem hp] at hr
      by_cases hb : ws[p].2.1 = false
      · have hcond : (some (legLabel N ws[p].2.1) = some (legLabel N false)) := by rw [hb]
        simp only [Option.map_some, hcond, ↓reduceIte] at hr
        refine represents_congr R.signatureMat hr fun cs hcs => ?_
        simp only [edgeLabs]
        rw [hsplitp, hsplitp1, hA, hB']
        simp only [lt_irrefl, ↓reduceIte, lt_add_one, hb]
        refine insertValue_kernel p _ _ hlenA _ _ _ (T.gEdge false) (fun z v => ?_) W cs ?_
        · simp [legKernel, gEdge, deltaK, mul_ite, Finset.sum_ite_eq']
        · rw [hcs, ← edgeStep, ← edgesUpTo_succ, T.edgesUpTo_fst, hB1]
          simp [legs]
          omega
      · have hcond : ¬(some (legLabel N ws[p].2.1) = some (legLabel N false)) := by
          simp [legLabel, hb]
        simp only [Option.map_some, hcond, ↓reduceIte] at hr
        have e : T.edgeLabs E ws (p + 1) = T.edgeLabs E ws p := by
          simp only [edgeLabs]
          rw [hsplitp, hsplitp1, hA, hB']
          have : ws[p].2.1 = true := by simpa using hb
          simp [this, legKernel]
        rw [e]
        exact hr
    · have hnone : ws[p]? = none := List.getElem?_eq_none (by omega)
      rw [hfst, hnone] at hr
      simp only [Option.map_none, reduceCtorEq, ↓reduceIte] at hr
      have e : T.edgeLabs E ws (p + 1) = T.edgeLabs E ws p := by
        simp only [edgeLabs]
        rw [List.mapIdx_eq_mapIdx_iff]
        intro j hj
        simp [show j < p by omega, show j < p + 1 by omega]
      rw [e]
      exact hr

/-- The closed tree represents the value of the expanded diagram. -/
theorem represents_closedTree {root : L.K} (TL : T.Laws root) (E : List VertexCode) (ws : List (ℕ × VertexCode))
    (W : (Fin E.length → Fin q) → L.K) (B : T.Build) (hB1 : B.1 = ws.map fun y => legLabel N y.2.1)
    (hB : Represents R.signatureMat B.2 (sumForm (ws.map fun y => E.idxOf y.2) W)) :
    Represents R.signatureMat (T.closedTree B)
      (sumFormK (ws.map fun y => (E.idxOf y.2, T.legKernel y.2.1)) W) := by
  have h := T.represents_edgesUpTo TL E ws W B hB1 hB B.1.length
  have e : T.edgeLabs E ws B.1.length = ws.map fun y => (E.idxOf y.2, T.legKernel y.2.1) := by
    apply List.ext_getElem (by simp [edgeLabs])
    intro j h1 h2
    simp [edgeLabs] at h1 ⊢
    simp [hB1, h1]
  rw [e] at h
  exact represents_recast _ _ h

/-- **The value of the expanded diagram** of a fielded input legal for the residue palette,
along a correct plane tree code: `q^{-n_E/2} Z(G)`. -/
theorem value_compiledExpr {root : L.K} (TL : T.Laws root) (hlaw : Res.Law x)
    (code : PlaneTreeCode) (hc : PlaneTreeCorrect x.graph.val code) :
    Expr.value R.letterDim R.signatureMat (T.compiledExpr x code) () () =
      T.invRoot ^ x.graph.val.edges.length * embed (fieldedValue Pr x) := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hc.replays
  have hnd : st.entered.Nodup := (hc.entered st hst).nodup_iff.mpr (nodup_vertexCodes x)
  obtain ⟨i0, g0⟩ := T.walkInv_init TL x code.1
  have hval : ∀ e ∈ st.downs, e < x.graph.val.edges.length :=
    walkRun_downs_lt x code.2.1 _ st hst (by simp [WalkState.init])
  have hdnd := hc.downs_nodup st hst
  have hlegs := hc.legs st hst
  have close : ∀ v ∈ st.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v :=
    fun v hv => closable_of_law x hlaw st hlegs hdnd hval v ((hc.entered st hst).subset hv)
  obtain ⟨i1, g1⟩ := T.walkInv_buildWalk TL x st close code.2.1 (WalkState.init code.1) _ hst
    hnd g0 i0
  have hstack : st.stack = [code.1] := hc.returns st hst
  have hrootE : code.1 ∈ st.entered := g1.word_mem code.1 (by simp [walkWord, hstack])
  have i2 := T.walkInv_up TL x st _ code.1 [] hstack (close code.1 hrootE) i1
  have htree : T.treeState x code = T.counitAt (T.buildWalk x (WalkState.init code.1)
      (T.fieldsAt 0 code.1.1 (T.rootState code.1.1) (marksAt x code.1)) code.2.1)
      st.legs.length code.1.1 := by
    simp only [treeState, hst, Option.getD_some]
  have i2' : T.WalkInv x { st with stack := [] } (T.treeState x code) := by
    rw [htree]; exact i2
  have h1 : (T.treeState x code).1 = st.legs.map fun y => legLabel N y.2.1 := by
    rw [i2'.1]
    simp [walkLabels]
  have hcap : CapWord x st.legs
      ((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs) :=
    ⟨hlegs, List.nodup_range.filter _⟩
  have hsome := T.capSys_isSome x code.2.2 st.legs _ hcap (hc.caps st hst)
  rw [← h1] at hsome
  obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.mp hsome
  have hexpr : T.compiledExpr x code = Expr.comp (T.closedTree (T.treeState x code)) c := by
    unfold compiledExpr
    simp only [hst, Option.getD_some, hcs]
  rw [hexpr]
  have hv := T.value_capSys TL (capPositions st.legs code.2.2) (T.treeState x code).1
    (T.closedTree (T.treeState x code)) _ c
    (T.represents_closedTree TL st.entered st.legs _ (T.treeState x code) h1 (by
      have h2 := i2'.2
      simp only [walkWord, List.append_nil, List.map_map] at h2
      exact h2)) hcs
  refine hv.trans ?_
  rw [h1]
  have hlegsE : ∀ y ∈ st.legs, y.2 ∈ st.entered := fun y hy =>
    g1.word_mem y.2 (by simp only [walkWord, List.mem_append, List.mem_map]; exact Or.inl ⟨y, hy, rfl⟩)
  rw [T.capEval_sumFormK x st.entered code.2.2 st.legs _
    (T.walkWeight x { st with stack := [] }) _ hcap (hc.caps st hst) hlegsE (fun _ _ => rfl)]
  have hcd : (code.2.2 ++ st.downs).Perm (List.range x.graph.val.edges.length) :=
    ((caps_perm x code.2.2 st.legs _ hcap (fun e he => by
      simpa using (List.mem_filter.mp he).1) (hc.caps st hst)).append_right _).trans
      (offs_downs_perm x st.downs hdnd hval)
  exact T.sum_weight x st.entered st.downs code.2.2 (hc.entered st hst) hnd hcd

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
