module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreShape
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.Route.RouteTyped
public import SymPlGH.Even.Direct.IslandLabels

/-!
# The nodes of the route with the island cores

Lemma 14.34 (the coupons of list `1` are table entries), Lemmas 14.36 and 14.37
(the enlarged recipe of an island owner).

Over the node tables with the island cores (`routeCoreNodeTables`) the labels of the island core coupons are of list
`1`. They are no old labels, so every node of a terminal state is represented by its expression when the list-`1`
coupons of its owners have table entries (`routeCoreNodeRep`). At the island labels of the table
(`ReplayTable.islandLabel`), the labels of the island core coupons are those of their sides
(`coreLabel_mem_islandLabels`, `exists_coreKind_of_mem_islandLabels`), and the table with the island cores has an
entry at the shape of every kind it reads (`coreAt_some_of_shapeAt`). So a shaped state whose island coupons sit at the
types of their labels has table entries at its list-`1` coupons, with the entries of their table coupons
(`listOneEntries_routeCore`). The closure entries are blind to the summed letters (`clAtOf_sumBlind`). A route-typed
state whose nodes are nodes of the record has its occurrences typed over the node tables with the island cores
(`routeCoreTyped_of_routeTyped`): the labels its owners read off the old and further labels are of list `1` with the
island cores (`mem_routeCoreListOne_of_record`), the owners reading no corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The kinds of the labels -/

section Labels

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {lab : IslandShape → ℕ}

/-- A label of no island core coupon is read by no kind. -/
theorem routeCoreOf_eq_none {l : ℕ} (h : ∀ k ∈ coreKinds T, coreLabel T lab k ≠ l) : routeCoreOf T lab l = none := by
  cases hk : routeCoreOf T lab l with
  | none => rfl
  | some k =>
      obtain ⟨hl, hk'⟩ := routeCoreOf_mem hk
      exact absurd hl.symm (h k hk')

/-- The closures read by the table are those of the charts of their side. -/
theorem mem_charts_of_cl {s : Bool} {ch : ℕ} (h : CoreKind.cl s ch ∈ coreKinds T) : ch ∈ T.charts s := by
  unfold coreKinds at h
  obtain ⟨s', -, hs⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hs with h' | h'
  · simp at h'
  · obtain ⟨ch', hch, e⟩ := List.mem_map.mp h'
    cases e
    exact hch

/-- **The label of every kind read by the table is an island label of its side** (Lemma 14.37). -/
theorem coreLabel_mem_islandLabels {k : CoreKind} (hk : k ∈ coreKinds T) :
    ∃ s, coreLabel T T.islandLabel k ∈ T.islandLabels s := by
  unfold coreKinds at hk
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hk
  refine ⟨s, ?_⟩
  rcases List.mem_append.mp hs with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [coreLabel, ReplayTable.islandLabel, ReplayTable.islandLabels, PhysicalLabels.strand]
  · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp h
    unfold ReplayTable.islandLabels
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ch, hch, rfl⟩))

/-- **Every island label of a side is the label of a kind read by the table** (Lemma 14.37). -/
theorem exists_coreKind_of_mem_islandLabels {s : Bool} {l : ℕ} (hl : l ∈ T.islandLabels s) :
    ∃ k ∈ coreKinds T, coreLabel T T.islandLabel k = l := by
  have hm : ∀ k : CoreKind, (k = .cu s ∨ k = .dp s ∨ k = .sl s ∨ k = .dl s) ∨ (∃ ch ∈ T.charts s, k = .cl s ch) →
      k ∈ coreKinds T := by
    intro k hk
    unfold coreKinds
    refine List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_append.mpr ?_⟩
    rcases hk with hk | ⟨ch, hch, rfl⟩
    · left
      rcases hk with rfl | rfl | rfl | rfl <;> simp
    · exact Or.inr (List.mem_map.mpr ⟨ch, hch, rfl⟩)
  unfold ReplayTable.islandLabels at hl
  rcases List.mem_append.mp hl with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨.cu s, hm _ (Or.inl (Or.inl rfl)), rfl⟩
    · exact ⟨.dp s, hm _ (Or.inl (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨.sl s, hm _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨.dl s, hm _ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩
  · obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp h
    exact ⟨.cl s ch, hm _ (Or.inr ⟨ch, hch, rfl⟩), rfl⟩

/-- A label that is no island label is read by no kind. -/
theorem routeCoreOf_islandLabel_none {l : ℕ} (h : ∀ s, l ∉ T.islandLabels s) :
    routeCoreOf T T.islandLabel l = none :=
  routeCoreOf_eq_none fun k hk e => by
    obtain ⟨s, hs⟩ := coreLabel_mem_islandLabels hk
    exact h s (e ▸ hs)

/-- The transport label is no island label. -/
theorem ReplayTable.transportLabel_not_mem_islandLabels (T : ReplayTable K) (s : Bool) :
    T.transportLabel ∉ T.islandLabels s :=
  fun h => (T.apart_of_mem_islandLabels h).2.2.2.2.1 rfl

/-- No label of an island core coupon is old. -/
theorem coreLabel_islandLabel_not_old {k : CoreKind} (hk : k ∈ coreKinds T) :
    coreLabel T T.islandLabel k ∉ T.oldLabels := by
  obtain ⟨s, hs⟩ := coreLabel_mem_islandLabels hk
  exact (T.apart_of_mem_islandLabels hs).1

end Labels

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

/-- **A label of the record off the old labels, the decoders and the corners is of list `1` with the island cores**
(Lemmas 14.34 and 14.37): COPY, a strip, the transport, a chart or an island label. -/
theorem mem_routeCoreListOne_of_record {l : ℕ} (hl : l ∈ T.recordLabels) (hold : l ∉ T.oldLabels)
    (hdec : ∀ s, l ∉ T.decoders s) (hcorner : ∀ s, l ≠ T.L.corner s) :
    l ∈ routeCoreListOne T T.transportLabel T.islandLabel := by
  simp only [ReplayTable.recordLabels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact absurd h hold
  · exact absurd h (hdec false)
  · exact absurd h (hdec true)
  · subst h
    simp [routeCoreListOne, routeListOne]
  · exact absurd h (hcorner false)
  · exact absurd h (hcorner true)
  · subst h
    simp [routeCoreListOne, routeListOne]
  · subst h
    simp [routeCoreListOne, routeListOne]
  · subst h
    simp [routeCoreListOne, routeListOne]
  · simp [routeCoreListOne, routeListOne, h]
  · simp [routeCoreListOne, routeListOne, h]
  · obtain ⟨k, hk, rfl⟩ := exists_coreKind_of_mem_islandLabels h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(coreLabel T T.islandLabel k, k), List.mem_map.mpr ⟨k, hk, rfl⟩,
      rfl⟩)
  · obtain ⟨k, hk, rfl⟩ := exists_coreKind_of_mem_islandLabels h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(coreLabel T T.islandLabel k, k), List.mem_map.mpr ⟨k, hk, rfl⟩,
      rfl⟩)

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-! ## The nodes of a terminal state -/

theorem routeCoreNodeTables_freshFlags (transportLabel : ℕ) (lab : IslandShape → ℕ) :
    (H.routeCoreNodeTables f conj transportLabel lab).freshFlags =
      routeFreshFlags transportLabel (routeCoreOf T lab) (routeChartL T) := rfl

/-- **An old label is not of list `1` with the island cores** when no label of an island core coupon is old. -/
theorem routeCoreNodeTables_listOne_old (transportLabel : ℕ) (lab : IslandShape → ℕ)
    (transportOld : transportLabel ∉ T.oldLabels) (coreOld : ∀ k ∈ coreKinds T, coreLabel T lab k ∉ T.oldLabels)
    {l : ℕ} (hl : l ∈ T.oldLabels) : (H.routeCoreNodeTables f conj transportLabel lab).listOne l = false := by
  rw [routeCoreNodeTables_listOne, decide_eq_false_iff_not, routeCoreListOne]
  intro h
  rcases List.mem_append.mp h with h | h
  · have := H.listOne_old f conj transportLabel (routeCoreOf T lab) transportOld hl
    rw [routeNodeTables_listOne, decide_eq_false_iff_not] at this
    exact this h
  · obtain ⟨⟨l', k⟩, hm, rfl⟩ := List.mem_map.mp h
    unfold coreList at hm
    obtain ⟨k', hk', e⟩ := List.mem_map.mp hm
    cases e
    exact coreOld _ hk' hl

/-- **The occurrences of a route-typed state over the node tables with the island cores** (Lemmas 14.34 and 14.37):
at a state whose nodes are nodes of the record, typed at a typing whose old and further labels are not of list `1`
and whose further labels hold the decoders, a coupon not of list `1` with the island cores is not of list `1` in the
typing. The owners read labels of the record and no corner, and the other labels of the record off the old and
further ones are of list `1` with the island cores (`mem_routeCoreListOne_of_record`). -/
theorem routeCoreTyped_of_routeTyped {R : RouteTyping} {p : MacroState}
    (oldNodes : ∀ v ∈ p.1.2.2, T.RecordNode p.1 v) (h : p.RouteTyped T R)
    (htypes : R.types = routeTypes T κ.couponType κ.extraTypes) (hextra : R.extraLabels = κ.extraLabels)
    (hR : ∀ l, l ∈ T.oldLabels ∨ l ∈ κ.extraLabels → R.listOne l = false)
    (hdec : ∀ s, ∀ d ∈ T.decoders s, d ∈ κ.extraLabels) :
    p.TypedOccurrences (H.routeCoreNodeTables f conj T.transportLabel T.islandLabel).listOne
        (routeTypes T κ.couponType κ.extraTypes) ∧
      ∀ c ∈ macroTypedCoupons p.1, (H.routeCoreNodeTables f conj T.transportLabel T.islandLabel).listOne c.1 = false →
        c.1 ∈ T.oldLabels ∨ c.1 ∈ κ.extraLabels := by
  have key : ∀ c ∈ macroTypedCoupons p.1,
      (H.routeCoreNodeTables f conj T.transportLabel T.islandLabel).listOne c.1 = false → R.listOne c.1 = false := by
    intro c hc hl
    by_cases hoe : c.1 ∈ T.oldLabels ∨ c.1 ∈ κ.extraLabels
    · exact hR _ hoe
    exfalso
    rw [routeCoreNodeTables_listOne, decide_eq_false_iff_not] at hl
    rw [not_or] at hoe
    unfold macroTypedCoupons at hc
    obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
    rcases oldNodes v hv with ⟨l, hold, hvl⟩ | ⟨recipe, hr, hlabels, -⟩
    · simp only [hvl, List.mem_singleton] at hcv
      subst hcv
      exact hoe.1 hold
    · simp only [hr, List.mem_map] at hcv
      obtain ⟨c', hc', rfl⟩ := hcv
      obtain ⟨-, -, -, -, -, -, nocorner⟩ := h.2.2.2 v hv recipe hr c' hc'
      have hmem : c'.1 ∈ recipe.labels := by
        rw [← recipeTriples_fst]
        exact List.mem_map.mpr ⟨c', hc', rfl⟩
      exact hl (mem_routeCoreListOne_of_record (hlabels _ hmem) hoe.1 (fun s hs => hoe.2 (hdec s _ hs)) nocorner)
  refine ⟨fun c hc hl => ?_, fun c hc hl => ?_⟩
  · rw [← htypes]
    exact h.1 c hc (key c hc hl)
  · rw [← hextra]
    exact h.2.1 c hc (key c hc hl)

/-- **Every node of a terminal state is represented by its expression over the node tables with the island cores**
(Lemmas 14.34 and 14.37), with node scale `1`: over the datum with the coupons of the route catalogue whose names
contain the old letters, the rails and the host letter, when no label of an island core coupon is old, at a terminal
state with typed occurrences, typed owners, list-`1` coupons whose table entries have the entries of their table
coupons, and fresh pieces of one letter. -/
theorem routeCoreNodeRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hdimOf : dimOf = T.alphabet.dim) (old : ∀ x ∈ T.oldLetters, x ∈ κ.names)
    (phys : T.L.strandL ∈ κ.names ∧ T.L.strandR ∈ κ.names ∧ T.L.host ∈ κ.names)
    (transportLabel : ℕ) (lab : IslandShape → ℕ) (transportOld : transportLabel ∉ T.oldLabels)
    (coreOld : ∀ k ∈ coreKinds T, coreLabel T lab k ∉ T.oldLabels) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    {p : MacroState} (terminal : TerminalState T p)
    (typed : p.TypedOccurrences (H.routeCoreNodeTables f conj transportLabel lab).listOne
      (routeTypes T κ.couponType κ.extraTypes))
    (labels : ∀ c ∈ macroTypedCoupons p.1, (H.routeCoreNodeTables f conj transportLabel lab).listOne c.1 = false →
      c.1 ∈ T.oldLabels ∨ c.1 ∈ κ.extraLabels)
    (owners : p.1.OwnersTyped)
    (listOneEntries : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe,
      (H.routeCoreNodeTables f conj transportLabel lab).listOne c.1 = true →
        ∃ e, table c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some e ∧
          MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
            (T.alphabet.coupon c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2)))
    (freshOne : FreshPiecesOne (H.routeCoreNodeTables f conj transportLabel lab)
      (compressWords drawingProg drawingAddr p) (drawingRa p) p.1)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) :
    NodeRep (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
      (X := C.routeExpansion f conj rail table) (ws := compressWords drawingProg drawingAddr p)
      (D := T.alphabet.dim) (addr := drawingAddr p) v.2
      (nodeExpr (H.routeCoreNodeTables f conj transportLabel lab) T p.1.1 (compressWords drawingProg drawingAddr p)
        (drawingAddr p) (drawingRa p) v)
      fun col => nodeScale T (fun _ _ => 1) p.1.1 v * vertexTensor T.alphabet p.1.1 (macroWord p.1) col v := by
  subst hdimOf
  have turns := genuineTurns_datumExpansionAt C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail table
    (C.cupsGenuine hf) (C.capsGenuine hf) T.alphabet.dim
  have starts : ∀ s ∈ labelStarts p, drawingAddr p s.1 < (drawingProg p).length := fun s _ => (drawingProg_spec p s.1).1
  have hword : ∀ e ∈ p.1.ribbonNames,
      (compressWords drawingProg drawingAddr p).word (drawingAddr p e) = macroWord p.1 e := fun e _ => by
    rw [compressWords_word drawingProg drawingAddr p starts (drawingProg_spec p e).1, (drawingProg_spec p e).2]
  have fitRow : Fits (C.datum f conj).letterDim C.lo T.alphabet.dim (v.2.flatMap (portWord (macroWord p.1))) :=
    C.fits fun a ha => old _ (old_of_mem_ports terminal hv ha)
  refine nodeRep_nodeExpr T turns (H.routeCoreNodeTables f conj transportLabel lab) (fun _ _ => 1)
    (fun n => n ∈ κ.names) (fun a ha => C.letterDim_lo ha) terminal.wellFormed hword hv ?_ ?_ (fun _ _ _ => rfl) ?_
  · intro l hl hlo
    rcases terminal.oldNodes v hv with ⟨l', hl', he'⟩ | ⟨recipe, hr, _⟩
    · rw [hl] at he'
      cases he'
      rw [H.routeCoreNodeTables_listOne_old f conj transportLabel lab transportOld coreOld hl'] at hlo
      cases hlo
    · rw [hl] at hr
      cases hr
  · intro l hl hlo
    have hm := mem_macroTypedCoupons_node hv hl
    obtain ⟨k, hk, hin, hout, rep⟩ := H.occ_rep f conj hf transportLabel (routeCoreOf T lab) (labels _ hm hlo)
      (typed _ hm hlo)
    have hx : ∀ (w : List (Fin (C.datum f conj).letters)) (_ : w = [])
        (x : WordIdx (C.datum f conj).letterDim w), idxList (C.datum f conj).letterDim w x = [] := by
      rintro w rfl x
      rfl
    exact ⟨k, hk, hin, hout, fitRow, rep.congr fun y x => by rw [hx _ hin x]⟩
  · intro recipe hr
    have goodW : ∀ w ∈ recipe.addresses, ∀ a ∈ p.1.1.word w, a.1 ∈ κ.names := by
      rcases terminal.oldNodes v hv with ⟨l', _, he'⟩ | ⟨recipe', hr', _, haddr⟩
      · rw [hr] at he'
        cases he'
      · rw [hr] at hr'
        cases hr'
        intro w hw a ha
        rcases haddr w hw a ha with h | h | h
        · exact old _ h
        · rw [h]; exact phys.1
        · rw [h]; exact phys.2.1
    refine ⟨owners v hv recipe hr, fun w _ => compressWords_drawingRa p w, goodW, fitRow,
      fun c hc => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact listOneEntries v hv recipe hr c hc
    · intro hlo
      have hm := mem_macroTypedCoupons_recipe hv hr hc
      exact H.occ_rep f conj hf transportLabel (routeCoreOf T lab) (labels _ hm hlo) (typed _ hm hlo)
    · intro hlo r hrd
      have ht : c.2.2 ∈ recipe.addresses := (recipeTriples_addresses recipe c hc).2
      have hw := compressWords_drawingRa p c.2.2
      have fit : Fits (C.datum f conj).letterDim (C.routeExpansion f conj rail table).letterOf T.alphabet.dim
          ((compressWords drawingProg drawingAddr p).word (drawingRa p c.2.2)) := by
        rw [hw]
        exact C.fits fun a ha => goodW _ ht a ha
      exact (freshReadOf_denotes (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
        (X := C.routeExpansion f conj rail table) (fun _ => rfl) (by simp [pieceFlags, routeCoreNodeTables_freshFlags])
        (freshOne v hv recipe hr c hc hlo).1 fit r hrd).cast hw hw
    · -- the readers of the read inputs keep the input (Section 14)
      intro hlo ri hri
      have hs : c.2.1 ∈ recipe.addresses := (recipeTriples_addresses recipe c hc).1
      have hw := compressWords_drawingRa p c.2.1
      have fit : Fits (C.datum f conj).letterDim (C.routeExpansion f conj rail table).letterOf T.alphabet.dim
          ((compressWords drawingProg drawingAddr p).word (drawingRa p c.2.1)) := by
        rw [hw]
        exact C.fits fun a ha => goodW _ hs a ha
      exact (inReadOf_denotes (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
        (X := C.routeExpansion f conj rail table) (fun _ => rfl) (freshOne v hv recipe hr c hc hlo).2 fit ri
        hri).cast hw hw

/-! ## The entries at the shapes -/

variable {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)]}
  {rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters}

/-- The far word of the output word of a strip on a word is that word. -/
theorem farWordOf_strip (A : ℕ) (Y : Word) : farWordOf (Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)) = Y := by
  unfold farWordOf
  have hl : (Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)).length = Y.length + Y.length + 3 := by
    simp [enlargedLegWord, WordNode.dualWord]
    omega
  rw [hl, show (Y.length + Y.length + 3 - 3) / 2 = Y.length by omega]
  exact List.take_left' rfl

/-- **The table with the island cores has an entry at the shape of every kind it reads** (Lemma 14.37): the unit and
the split on the rail letter of the strand of their side, the strip on a nonempty word of old line letters, the leaf
on a word of old letters, the closure at a listed type of its label that is a key of the catalogue. -/
theorem coreAt_some_of_shapeAt {types : ℕ → List (Word × Word)} {lab : IslandShape → ℕ}
    (railA : ∀ s, nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
      (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s)
    (old : ∀ x ∈ T.oldLetters, x ∈ κ.names) (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    (clKeys : ∀ s, ∀ ch ∈ T.charts s, ∀ t ∈ types (lab (.cl (T.L.strand s) 0 ch)),
      CouponKey.occ (lab (.cl (T.L.strand s) 0 ch)) t.1 t.2 ∈ κ.keys (T := T)) :
    ∀ k ∈ coreKinds T, ∀ u v, coreShapeAt T types lab k (u, v) →
      ∃ e, H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k u v = some e := by
  intro k hk u v ht
  cases k with
  | cu s =>
      simp only [coreShapeAt, IslandShape.source, IslandShape.target, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have h₁ : ([(T.L.strand s, true), (T.L.strand s, false)] : Word) = [(T.L.strand s, true), (T.L.strand s, false)] ∧
          enlargedLegWord (T.L.strand s) = enlargedLegWord (T.L.strand s) := ⟨rfl, rfl⟩
      rw [coreAt]
      rw [dite_eq_left h₁, dite_eq_left (railA s)]
      exact ⟨_, rfl⟩
  | dp s =>
      simp only [coreShapeAt, IslandShape.source, IslandShape.target, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have h₁ : enlargedLegWord (T.L.strand s) = enlargedLegWord (T.L.strand s) ∧
          enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s) =
            enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s) := ⟨rfl, rfl⟩
      rw [coreAt]
      rw [dite_eq_left h₁, dite_eq_left (railA s)]
      exact ⟨_, rfl⟩
  | sl s =>
      simp only [coreShapeAt, IslandShape.source, IslandShape.target, Prod.mk.injEq] at ht
      obtain ⟨Y, hold, rfl, rfl⟩ := ht
      have hY := farWordOf_strip (T.L.strand s) Y
      have h₁ : enlargedLegWord (T.L.strand s) = enlargedLegWord (T.L.strand s) ∧
          Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y) =
            farWordOf (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)) ++
              (enlargedLegWord (T.L.strand s) ++
                WordNode.dualWord (farWordOf (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)))) :=
        ⟨rfl, by rw [hY]⟩
      obtain ⟨e', he'⟩ : ∃ e', slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s
          (farWordOf (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))) = some e' := by
        rw [hY]
        unfold slAtOf
        rw [dite_eq_left ⟨hold, fun y hy => old _ (hold y hy), fun y hy => lineOld y (hold y hy)⟩]
        exact ⟨_, rfl⟩
      rw [coreAt]
      rw [dite_eq_left h₁, he']
      exact ⟨_, rfl⟩
  | dl s =>
      simp only [coreShapeAt, IslandShape.source, IslandShape.target, Prod.mk.injEq] at ht
      obtain ⟨Z, hold, rfl, hv⟩ := ht
      subst v
      have h₁ : ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)]) : Word) =
          [(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)]) := rfl
      obtain ⟨e', he'⟩ : ∃ e', dlAtOf C f conj T rotIdx rotIn rotOut s Z = some e' := by
        unfold dlAtOf
        rw [ite_eq_left (fun y hy => old _ (hold y hy))]
        exact ⟨_, rfl⟩
      rw [coreAt]
      rw [dite_eq_left h₁, he']
      exact ⟨_, rfl⟩
  | cl s ch =>
      simp only [coreShapeAt, IslandShape.source, IslandShape.target, Prod.mk.injEq] at ht
      obtain ⟨⟨N, -, hv⟩, ht⟩ := ht
      have h₁ : CouponKey.occ (lab (.cl (T.L.strand s) 0 ch)) u v ∈ κ.keys (T := T) ∧
          v = [(T.L.strand s, true), (T.L.strand s, false)] :=
        ⟨clKeys s ch (mem_charts_of_cl hk) (u, v) ht, hv⟩
      rw [coreAt]
      unfold clAtOf
      rw [dite_eq_left h₁]
      exact ⟨_, rfl⟩

/-! ## The list-`1` entries of a shaped state -/

variable (nodup rotIdx rotIn rotOut line ℓ₀) (chartAt : ℕ → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **The list-`1` coupons of a shaped state have table entries with the entries of their table coupons, over the
table with the island cores** (Lemmas 14.34 and 14.37): the strips, COPY and the transports by their shapes (from
currents of the class `cur`, currents of the key data off the rails), the charts at their listed types, the island
core coupons at the types of their labels. -/
theorem listOneEntries_routeCore (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hdimOf : dimOf = T.alphabet.dim)
    (rotTable : ∀ s, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx s z) o i = rotRailEntry T s z o i)
    (hLR : T.L.strandL ≠ T.L.strandR) (hstr : ∀ s, T.L.strand s ∈ κ.names)
    (old : ∀ x ∈ T.oldLetters, x ∈ κ.names) (lineOld : ∀ y : Letter, y.1 ∈ T.oldLetters → line (loD C f conj y) = true)
    (transportApart : transportLabel ≠ T.L.copy ∧ ∀ s, transportLabel ≠ T.strip s)
    (railIn : ∀ a, rail a = true → nameLetterOf (κ := κ) (C.lo a) ∈ κ.railLetters)
    (railStrand : ∀ s, rail (T.L.strand s, true) = true) {cur : ℕ → Prop}
    (transportEntries : ∀ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) → cur M →
      T.alphabet.coupon transportLabel (X ++ [(M, false)]) ((trW (routeTr κ) X M, false) :: X) =
        transportEntry (fun M => C.lo (M, false)) (routeTr κ) (C.datum f conj).letterDim (leafE (κ := κ)) X M)
    (stripShape : Bool → Word → Word → Prop)
    (stripEntries : ∀ s u v, stripShape s u v → ∃ e, stripAt s u v = some e ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon (T.strip s) u v))
    (types : ℕ → List (Word × Word))
    (chartEntries : ∀ s, ∀ l ∈ T.charts s, ∀ u v, (u, v) ∈ types l → ∃ e, chartAt l u v = some e ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon l u v))
    (clKeys : ∀ s, ∀ ch ∈ T.charts s, ∀ t ∈ types (T.islandLabel (.cl (T.L.strand s) 0 ch)),
      CouponKey.occ (T.islandLabel (.cl (T.L.strand s) 0 ch)) t.1 t.2 ∈ κ.keys (T := T))
    (coreNodup : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (curClosed : ∀ M, cur M → ∀ x : Letter, cur (routeTr κ x M)) (curOffRail : ∀ M, cur M → rail (M, false) = false)
    (curKey : ∀ M, cur M → κ.isCurrent M = true) {p : MacroState}
    (shaped : p.ListOneShaped T transportLabel (routeTr κ) rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (chartTyped : ∀ c ∈ macroTypedCoupons p.1, ∀ s, c.1 ∈ T.charts s → c.2 ∈ types c.1) :
    ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe,
      (H.routeCoreNodeTables f conj transportLabel T.islandLabel).listOne c.1 = true →
        ∃ e, H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
            (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) rail transportLabel stripAt
            (routeCoreOf T T.islandLabel) c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some e ∧
          MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
            (T.alphabet.coupon c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2)) := by
  subst hdimOf
  intro v hv recipe hr c hc hlo
  cases hk : routeCoreOf T T.islandLabel c.1 with
  | some k =>
      obtain ⟨hl, hkm⟩ := routeCoreOf_mem hk
      obtain ⟨s, hs⟩ := coreLabel_mem_islandLabels hkm
      have hsh := (shaped v hv recipe hr c hc).2.2.2.1 s (hl ▸ hs)
      have hat := coreShapeAt_of_coreShapeOf coreNodup hk hsh
      have railA : ∀ s, nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
          (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s := fun s =>
        ⟨railIn _ (railStrand s), by rw [nameLetterOf_lo (C := C) (hstr s)]⟩
      obtain ⟨e, he⟩ := H.coreAt_some_of_shapeAt f conj (nodup := nodup) (rotIdx := rotIdx) (rotIn := rotIn)
        (rotOut := rotOut) (ℓ₀ := ℓ₀) railA old lineOld clKeys k hkm _ _ hat
      have he' : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
          (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) rail transportLabel stripAt
          (routeCoreOf T T.islandLabel) c.1 (p.1.1.word c.2.1) (p.1.1.word c.2.2) = some e := by
        rw [routeCoreTable_of_some H f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk]
        exact he
      have hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1 :=
        fun a ha => C.letterDim_lo ha
      exact ⟨e, he', H.routeCoreTable_core_mapRep rail transportLabel stripAt (routeCoreOf T T.islandLabel) hf
        (fun l k h => routeCoreOf_label h) (fun s => T.enlargedUnitLaw s) (fun s => T.enlargedSplitLaw s)
        (fun a Y => (T.islandLabel_wordFree a 0 0 Y []).1) (fun a Z => (T.islandLabel_wordFree a 0 0 [] Z).2.1)
        (slAtOf_mapRep hf rotTable hdim hstr hLR (fun s => T.enlargedStripLaw s))
        (dlAtOf_mapRep hf rotTable hdim hstr (fun s => T.enlargedLeafLaw s)) (H.clAtOf_mapRep hf T.islandLabel) hk
        _ _ e he'⟩
  | none =>
      have hlo' : (H.routeNodeTables f conj transportLabel (routeCoreOf T T.islandLabel)).listOne c.1 = true := by
        rw [routeCoreNodeTables_listOne, decide_eq_true_iff, routeCoreListOne] at hlo
        rw [routeNodeTables_listOne, decide_eq_true_iff]
        rcases List.mem_append.mp hlo with h | h
        · exact h
        · exfalso
          obtain ⟨⟨l', k⟩, hm, e⟩ := List.mem_map.mp h
          unfold coreList at hm
          obtain ⟨k', hk', e'⟩ := List.mem_map.mp hm
          cases e'
          have := routeCoreOf_coreLabel coreNodup hk'
          rw [show coreLabel T T.islandLabel _ = c.1 from e, hk] at this
          cases this
      obtain ⟨e, he, rep⟩ := H.listOneEntries_of_shaped f conj nodup rail transportLabel stripAt chartAt hf
        transportApart railIn hstr transportEntries stripShape stripEntries types chartEntries
        (routeCoreOf T T.islandLabel) curClosed curOffRail curKey shaped chartTyped v hv recipe hr c hc hlo'
      refine ⟨e, ?_, rep⟩
      rw [routeCoreTable_of_none H f conj nodup chartAt _ _ _ rail transportLabel stripAt _ hk]
      exact he

/-! ## The summed letters -/

end RouteCoupons

end SymPlGH.Record.Direct
