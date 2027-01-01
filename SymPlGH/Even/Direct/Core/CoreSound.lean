module

public import SymPlGH.Even.Direct.Core.CoreTag0

/-!
# The readers of the moves read the data of a written state

Lemmas 14.7, 14.8 and 14.23: on a written state the readers of the moves return the data of
the state. Every ribbon of a well-formed drawing is a port of exactly two nodes, so the node on a ribbon other than a
given one is unique (`portNode?_eq`). Walking from the leg of a corner, the walk therefore passes the strips of the
stem in order, from the corner to the root, and stops at the COPY node of the root (`walk_chain`): it returns the root
and the links of the stem (`walkFrom_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

/-! ## The node on a ribbon -/

/-- The number of nodes containing `e` is at most the count of `e` in the flat map. -/
theorem filter_length_le_count {α : Type} (l : List α) (f : α → List ℕ) (e : ℕ) :
    (l.filter fun v => decide (e ∈ f v)).length ≤ (l.flatMap f).count e := by
  induction l with
  | nil => simp
  | cons v l ih =>
      rw [List.flatMap_cons, List.count_append]
      by_cases h : e ∈ f v
      · have := List.count_pos_iff.mpr h
        simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

/-- A pair is in the indexed list exactly when it is the entry at its index. -/
theorem mem_indexed_iff {vs : List MacroVertex} {k : ℕ} {v : MacroVertex} : (k,v) ∈ indexed vs ↔ vs[k]? = some v := by
  unfold indexed
  constructor
  · intro h
    rw [List.mem_iff_getElem] at h
    obtain ⟨i, hi, e⟩ := h
    rw [List.length_mapIdx] at hi
    rw [List.getElem_mapIdx] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact List.getElem?_eq_getElem hi
  · intro h
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.mem_iff_getElem]
    exact ⟨k, by simpa using hk, by simp [e]⟩

/-- The second components of the indexed list are the list. -/
theorem indexed_map_snd (vs : List MacroVertex) : (indexed vs).map Prod.snd = vs := by
  apply List.ext_getElem
  · simp [indexed]
  · intro i h1 h2
    simp [indexed]

/-- **The node on a ribbon other than a given one is unique** when the ribbon is a port of at most two nodes. -/
theorem portNode?_eq {vs : List MacroVertex} {r a b : ℕ} {va vb : MacroVertex} (ha : vs[a]? = some va)
    (hb : vs[b]? = some vb) (hab : a ≠ b) (hra : r ∈ va.2.map Prod.fst) (hrb : r ∈ vb.2.map Prod.fst)
    (h2 : (vs.flatMap fun v => v.2.map Prod.fst).count r ≤ 2) : portNode? vs r a = some (b,vb) := by
  set F := (indexed vs).filter fun p => decide (r ∈ p.2.2.map Prod.fst) with hF
  have hFlen : F.length ≤ 2 := by
    have e1 : F.map Prod.snd = vs.filter fun v => decide (r ∈ v.2.map Prod.fst) := by
      conv_rhs => rw [← indexed_map_snd vs]
      rw [List.filter_map, hF]
      rfl
    have := filter_length_le_count vs (fun v => v.2.map Prod.fst) r
    rw [← e1, List.length_map] at this
    omega
  have hnd : F.Nodup := by
    have : (indexed vs).Nodup := by
      unfold indexed
      rw [List.nodup_iff_injective_get]
      intro i j e
      simp only [List.get_eq_getElem, List.getElem_mapIdx] at e
      exact Fin.ext (Prod.mk.inj e).1
    exact this.filter _
  have haF : (a,va) ∈ F := List.mem_filter.mpr ⟨mem_indexed_iff.mpr ha, by simpa using hra⟩
  have hbF : (b,vb) ∈ F := List.mem_filter.mpr ⟨mem_indexed_iff.mpr hb, by simpa using hrb⟩
  have only : ∀ p ∈ F, p.1 ≠ a → p = (b,vb) := by
    intro p hp hpa
    by_contra hne
    have hpb : p.1 ≠ b := by
      intro e
      apply hne
      have hp' := mem_indexed_iff.mp (List.mem_filter.mp hp).1
      obtain ⟨k, v⟩ := p
      dsimp only at e
      subst e
      rw [hb] at hp'
      simp only [Option.some.injEq] at hp'
      rw [hp']
    have h3 : ({(a,va), (b,vb), p} : Finset (ℕ × MacroVertex)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact fun e => hne e.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun e => hab (congrArg Prod.fst e), fun e => hpa ?_⟩
        rw [← e]
    have hsub : ({(a,va), (b,vb), p} : Finset (ℕ × MacroVertex)) ⊆ F.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | rfl | rfl
      · exact haF
      · exact hbF
      · exact hp
    have := Finset.card_le_card hsub
    rw [h3, List.toFinset_card_of_nodup hnd] at this
    omega
  unfold portNode?
  have hG : (indexed vs).filter (fun p => decide (p.1 ≠ a) && decide (r ∈ p.2.2.map Prod.fst)) =
      F.filter fun p => decide (p.1 ≠ a) := by
    rw [hF, List.filter_filter]
  rw [hG]
  have hmem : (b,vb) ∈ F.filter fun p => decide (p.1 ≠ a) :=
    List.mem_filter.mpr ⟨hbF, by simpa using Ne.symm hab⟩
  cases hh : (F.filter fun p => decide (p.1 ≠ a)).head? with
  | none =>
      rw [List.head?_eq_none_iff] at hh
      rw [hh] at hmem
      exact absurd hmem List.not_mem_nil
  | some p =>
      have hp := List.mem_of_mem_head? hh
      obtain ⟨hpF, hpa⟩ := List.mem_filter.mp hp
      rw [only p hpF (by simpa using hpa)]

/-! ## Chains -/

/-- The end of a link chain with one more link is its next leg. -/
theorem linkEnd_append_single (r : ℕ) : ∀ (pre : List StripLink) (l : StripLink),
    linkEnd r (pre ++ [l]) = l.2.2.1
  | [], (_,_,_,_) => rfl
  | (_,_,nx,_) :: pre, l => by
      simp only [List.cons_append, linkEnd]
      exact linkEnd_append_single nx pre l

/-- The legs of a link chain with one more link end with its next leg. -/
theorem linkLegs_append_single (r : ℕ) : ∀ (pre : List StripLink) (l : StripLink),
    linkLegs r (pre ++ [l]) = linkLegs r pre ++ [l.2.2.1]
  | [], (_,_,_,_) => rfl
  | (_,_,nx,_) :: pre, l => by
      simp only [List.cons_append, linkLegs]
      rw [linkLegs_append_single nx pre l]

/-- The link nodes of a chain with one more link end with the node of that link. -/
theorem linkNodes_append_single (label r : ℕ) : ∀ (pre : List StripLink) (l : StripLink),
    linkNodes label r (pre ++ [l]) = linkNodes label r pre ++ [linkNodeOf label (l, linkEnd r pre)]
  | [], (y₁,y₂,nx,fr) => by
      cases fr <;> rfl
  | (y₁,y₂,nx,fr) :: pre, l => by
      simp only [List.cons_append, linkNodes, linkEnd]
      rw [linkNodes_append_single label nx pre l]

/-- The ports of a link node are its previous leg and next leg, in the order given by the flag. -/
theorem portAt_linkNodeOf (label : ℕ) (l : StripLink) (p : ℕ) :
    (portAt (linkNodeOf label (l,p)) 0 = p ∧ portAt (linkNodeOf label (l,p)) 2 = l.2.2.1 ∧ l.2.2.2 = true) ∨
      (portAt (linkNodeOf label (l,p)) 0 = l.2.2.1 ∧ portAt (linkNodeOf label (l,p)) 2 = p ∧ l.2.2.2 = false) := by
  obtain ⟨y₁, y₂, nx, fr⟩ := l
  cases fr
  · right; exact ⟨rfl, rfl, rfl⟩
  · left; exact ⟨rfl, rfl, rfl⟩

/-- The legs of every link node are legs of the chain. -/
theorem legs_of_linkNodes (label r : ℕ) : ∀ (links : List StripLink), ∀ v ∈ linkNodes label r links,
    portAt v 0 ∈ linkLegs r links ∧ portAt v 2 ∈ linkLegs r links
  | [], v, hv => absurd hv List.not_mem_nil
  | (y₁,y₂,nx,fr) :: rest, v, hv => by
      rw [linkNodes] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have h := portAt_linkNodeOf label (y₁,y₂,nx,fr) r
        simp only [linkLegs]
        have hr : r ∈ r :: linkLegs nx rest := List.mem_cons_self
        have hn : nx ∈ r :: linkLegs nx rest := List.mem_cons_of_mem _ (by rw [linkLegs_eq]; exact List.mem_cons_self)
        cases fr
        · exact ⟨hn, hr⟩
        · exact ⟨hr, hn⟩
      · obtain ⟨h1, h2⟩ := legs_of_linkNodes label nx rest v hv
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- A link node has four ports, carries the label, and has the `y`-names of its link. -/
theorem linkNodeOf_ports (label : ℕ) (l : StripLink) (p : ℕ) :
    (linkNodeOf label (l,p)).2.length = 4 ∧ hasLabel label (linkNodeOf label (l,p)) = true ∧
      portAt (linkNodeOf label (l,p)) 1 = l.1 ∧ portAt (linkNodeOf label (l,p)) 3 = l.2.1 ∧
      p ∈ (linkNodeOf label (l,p)).2.map Prod.fst ∧ l.2.2.1 ∈ (linkNodeOf label (l,p)).2.map Prod.fst := by
  obtain ⟨y₁, y₂, nx, fr⟩ := l
  cases fr <;> simp [linkNodeOf, stripNode, hasLabel, portAt]

/-- Every link node carries the label. -/
theorem label_of_linkNodes (label r : ℕ) : ∀ (links : List StripLink), ∀ v ∈ linkNodes label r links,
    hasLabel label v = true
  | [], v, hv => absurd hv List.not_mem_nil
  | (y₁,y₂,nx,fr) :: rest, v, hv => by
      rw [linkNodes] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · cases fr <;> simp [stripNode, hasLabel]
      · exact label_of_linkNodes label nx rest v hv

/-! ## The walk along a stem -/

section Walk

variable {strip : ℕ} {vs : List MacroVertex} {r₀ : ℕ} {copyN : MacroVertex} {ic : ℕ}

/-- A walk step on a stopped walk leaves it unchanged. -/
theorem walkStep_stopped (strip : ℕ) (vs : List MacroVertex) (r c : ℕ) (a : List StripLink) :
    walkStep strip vs (r,c,a,true) = (r,c,a,true) := rfl

/-- Iterating the walk step on a stopped walk leaves it unchanged. -/
theorem iterate_stopped (strip : ℕ) (vs : List MacroVertex) (r c : ℕ) (a : List StripLink) :
    ∀ n, (walkStep strip vs)^[n] (r,c,a,true) = (r,c,a,true)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply, walkStep_stopped]
      exact iterate_stopped strip vs r c a n

/-- **The walk along a chain of strips** from its end, leaving a node on the end other than the COPY node and the
strips, passes the strips in order and stops at the COPY node of the root, with the links of the chain. -/
theorem walk_chain (htw : ∀ e, (vs.flatMap fun v => v.2.map Prod.fst).count e ≤ 2)
    (hic : vs[ic]? = some copyN) (hcopyR : r₀ ∈ copyN.2.map Prod.fst) (hcopyL : hasLabel strip copyN = false) :
    ∀ (pre : List StripLink) (cur : ℕ) (curN : MacroVertex) (acc : List StripLink),
      vs[cur]? = some curN → linkEnd r₀ pre ∈ curN.2.map Prod.fst → curN ≠ copyN →
      curN ∉ linkNodes strip r₀ pre → (∀ v ∈ linkNodes strip r₀ pre, v ∈ vs) → (linkLegs r₀ pre).Nodup →
      ∃ c' v', vs[c']? = some v' ∧ r₀ ∈ v'.2.map Prod.fst ∧ v' ≠ copyN ∧
        (walkStep strip vs)^[pre.length + 1] (linkEnd r₀ pre, cur, acc, false) = (r₀, c', pre ++ acc, true) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
      intro cur curN acc hcur hr hne _ _ _
      have hneq : cur ≠ ic := by
        intro e
        subst e
        rw [hic] at hcur
        exact hne (Option.some.inj hcur).symm
      simp only [linkEnd] at hr
      have hp := portNode?_eq hcur hic hneq hr hcopyR (htw r₀)
      refine ⟨cur, curN, hcur, hr, hne, ?_⟩
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, linkEnd, walkStep, hp, hcopyL,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  | append_singleton pre l ih =>
      intro cur curN acc hcur hr hne hnot hnodes hlegs
      obtain ⟨y₁, y₂, nx, fr⟩ := l
      rw [linkNodes_append_single] at hnot hnodes
      rw [linkEnd_append_single] at hr
      rw [linkLegs_append_single] at hlegs
      dsimp only at hr hlegs
      have hNvs : linkNodeOf strip ((y₁,y₂,nx,fr), linkEnd r₀ pre) ∈ vs :=
        hnodes _ (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨iN, hiN⟩ := List.mem_iff_getElem?.mp hNvs
      obtain ⟨-, hlab, -, -, hprevN, hnxN⟩ := linkNodeOf_ports strip (y₁,y₂,nx,fr) (linkEnd r₀ pre)
      dsimp only at hnxN
      have hcurN : curN ≠ linkNodeOf strip ((y₁,y₂,nx,fr), linkEnd r₀ pre) :=
        fun e => hnot (e ▸ List.mem_append_right _ (List.mem_singleton_self _))
      have hneq : cur ≠ iN := by
        intro e
        subst e
        rw [hiN] at hcur
        exact hcurN (Option.some.inj hcur).symm
      have hp := portNode?_eq hcur hiN hneq hr hnxN (htw nx)
      -- the end of the chain before the last link is not the end of the chain
      have hprevlegs : linkEnd r₀ pre ∈ linkLegs r₀ pre := by
        rw [linkEnd_eq, linkLegs_eq, List.getD_eq_getElem?_getD]
        have : pre.length < (r₀ :: pre.map (·.2.2.1)).length := by simp
        rw [List.getElem?_eq_getElem this, Option.getD_some]
        exact List.getElem_mem this
      have hnxnot : nx ∉ linkLegs r₀ pre :=
        fun h => (List.nodup_append.mp hlegs).2.2 nx h nx (List.mem_singleton_self nx) rfl
      have hprevne : linkEnd r₀ pre ≠ nx := fun e => hnxnot (e ▸ hprevlegs)
      -- one step of the walk passes the last strip
      have hstep : walkStep strip vs (nx, cur, acc, false) =
          (linkEnd r₀ pre, iN, (y₁,y₂,nx,fr) :: acc, false) := by
        simp only [walkStep, hp]
        cases fr
        · simp [linkNodeOf, stripNode, hasLabel, portAt, hprevne]
        · simp [linkNodeOf, stripNode, hasLabel, portAt]
      -- the rest of the walk along the chain before the last link
      have hNnot : linkNodeOf strip ((y₁,y₂,nx,fr), linkEnd r₀ pre) ∉ linkNodes strip r₀ pre := by
        intro hmem
        have := legs_of_linkNodes strip r₀ pre _ hmem
        cases fr
        · exact hnxnot (by simpa [linkNodeOf, stripNode, portAt] using this.1)
        · exact hnxnot (by simpa [linkNodeOf, stripNode, portAt] using this.2)
      have hNcopy : linkNodeOf strip ((y₁,y₂,nx,fr), linkEnd r₀ pre) ≠ copyN := by
        intro e
        rw [← e, hlab] at hcopyL
        exact absurd hcopyL (by decide)
      obtain ⟨c', v', hc', hr', hne', hit⟩ := ih iN _ ((y₁,y₂,nx,fr) :: acc) hiN hprevN hNcopy hNnot
        (fun v hv => hnodes v (List.mem_append_left _ hv)) (List.nodup_append.mp hlegs).1
      refine ⟨c', v', hc', hr', hne', ?_⟩
      rw [List.length_append, List.length_singleton, Function.iterate_succ_apply, linkEnd_append_single]
      dsimp only
      rw [hstep, hit]
      simp

/-- Folding the walk step over a list iterates it as often as the list is long. -/
theorem foldl_walk (strip : ℕ) (vs : List MacroVertex) :
    ∀ (es : List MacroVertex) (w : WalkState), es.foldl (fun w _ => walkStep strip vs w) w =
      (walkStep strip vs)^[es.length] w
  | [], _ => rfl
  | e :: es, w => by
      rw [List.foldl_cons, foldl_walk strip vs es, List.length_cons, Function.iterate_succ_apply]

/-- **The walk from the leg of a corner returns the root and the links of the stem**, and the node it leaves at the
root carries the root, so the COPY node is the node on the root other than it. -/
theorem walkFrom_chain (htw : ∀ e, (vs.flatMap fun v => v.2.map Prod.fst).count e ≤ 2)
    (hic : vs[ic]? = some copyN) (hcopyR : r₀ ∈ copyN.2.map Prod.fst) (hcopyL : hasLabel strip copyN = false)
    (links : List StripLink) (c₀ : ℕ) (cornerN : MacroVertex) (hc₀ : vs[c₀]? = some cornerN)
    (hcr : linkEnd r₀ links ∈ cornerN.2.map Prod.fst) (hcl : hasLabel strip cornerN = false)
    (hcne : cornerN ≠ copyN) (hnodes : ∀ v ∈ linkNodes strip r₀ links, v ∈ vs) (hlegs : (linkLegs r₀ links).Nodup)
    (hlen : links.length + 1 ≤ vs.length) :
    ∃ c' v', vs[c']? = some v' ∧ r₀ ∈ v'.2.map Prod.fst ∧ v' ≠ copyN ∧
      walkFrom strip vs (linkEnd r₀ links) c₀ = (r₀, c', links, true) := by
  have hnot : cornerN ∉ linkNodes strip r₀ links := fun h => by
    rw [label_of_linkNodes strip r₀ links cornerN h] at hcl
    exact absurd hcl (by decide)
  obtain ⟨c', v', hc', hr', hne', hit⟩ := walk_chain htw hic hcopyR hcopyL links c₀ cornerN [] hc₀ hcr hcne hnot
    hnodes hlegs
  refine ⟨c', v', hc', hr', hne', ?_⟩
  rw [walkFrom, foldl_walk, show vs.length = (vs.length - (links.length + 1)) + (links.length + 1) by omega,
    Function.iterate_add_apply, hit, List.append_nil, iterate_stopped]

end Walk

end SymPlGH.Record.Direct.CoreProg
