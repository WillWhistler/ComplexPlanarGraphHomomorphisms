module

public import SymPlGH.Even.Direct.PassStepWords
public import SymPlGH.Even.Direct.ChainLinkNodes

/-!
# The clearing of a stem as a step in region form

Lemmas 14.7, 14.8, 14.23 and 14.34. The clearing of a stem
(`ReplayTable.clearStep`) appends the concatenated word of the crossings of its chain, bundles the chain into
one strip and moves this strip through the COPY node onto the other legs. The first rewriting writes the strip
of the bundled wire and the second removes it, so clearing is a single rewriting (`ReplayTable.clearStep_eq`):
of the chain of strips and the COPY node (`ReplayTable.stemClearRegion`), by the two grouping junctions, the
COPY node on the new legs and the chain of moved strips (`ReplayTable.stemClearNodes`). Its internal
ribbons are the internal legs of the
chain and the root (`stemClearInternal`); its new ribbons are the two bundled wires, the new legs and the middle wires
of the moved chain (`ReplayTable.stemClearFresh`). Its events (`clearEvents`) write the bundled wire `B` from the
crossings and continue it onto the middle wires and onto `B'`.

* The events write distinct ribbons (`clearEvents_outNames_nodup`).
* The internal ribbons have both ports in the region (`ReplayTable.stemClearRegion_count`), and every other port of
  the region is a port of a new node with its flag: the outer `Y` ribbons at the bundling junction, the inner ones at
  the unbundling junction, the last leg at the new COPY node, the other legs at the moved strips
  (`ReplayTable.stemClearRegion_ports`).
* The clearing is a step in region form (`ReplayTable.clearStep_regionStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- Erasing two lists one after the other erases their concatenation. -/
theorem eraseAll_append {α : Type} [DecidableEq α] : ∀ (l A C : List α),
    eraseAll l (A ++ C) = eraseAll (eraseAll l A) C
  | _, [], _ => rfl
  | l, a :: A, C => eraseAll_append (l.erase a) A C

/-- **Erasing two elements from a concatenation**, the first from the left part, the second not left in it. -/
theorem eraseAll_append_pair {α : Type} [DecidableEq α] (L X : List α) (a b : α) (ha : a ∈ L)
    (hb : b ∉ eraseAll L [a]) : eraseAll (L ++ X) [a, b] = eraseAll L [a] ++ eraseAll X [b] := by
  simp only [eraseAll] at hb ⊢
  rw [List.erase_append_left X ha, List.erase_append_right _ hb]

/-- **The events of a clearing write distinct ribbons.** -/
theorem clearEvents_outNames_nodup (len tmp : ℕ → ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' : ℕ)
    (inj : Function.Injective tmp) (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ∉ chainMiddles ts ++ [B'])
    (nd : (B :: (chainMiddles ts ++ [B'])).Nodup) :
    (outNames (clearEvents len tmp links ts B B')).Nodup := by
  have bundleIn : ∀ x ∈ outNames (bundleEvents len tmp B (chainCross links)), x = B ∨ ∃ j, x = tmp j :=
    fun x hx => by
      obtain ⟨ev, hev, out, hout, e⟩ := mem_outNames.mp hx
      rcases bundleEvents_outputs _ _ _ _ ev hev out hout with h | ⟨i, h⟩
      · exact Or.inl (e.symm.trans h)
      · exact Or.inr ⟨i, e.symm.trans h⟩
  unfold clearEvents
  refine outNames_nodup_append (bundleEvents_outNames _ _ _ inj (fun j => (tmpNe j).1) _)
    (by rw [outNames_cont]; exact (List.nodup_cons.mp nd).2) fun x hx hx' => ?_
  rw [outNames_cont] at hx'
  rcases bundleIn x hx with rfl | ⟨j, rfl⟩
  · exact (List.nodup_cons.mp nd).1 hx'
  · exact (tmpNe j).2 hx'

/-- **The old legs of the COPY node are ports of the moved strips**: the strip of `(o, f, w)` reads `o`. -/
theorem stripChain_legIn (label : ℕ) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∀ t ∈ ts,
    ∃ v ∈ stripChain label yIn ts, (t.1, false) ∈ v.2
  | _, [], _, ht => absurd ht List.not_mem_nil
  | yIn, (o, f, w) :: rest, t, ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨_, List.mem_cons_self, by simp [stripNode]⟩
      · obtain ⟨v, hv, hq⟩ := stripChain_legIn label w rest t ht
        exact ⟨v, List.mem_cons_of_mem _ hv, hq⟩

/-- **The moved strips read consecutive wires**: every strip of the chain reads the wire before it and writes its
own. -/
theorem mem_stripChain (label : ℕ) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∀ v ∈ stripChain label yIn ts,
    ∃ t ∈ ts, ∃ y ∈ yIn :: ts.map (·.2.2), v = stripNode label t.1 y t.2.2 t.2.1
  | _, [], _, hv => absurd hv List.not_mem_nil
  | yIn, (o, f, w) :: rest, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨(o, f, w), List.mem_cons_self, yIn, List.mem_cons_self, rfl⟩
      · obtain ⟨t, ht, y, hy, rfl⟩ := mem_stripChain label w rest v hv
        refine ⟨t, List.mem_cons_of_mem _ ht, y, ?_, rfl⟩
        simp only [List.map_cons, List.mem_cons] at hy ⊢
        exact Or.inr hy

/-- The internal ribbons of a clearing: the internal legs of the chain and the root. -/
def stemClearInternal (root : ℕ) (links : List StripLink) : List ℕ := (linkLegs root links).tail.dropLast ++ [root]

/-- **The legs of a nonempty chain**: the root, the internal legs and the end. -/
theorem linkLegs_split (root : ℕ) (links : List StripLink) (ne : links ≠ []) :
    linkLegs root links = root :: ((linkLegs root links).tail.dropLast ++ [linkEnd root links]) := by
  have Ltail : linkLegs root links = root :: (linkLegs root links).tail := linkLegs_eq_cons_tail root links
  have tailNe : (linkLegs root links).tail ≠ [] := by rw [linkLegs_tail_map]; simpa using ne
  have e := linkEnd_getLastD root links
  rw [Ltail, List.getLastD_cons] at e
  obtain ⟨g₀, gs₀, eq⟩ := List.exists_cons_of_ne_nil tailNe
  conv_lhs => rw [Ltail]
  rw [e, eq, ← cons_eq_dropLast_getLastD g₀ gs₀ root]

/-- A leg of a chain off the internal ribbons of its clearing is its end. -/
theorem stemClearInternal_legs (root : ℕ) (links : List StripLink) (ne : links ≠ []) :
    ∀ x ∈ linkLegs root links, x ∉ stemClearInternal root links → x = linkEnd root links := by
  intro x hx hI
  unfold stemClearInternal at hI
  rw [linkLegs_split root links ne] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) hI
  · rcases List.mem_append.mp hx with hx | hx
    · exact absurd (List.mem_append_left _ hx) hI
    · exact List.mem_singleton.mp hx

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The region of a clearing: the chain of strips and the COPY node. -/
def stemClearRegion (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) : List MacroVertex :=
  linkNodes (T.strip s) root links ++ [copyNode T.L (root :: ts.map (·.1))]

/-- The new nodes of a clearing: the two grouping junctions, the COPY node on the new legs and the moved strips. -/
def stemClearNodes (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ w : ℕ) :
    List MacroVertex :=
  [bundleNode e₀ w B' (chainCross links), unbundleNode e₀ w B (chainPartner links) (chainCross links)] ++
    (copyNode T.L (linkEnd root links :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts)

/-- The new ribbons of a clearing with their word addresses: the two bundled wires at the concatenated word, the new
legs and the middle wires of the moved chain. -/
def stemClearFresh (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) :
    List (ℕ × ℕ) :=
  [(B, m.crossAt (chainCross links)), (B', m.crossAt (chainCross links))] ++
    moveStripFresh (T.bundleChainStep m s root links B B' e₀) root B ts

/-- The fresh ribbons of a stem clearing are named `B`, `B'`, the new names of the chain, and the
    middles of the chain, in this order. -/
theorem stemClearFresh_names (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) : (T.stemClearFresh m s root links ts B B' e₀).map Prod.fst =
      B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts) := by
  simp only [stemClearFresh, List.map_append, moveStripFresh_names]
  rfl

/-- **The clearing is one rewriting of a region** (Section 14): the strip of the bundled wire, written by the
bundling and removed by the move through the COPY node, is no node of the drawing, so the two rewritings are one, of
the chain of strips and the COPY node. -/
theorem clearStep_eq (m : Macro) (wf : m.WellFormed) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (BNew : B ∉ m.ribbonNames) (B'New : B' ∉ m.ribbonNames) (tsOut : chainOut B ts = B') :
    T.clearStep m s root links ts B B' e₀ =
      (m.withCross (chainCross links)).replaceRegion (T.stemClearRegion s root links ts)
        (T.stemClearNodes s root links ts B B' e₀ (m.crossAt (chainCross links))) (stemClearInternal root links)
        (T.stemClearFresh m s root links ts B B' e₀) := by
  have sub : (copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have copyIn : copyNode T.L (root :: ts.map (·.1)) ∈ eraseAll m.2.2 (linkNodes (T.strip s) root links) :=
    mem_eraseAll_of_subperm _ _ _ sub
  have rootIn : root ∈ m.ribbonNames :=
    wf.ports _ (sub.subset List.mem_cons_self) (root, false) (by simp [copyNode])
  have subL : (linkNodes (T.strip s) root links).Subperm m.2.2 := (List.sublist_cons_self _ _).subperm.trans sub
  have strOut : stripNode (T.strip s) root B B' (linkEnd root links) ∉
      eraseAll (eraseAll m.2.2 (linkNodes (T.strip s) root links)) [copyNode T.L (root :: ts.map (·.1))] := fun h =>
    BNew (wf.ports _ ((eraseAll_append_perm _ _ subL).subset
      (List.mem_append_left _ ((eraseAll_sublist' _ _).subset h))) (B, false) (by simp [stripNode]))
  have hB : B ≠ root := fun h => BNew (h ▸ rootIn)
  have hB' : B' ≠ root := fun h => B'New (h ▸ rootIn)
  unfold clearStep bundleChainStep
  rw [tsOut]
  simp only [Macro.replaceRegion, Macro.withCross, Macro.extendWords, stemClearRegion, stemClearNodes,
    stemClearInternal, stemClearFresh, bundleChainStep]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    rw [List.filter_append, List.filter_filter, List.append_assoc]
    congr 1
    · refine List.filter_congr fun r _ => ?_
      by_cases h₁ : r.1 ∈ (linkLegs root links).tail.dropLast <;> by_cases h₂ : r.1 = root <;> simp [h₁, h₂]
    · congr 1
      simp [hB, hB']
  · dsimp only
    rw [eraseAll_append_pair _ _ _ _ copyIn strOut, eraseAll_append, List.append_assoc]
    congr 1
    simp [eraseAll, bundleNode, unbundleNode, stripNode]

/-- **The internal ribbons of a clearing have both ports in its region**: an internal leg of the chain at the two
strips on it, the root at the COPY node and at the first strip. -/
theorem stemClearRegion_count (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (ne : links ≠ []) (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup) :
    ∀ x ∈ stemClearInternal root links, (portList (T.stemClearRegion s root links ts)).count x = 2 := by
  have Lfull := linkLegs_split root links ne
  set L := linkLegs root links with hL
  set I := L.tail.dropLast with hI
  set ℓ := linkEnd root links with hℓ
  have dropEq : L.dropLast = root :: I := by
    rw [Lfull, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat]
  have tailEq : L.tail = I ++ [ℓ] := by rw [Lfull]; rfl
  obtain ⟨ndO, ndLY, disjO⟩ := List.nodup_append.mp nd
  obtain ⟨ndL, ndY, disjLY⟩ := List.nodup_append.mp ndLY
  have ndL' : (root :: (I ++ [ℓ])).Nodup := Lfull ▸ ndL
  obtain ⟨rootNot, ndIℓ⟩ := List.nodup_cons.mp ndL'
  have ndI : I.Nodup := (List.nodup_append.mp ndIℓ).1
  have rI : root ∉ I := fun h => rootNot (List.mem_append_left _ h)
  have rℓ : root ≠ ℓ := fun h => rootNot (List.mem_append_right _ (List.mem_singleton.mpr h))
  have ndRI : (root :: I).Nodup := List.nodup_cons.mpr ⟨rI, ndI⟩
  have rootL : root ∈ L := by rw [Lfull]; exact List.mem_cons_self
  have ndRO : (root :: ts.map (·.1)).Nodup :=
    List.nodup_cons.mpr ⟨fun h => disjO root h root (List.mem_append_left _ rootL) rfl, ndO⟩
  have perm := List.perm_iff_count.mp (linkNodes_portList (T.strip s) root links)
  have total : ∀ x, (portList (T.stemClearRegion s root links ts)).count x =
      (root :: I).count x + (I ++ [ℓ]).count x + (chainYs links).count x + (root :: ts.map (·.1)).count x := by
    intro x
    have hP : portList (T.stemClearRegion s root links ts) =
        portList (linkNodes (T.strip s) root links) ++ (root :: ts.map (·.1)) := by
      rw [stemClearRegion, portList_append, portList_cons, ports_copyNode, portList_nil, List.append_nil]
    rw [hP, List.count_append, perm x, ← hL, dropEq, tailEq]
    simp only [List.count_append, chainYs]
    omega
  intro x hx
  have xL : x ∈ L := by
    rcases List.mem_append.mp hx with h | h
    · rw [Lfull]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
    · rw [List.mem_singleton.mp h]; exact rootL
  have xY : x ∉ chainYs links := fun h => disjLY x xL x h rfl
  rw [total x, ndRI.count, ndIℓ.count, ndY.count, ndRO.count]
  rcases List.mem_append.mp hx with h | h
  · have h' : x ∈ I := h
    have xr : x ≠ root := fun e => rI (e ▸ h')
    have xO : x ∉ ts.map (·.1) := fun h'' => disjO x h'' x (List.mem_append_left _ xL) rfl
    simp [h', xr, xY, xO]
  · obtain rfl := List.mem_singleton.mp h
    simp [rI, rℓ, xY]

/-- **Every port of the region of a clearing off its internal ribbons is a port of a new node**, with its flag: the
outer `Y` ribbon of a link at the bundling junction, the inner one at the unbundling junction, the last leg at the new
COPY node, an old leg of the COPY node at its moved strip. -/
theorem stemClearRegion_ports (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ w : ℕ)
    (ne : links ≠ []) (ndOuter : (links.map linkOuter).Nodup) :
    ∀ v ∈ T.stemClearRegion s root links ts, ∀ q ∈ v.2, q.1 ∉ stemClearInternal root links →
      ∃ v' ∈ T.stemClearNodes s root links ts B B' e₀ w, q ∈ v'.2 := by
  have nB : bundleNode e₀ w B' (chainCross links) ∈ T.stemClearNodes s root links ts B B' e₀ w := by
    simp [stemClearNodes]
  have nU : unbundleNode e₀ w B (chainPartner links) (chainCross links) ∈
      T.stemClearNodes s root links ts B B' e₀ w := by
    simp [stemClearNodes]
  have nC : copyNode T.L (linkEnd root links :: ts.map (·.2.1)) ∈ T.stemClearNodes s root links ts B B' e₀ w := by
    simp [stemClearNodes]
  have nS : ∀ v ∈ stripChain (T.strip s) B ts, v ∈ T.stemClearNodes s root links ts B B' e₀ w := fun v hv => by
    simp only [stemClearNodes, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hv)
  have inB : ∀ p ∈ chainCross links, (p.1, !p.2) ∈ (bundleNode e₀ w B' (chainCross links)).2 := fun p hp =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩)
  have inU : ∀ p ∈ chainCross links, (chainPartner links p.1, p.2) ∈
      (unbundleNode e₀ w B (chainPartner links) (chainCross links)).2 := fun p hp =>
    List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have legC : ∀ x ∈ linkLegs root links, x ∉ stemClearInternal root links →
      ∃ v' ∈ T.stemClearNodes s root links ts B B' e₀ w, (x, false) ∈ v'.2 := fun x hx hI => by
    rw [stemClearInternal_legs root links ne x hx hI]
    exact ⟨_, nC, by simp [copyNode]⟩
  intro v hv q hq hqI
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨⟨y₁, y₂, nx, fr⟩, hl, legIn, legOut, hIn, hOut, rfl⟩ := mem_linkNodes (T.strip s) root links v hv
    have cross : (linkOuter (y₁, y₂, nx, fr), !fr) ∈ chainCross links :=
      List.mem_map_of_mem (f := fun l => (linkOuter l, !l.2.2.2)) hl
    have partner := chainPartner_outer links ndOuter _ hl
    simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact legC legIn hIn hqI
    · cases fr
      · exact ⟨_, nB, by simpa [linkOuter] using inB _ cross⟩
      · have cross' : (y₂, false) ∈ chainCross links := by simpa [linkOuter] using cross
        have partner' : chainPartner links y₂ = y₁ := by simpa [linkOuter, linkInner] using partner
        exact ⟨_, nU, by rw [← partner']; exact inU _ cross'⟩
    · exact legC legOut hOut hqI
    · cases fr
      · have cross' : (y₁, true) ∈ chainCross links := by simpa [linkOuter] using cross
        have partner' : chainPartner links y₁ = y₂ := by simpa [linkOuter, linkInner] using partner
        exact ⟨_, nU, by rw [← partner']; exact inU _ cross'⟩
      · exact ⟨_, nB, by simpa [linkOuter] using inB _ cross⟩
  · rw [List.mem_singleton] at hv
    subst hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hqI (by unfold stemClearInternal; simp)).elim
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v', hv', hq'⟩ := stripChain_legIn (T.strip s) B ts t ht
      exact ⟨v', nS v' hv', hq'⟩

/-- **The clearing is a step in region form** (Section 14): the chain of strips and the COPY node
replaced, the internal legs and the root removed, the bundled wires, the new legs and the middle wires new, with the
events of the clearing. -/
theorem clearStep_regionStep (st : MacroState) (s : Bool) (root : ℕ) (links : List StripLink)
    (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (tmp : ℕ → ℕ) (X : List MacroVertex) (wf : st.1.WellFormed)
    (ne : links ≠ [])
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links) ++ X))
    (nd : (ts.map (·.1) ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) root links)
    (wOthers : ∀ o ∈ ts.map (·.1), macroWord st.1 o = [(T.L.strand s,false)])
    (BNew : B ∉ st.1.ribbonNames) (B'New : B' ∉ st.1.ribbonNames) (BB' : B ≠ B')
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ l ∈ links, T.MatesOn (macroWord st.1 l.1)) (tsne : ts ≠ []) (tsOut : chainOut B ts = B')
    (tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ st.1.ribbonNames ∧ x ≠ B ∧ x ≠ B')
    (ndts : (ts.map (·.2.1) ++ chainMiddles ts).Nodup)
    (inj : Function.Injective tmp) (tmpNew : ∀ j, tmp j ∉ st.1.ribbonNames)
    (tmpNe : ∀ j, tmp j ≠ B ∧ tmp j ≠ B' ∧ tmp j ∉ ts.map (·.2.1) ++ chainMiddles ts)
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')) :
    RegionStep st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B'))
      (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B')
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀) := by
  set E := clearEvents (fun e => (macroWord st.1 e).length) tmp links ts B B' with hE
  have deq := T.clearStep_eq st.1 wf s root links ts B B' e₀ X hn BNew B'New tsOut
  obtain ⟨-, wf', -⟩ := T.clearStep_spec st.1 wf s root (ts.map (·.1)) links ne X hn nd cw wOthers B B' e₀ BNew
    B'New BB' empty helen mates ts tsne rfl tsOut tsFresh ndts
  have sub : (copyNode T.L (root :: ts.map (·.1)) :: linkNodes (T.strip s) root links).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have subR : (T.stemClearRegion s root links ts).Subperm st.1.2.2 :=
    (List.perm_append_singleton _ _).subperm.trans sub
  have names := T.stemClearFresh_names st.1 s root links ts B B' e₀
  have names' : ∀ x ∈ (st.afterMove (T.clearStep st.1 s root links ts B B' e₀) E).1.ribbonNames,
      x ∈ st.1.ribbonNames ∨ x ∈ B :: B' :: (ts.map (·.2.1) ++ chainMiddles ts) := fun x hx => by
    have hx' : x ∈ ((st.1.withCross (chainCross links)).replaceRegion (T.stemClearRegion s root links ts)
        (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
        (T.stemClearFresh st.1 s root links ts B B' e₀)).2.1.map Prod.fst := by
      rw [← deq]; exact hx
    rcases (mem_names_replaceRegion _ _ _ _ _ _).mp hx' with ⟨h₁, -⟩ | h₁
    · exact Or.inl h₁
    · rw [names] at h₁; exact Or.inr h₁
  have ndC := (List.nodup_append.mp nd).2.1
  have outerNd : (links.map linkOuter).Nodup :=
    (List.nodup_append.mp ((chainYs_outer_inner links).nodup_iff.mp (List.nodup_append.mp ndC).2.1)).1
  have ndm : (chainMiddles ts).Nodup := (List.nodup_append.mp ndts).2.1
  have ndOut : (B :: (chainMiddles ts ++ [B'])).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_append.mpr ⟨ndm, List.nodup_singleton _,
      fun a ha b hb e => ?_⟩⟩
    · rcases List.mem_append.mp h with h | h
      · exact (tsFresh B (List.mem_append_right _ h)).2.1 rfl
      · exact BB' (List.mem_singleton.mp h)
    · rw [List.mem_singleton.mp hb] at e
      exact (tsFresh a (List.mem_append_right _ ha)).2.2 e
  have h : RegionStep st (st.afterMove (T.clearStep st.1 s root links ts B B' e₀) E) E
      (crossNodes st.1.address st.1.1.length (chainCross links)) (T.stemClearRegion s root links ts)
      (T.stemClearNodes s root links ts B B' e₀ (st.1.crossAt (chainCross links))) (stemClearInternal root links)
      (T.stemClearFresh st.1 s root links ts B B' e₀) := {
    drawing := deq
    strands := rfl
    wiring := rfl
    record := rec
    once := writesOnce_of_outNames (clearEvents_outNames_nodup _ tmp links ts B B' inj
      (fun j => ⟨(tmpNe j).1, fun hj => by
        rcases List.mem_append.mp hj with hj | hj
        · exact (tmpNe j).2.2 (List.mem_append_right _ hj)
        · exact (tmpNe j).2.1 (List.mem_singleton.mp hj)⟩) ndOut)
    wf := wf
    wf' := wf'
    nodes := fun v hv => subR.subset hv
    outside := fun v hvs hvR q hq hqI =>
      eraseAll_away st.1 wf _ subR q.1 (T.stemClearRegion_count s root links ts ne nd q.1 hqI) v
        (mem_eraseAll_keep _ _ hvs hvR) (List.mem_map_of_mem hq)
    outputs := fun ev hev iv hiv hin => by
      rw [names]
      rcases clearEvents_outputs _ _ _ _ _ _ ev hev iv hiv with h₁ | ⟨j, h₁⟩
      · rcases List.mem_cons.mp h₁ with h₁ | h₁
        · rw [h₁]; exact List.mem_cons_self
        · rcases List.mem_append.mp h₁ with h₁ | h₁
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h₁))
          · rw [List.mem_singleton.mp h₁]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · exfalso
        rw [h₁] at hin
        rcases names' _ hin with h₂ | h₂
        · exact tmpNew j h₂
        · rcases List.mem_cons.mp h₂ with h₂ | h₂
          · exact (tmpNe j).1 h₂
          · rcases List.mem_cons.mp h₂ with h₂ | h₂
            · exact (tmpNe j).2.1 h₂
            · exact (tmpNe j).2.2 h₂
    inputs := fun ev hev iv hiv => by
      have hiv' : iv ∈ ev.2 := WiringEvent.mem_of_mem_inputs hiv
      rcases List.mem_append.mp hev with hev | hev
      · rcases bundleEvents_names _ tmp B _ ev hev iv hiv' with h₁ | ⟨p, hp, h₁⟩ | ⟨j, h₁⟩
        · exact Or.inr (Or.inr (h₁ ▸ BNew))
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
          obtain ⟨legIn, legOut, hmem⟩ := linkNodes_of_link (T.strip s) root links l hl
          refine Or.inr (Or.inl ⟨_, List.mem_append_left _ hmem, ?_⟩)
          rcases linkOuter_mem l with h₂ | h₂
          · exact ⟨(l.1, false), by simp [stripNode], by rw [h₁, h₂]⟩
          · exact ⟨(l.2.1, true), by simp [stripNode], by rw [h₁, h₂]⟩
        · exact Or.inr (Or.inr (h₁ ▸ tmpNew j))
      · simp only [contEvents, List.mem_map] at hev
        obtain ⟨w, -, rfl⟩ := hev
        simp only [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
        simp at hiv
        rw [hiv]
        exact Or.inr (Or.inr BNew)
    ports := T.stemClearRegion_ports s root links ts B B' e₀ _ ne outerNd
    new := fun r hr => by
      left
      have hr' : r.1 ∈ (T.stemClearFresh st.1 s root links ts B B' e₀).map Prod.fst := List.mem_map_of_mem hr
      rw [names] at hr'
      rcases List.mem_cons.mp hr' with h₁ | h₁
      · rw [h₁]; exact BNew
      · rcases List.mem_cons.mp h₁ with h₁ | h₁
        · rw [h₁]; exact B'New
        · exact (tsFresh _ h₁).1 }
  exact h

end ReplayTable

end SymPlGH.Record.Direct
