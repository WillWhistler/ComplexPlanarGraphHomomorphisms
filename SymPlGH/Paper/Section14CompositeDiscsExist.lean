module

public import SymPlGH.Paper.Section14CompositeSourcesNodes
public import SymPlGH.Paper.Section14RecordPlusCovered
public import SymPlGH.Paper.Section14RecordExprsTgtShape

/-!
# The nodes that carry discs (Section 14.10, Lemma 14.43, the proof)

Every node of the expressions of a covered well-typed record that is not loose has a disc, and every node with a disc
has discs and legs to put into a construction (C1), once the maps applied to nodes, the composites and the maps of
rotations have theirs (`nodeDisc_of_not_critical`):

* a local tensor looks up a coupon of the catalogue, which a covered record has; the disc of a detached tree looks up
  the inclusion of its wire, the two equality tensors of its loop, the equality tensors of its branches and its listed
  readouts, all of which a covered tree has (`detTree_isSome`, `detachedDisc_isSome`);
* the cuts of a placed cup, a rotation and a closing fall between items, since the node has its items;
* a juxtaposition, a tensor product, a placed cup, a closing and a fixed scalar of nodes that are not loose have the
  discs of those nodes; a rotation acts on a content, whose source is empty, and a loose node has a nonempty source
  (`Record.Loose.src_ne_nil`).

The node is checked in the record where its parts are read (`Record.NodeDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-! ## Lookups in the catalogue -/

theorem occAt_isSome (i j : ℕ) {k : Option (Fin P.R.signature.coupons)} (hk : k.isSome) (u v : Word) :
    (Cat.occAt ws leg i j k u v).isSome := by
  obtain ⟨kk, rfl⟩ := Option.isSome_iff_exists.mp hk
  rfl

theorem occSelAt_isSome (i j : ℕ) {k : Option (Fin P.R.signature.coupons)} (hk : k.isSome) (u v : Word) :
    (Cat.occSelAt ws leg i j k u v).isSome :=
  occAt_isSome Cat ws leg i j hk u v

/-- **A covered readout leaf has its disc**, whatever cuts are requested. -/
theorem detRead_isSome (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ), Cat.ReadoutCovered ws s k d p → (detRead Cat ws leg i s k d p j G).isSome
  | 0, p, j, G, h => by
      rw [PlusCatalogue.readoutCovered_zero] at h
      simp only [detRead, Option.isSome_map]
      exact occSelAt_isSome Cat ws leg i j h.1 _ _
  | d + 1, p, j, G, h => by
      rw [PlusCatalogue.readoutCovered_succ] at h
      obtain ⟨x, z, hs, -, -, hc⟩ := h
      have ih := detRead_isSome i s k d z j
        (innerGaps (oflat Cat ws x true).length G) hc
      simp only [detRead, hs, Option.bind_some, Option.isSome_map]
      exact ih

mutual
/-- **A covered tree has its disc**, whatever cuts are requested. -/
theorem detTree_isSome (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ), Cat.TreeCovered ws s t → (detTree Cat ws leg i s t j G).isSome
  | .equality cs, j, G, h => by
      simp only [detTree]
      exact detForest_isSome i s cs j G (by simpa [PlusCatalogue.TreeCovered] using h)
  | .crossing _ p inv c, j, G, h => by
      simp only [PlusCatalogue.TreeCovered] at h
      simp only [detTree, Option.isSome_map]
      exact detTree_isSome i s c j _ h.2
  | .readout _ k p d, j, G, h => by
      simp only [PlusCatalogue.TreeCovered] at h
      simp only [detTree, Option.isSome_map]
      exact detRead_isSome Cat ws leg i s k d p j G h.2
  | .corner _, _, _, h => by simp [PlusCatalogue.TreeCovered] at h

/-- **A covered forest has its disc**, whatever cuts are requested. -/
theorem detForest_isSome (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ), Cat.ForestCovered ws s cs → (detForest Cat ws leg i s cs j G).isSome
  | .nil, _, _, h => by simp [PlusCatalogue.ForestCovered] at h
  | .cons t .nil, j, G, h => by
      simp only [detForest]
      exact detTree_isSome i s t j G (by simpa [PlusCatalogue.ForestCovered] using h)
  | .cons t (.cons t' rest), j, G, h => by
      simp only [PlusCatalogue.ForestCovered] at h
      obtain ⟨hd, ht, hr⟩ := h
      obtain ⟨dup, hdup⟩ := Option.isSome_iff_exists.mp
        (occAt_isSome Cat ws leg i j hd [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false])
      obtain ⟨tj, htj⟩ := Option.isSome_iff_exists.mp
        (detTree_isSome i s t (j + 1) (innerGaps (dualItemsLen Cat ws (RForest.cons t' rest).items) G) ht)
      have hf := detForest_isSome i s (.cons t' rest) tj.2 G hr
      simp only [detForest] at hdup htj ⊢
      rw [hdup, Option.bind_some, htj, Option.bind_some, Option.isSome_map]
      exact hf
end

/-- **A covered detached tree has its disc.** -/
theorem detachedDisc_isSome (i : ℕ) {m : Letter} {t : RTree} (G : List ℕ) (hi : (Cat.inclusion (Cat.side m) m).isSome)
    (h1 : (Cat.eqOne (Cat.side m)).isSome) (h2 : (Cat.eqTwo (Cat.side m)).isSome)
    (ht : Cat.TreeCovered ws (Cat.side m) t) : (detachedDisc Cat ws leg i m t G).isSome := by
  obtain ⟨incl, hincl⟩ := Option.isSome_iff_exists.mp (occAt_isSome Cat ws leg i 0 hi (Cat.wl m)
    [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
  obtain ⟨one, hone⟩ := Option.isSome_iff_exists.mp (occAt_isSome Cat ws leg i 1 h1 [] [Cat.colourLetter (Cat.side m) false])
  obtain ⟨dt, hdt⟩ := Option.isSome_iff_exists.mp (detTree_isSome Cat ws leg i (Cat.side m) t 2 G ht)
  obtain ⟨two, htwo⟩ := Option.isSome_iff_exists.mp (occAt_isSome Cat ws leg i dt.2 h2
    [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])
  simp only [detachedDisc]
  rw [hincl, Option.bind_some, hone, Option.bind_some, hdt, Option.bind_some, htwo]
  rfl

/-! ## Loose nodes have a source -/

variable {K : RecordKit}

/-- **A loose node has a nonempty source**, in a record without bent nodes: an identity and a transport start with an
item, and the other loose nodes keep the source of a loose node or put one beside it. -/
theorem Record.Loose.src_ne_nil {R : Record} (hnb : ∀ a k, ENode.bend a k ∉ R.exprs) {j : ℕ} (hl : Record.Loose R j) :
    ∀ S T, R.exprLegs K j = some (S, T) → S ≠ [] := by
  induction hl with
  | @transport j p w inv e =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      rw [← hL.1]
      unfold kitItems
      split <;> simp
  | @ident j p e =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
      rw [← hL.1]; simp
  | @left j a b e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, y, -, hxy⟩ := hL
      have := ih x.1 x.2 (env_some hx)
      rw [← (Prod.mk.inj hxy).1]; simp [this]
  | @right j a b e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, -, y, hy, hxy⟩ := hL
      have := ih y.1 y.2 (env_some hy)
      rw [← (Prod.mk.inj hxy).1]; simp [this]
  | @juxtLeft j a b e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, y, -, hxy⟩ := hL
      have := ih x.1 x.2 (env_some hx)
      rw [← (Prod.mk.inj hxy).1]; simp [this]
  | @juxtRight j a b e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, -, y, hy, hxy⟩ := hL
      have := ih y.1 y.2 (env_some hy)
      rw [← (Prod.mk.inj hxy).1]; simp [this]
  | @placeCup j p a i e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, c, -, hxc⟩ := hL
      rw [← (Prod.mk.inj hxc).1]
      exact ih x.1 x.2 (env_some hx)
  | @close j a i p e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs, Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, c, -, d, -, hxd⟩ := hL
      split_ifs at hxd
      rw [← (Prod.mk.inj (Option.some.inj hxd)).1]
      exact ih x.1 x.2 (env_some hx)
  | @scalar j c a e _ ih =>
      intro S T hL
      rw [legs_at e] at hL
      simp only [ENode.legs] at hL
      exact ih S T (env_some hL)
  | @bend j a k e _ _ =>
      exact absurd (List.mem_of_getElem? e) (hnb a k)

/-- **A node with the empty source is not loose**: the contents and the nodes of the stored forms. -/
theorem Record.not_loose_of_src_nil {R : Record} (hnb : ∀ a k, ENode.bend a k ∉ R.exprs) {j : ℕ} {T : List Item}
    (h : R.exprLegs K j = some ([], T)) : ¬ Record.Loose R j :=
  fun hl => hl.src_ne_nil hnb [] T h rfl

/-! ## The nodes checked -/

/-- **A node is checked in `R`**: if it is not loose it has a disc, and if it has a disc it has discs and legs to put
into a construction (C1). -/
def Record.NodeDisc (K : RecordKit) (R : Record) (j : ℕ) : Prop :=
  (¬ Record.Loose R j → (Record.partsAt Cat leg K R j).disc.isSome) ∧
    ((Record.partsAt Cat leg K R j).disc.isSome → (Record.partsAt Cat leg K R j).body.isSome)

/-- **The critical nodes for the discs**: a map applied to a node, a composite of two maps and the map of a rotation,
which the moves check themselves. -/
def ENode.DiscCritical : ENode → Prop
  | .apply _ _ => True
  | .mcomp _ _ => True
  | .rotMap _ _ _ _ => True
  | _ => False

variable {Cat leg}

theorem partsAt_at {R : Record} {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e) :
    Record.partsAt Cat leg K R j = nodeParts Cat R.program leg K (R.exprLegs K) (Record.gapPlan Cat K R)
      (fun i => if i < j then Record.partsAt Cat leg K R i else ⟨none, none, none⟩) j e := by
  rw [partsAt_eq Cat leg K R j (lt_of_getElem?_some he), getElem_of_getElem?_some he]

/-- The node of the expressions at an address of the record, as an element. -/
theorem exprs_mem_of {R : Record} {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e) : e ∈ R.exprs :=
  List.mem_of_getElem? he

/-- **A node that is not critical is checked** when the earlier nodes are, in a covered well-typed record without
bent nodes. -/
theorem nodeDisc_of_not_critical {R : Record} (hT : R.WellTyped K) (hcov : R.Covered Cat K)
    (hnb : ∀ a k, ENode.bend a k ∉ R.exprs) {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e)
    (hc : ¬ ENode.DiscCritical e) (hlt : ∀ i, i < j → Record.NodeDisc Cat leg K R i) :
    Record.NodeDisc Cat leg K R j := by
  have hj := lt_of_getElem?_some he
  obtain ⟨S, T, hL, -, -, -⟩ := hT j hj
  have hL' := hL
  rw [legs_at he] at hL'
  have hpa := partsAt_at (Cat := Cat) (leg := leg) (K := K) he
  have hcv : Cat.NodeCovered R.program K e := hcov e (exprs_mem_of he)
  unfold Record.NodeDisc
  cases e with
  | fixed t s g =>
      simp only [PlusCatalogue.NodeCovered] at hcv
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (occSelAt_isSome Cat R.program leg j 0 hcv
        (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g)))
      simp only [nodeParts, hx] at hpa
      rw [hpa]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | fixedMap t s g =>
      simp only [PlusCatalogue.NodeCovered] at hcv
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (occSelAt_isSome Cat R.program leg j 0 hcv
        (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g)))
      simp only [nodeParts, hx] at hpa
      rw [hpa]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cup p =>
      simp only [nodeParts] at hpa
      rw [hpa]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | juxt a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL'
      obtain ⟨x, hx, y, hy, -⟩ := hL'
      have ha : a < j := (envSome' hx).1
      have hb : b < j := (envSome' hy).1
      simp only [nodeParts, if_pos ha, if_pos hb] at hpa
      rw [hpa]
      refine ⟨fun hn => ?_, fun hd => ?_⟩
      · have da := (hlt a ha).1 fun hl => hn (.juxtLeft he hl)
        have db := (hlt b hb).1 fun hl => hn (.juxtRight he hl)
        obtain ⟨Da, hDa⟩ := Option.isSome_iff_exists.mp da
        obtain ⟨Db, hDb⟩ := Option.isSome_iff_exists.mp db
        simp [hDa, hDb]
      · simp only [Option.isSome_bind, Option.isSome_map, Option.any_eq_true] at hd
        obtain ⟨Da, hDa, hDb⟩ := hd
        obtain ⟨Ba, hBa⟩ := Option.isSome_iff_exists.mp ((hlt a ha).2 (by rw [hDa]; rfl))
        obtain ⟨Bb, hBb⟩ := Option.isSome_iff_exists.mp ((hlt b hb).2 hDb)
        simp [hBa, hBb]
  | mtensor a b =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL'
      obtain ⟨x, hx, y, hy, -⟩ := hL'
      have ha : a < j := (envSome' hx).1
      have hb : b < j := (envSome' hy).1
      simp only [nodeParts, if_pos ha, if_pos hb] at hpa
      rw [hpa]
      refine ⟨fun hn => ?_, fun hd => ?_⟩
      · have da := (hlt a ha).1 fun hl => hn (.left he hl)
        have db := (hlt b hb).1 fun hl => hn (.right he hl)
        obtain ⟨Da, hDa⟩ := Option.isSome_iff_exists.mp da
        obtain ⟨Db, hDb⟩ := Option.isSome_iff_exists.mp db
        simp [hDa, hDb]
      · simp only [Option.isSome_bind, Option.isSome_map, Option.any_eq_true] at hd
        obtain ⟨Da, hDa, hDb⟩ := hd
        obtain ⟨Ba, hBa⟩ := Option.isSome_iff_exists.mp ((hlt a ha).2 (by rw [hDa]; rfl))
        obtain ⟨Bb, hBb⟩ := Option.isSome_iff_exists.mp ((hlt b hb).2 hDb)
        simp [hBa, hBb]
  | placeCup p a n =>
      simp only [ENode.legs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL'
      obtain ⟨x, hx, c, hc', -⟩ := hL'
      obtain ⟨ha, hxa⟩ := envSome' hx
      simp only [nodeParts, if_pos ha, hxa, Option.bind_some, hc'] at hpa
      rw [hpa]
      refine ⟨fun hn => ?_, fun hd => ?_⟩
      · have da := (hlt a ha).1 fun hl => hn (.placeCup he hl)
        simpa using da
      · simpa using hd
  | rotate a k =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at hL'
      obtain ⟨x, hx, hx'⟩ := hL'
      obtain ⟨ha, hxa⟩ := envSome' hx
      split_ifs at hx' with h0
      simp only [Option.map_eq_some_iff] at hx'
      obtain ⟨c, hc', -⟩ := hx'
      have hnl : ¬ Record.Loose R a := by
        have e0 : x = ([], x.2) := by rw [← h0]
        rw [e0] at hxa
        exact Record.not_loose_of_src_nil hnb hxa
      obtain ⟨Da, hDa⟩ := Option.isSome_iff_exists.mp ((hlt a ha).1 hnl)
      simp only [nodeParts, if_pos ha, hDa, hxa, Option.bind_some, hc'] at hpa
      rw [hpa]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | close a n p =>
      simp only [ENode.legs, Option.bind_eq_some_iff] at hL'
      obtain ⟨x, hx, c, hc', d, hd', hfin⟩ := hL'
      obtain ⟨ha, hxa⟩ := envSome' hx
      refine ⟨fun hn => ?_, fun hd => ?_⟩
      · obtain ⟨Da, hDa⟩ := Option.isSome_iff_exists.mp ((hlt a ha).1 fun hl => hn (.close he hl))
        simp only [nodeParts, if_pos ha, hDa, hxa, Option.bind_some, hc', hd', Option.map_some] at hpa
        rw [hpa]; rfl
      · rw [hpa] at hd ⊢
        simp only [nodeParts] at hd ⊢
        split at hd
        · rfl
        · simp at hd
  | apply m a => exact absurd trivial hc
  | scalar c a =>
      simp only [ENode.legs] at hL'
      obtain ⟨ha, -⟩ := envSome' hL'
      simp only [nodeParts, if_pos ha] at hpa
      rw [hpa]
      exact ⟨fun hn => (hlt a ha).1 fun hl => hn (.scalar he hl), (hlt a ha).2⟩
  | transport p w inv =>
      refine ⟨fun hn => absurd (.transport he) hn, fun hd => ?_⟩
      rw [hpa] at hd; simp [nodeParts] at hd
  | detached t w =>
      simp only [PlusCatalogue.NodeCovered] at hcv
      obtain ⟨mm, hm, hi, h1, h2, ht⟩ := hcv
      obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp
        (detachedDisc_isSome Cat R.program leg j (Record.gapPlan Cat K R) hi h1 h2 ht)
      simp only [nodeParts, hm, hΔ] at hpa
      rw [hpa]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | mcomp a b => exact absurd trivial hc
  | bend a k => exact absurd (exprs_mem_of he) (hnb a k)
  | ident p =>
      refine ⟨fun hn => absurd (.ident he) hn, fun hd => ?_⟩
      rw [hpa] at hd; simp [nodeParts] at hd
  | rotMap tR tL m k => exact absurd trivial hc

end SymPlGH.Paper.Section14Composite
