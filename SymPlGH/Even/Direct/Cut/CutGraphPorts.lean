module

public import SymPlGH.Even.Direct.Cut.CutGraph

/-!
# The ports and the exposed ends of the cut graph

Lemma 14.23 (the strings are stored by reference: an owner recipe has empty source and
target equal to the concatenation of its ordered port words; the two ends of each ribbon are oppositely oriented;
the closed planar network has every ribbon at exactly two ports).

At a state whose ports are distinct and whose ribbons have both ends at ports (`PortFacts`):

* the owner of an address of an owner recipe is that owner (`ownerOf_vertex`), when the owners read distinct addresses;
* the port of a ribbon end is found at its unique place (`portVertex_eq`), and the other end of the ribbon of a port
  is at a port (`exists_portVertex_dual`);
* the places of the target of an owner are cut into the words of its ports (`portOffset`), the exposed end at a port
  position is the target end there (`exposedEnd_owner`), and conversely the port position of a target end is found
  (`recPort_tgt`, `recPort_spec`);
* across a ribbon the partner of a port position is the exposed end at the reflected position of the other end
  (`crossPartner_eq`), the reflection being an involution.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record (RecordDatum)
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The nodes and their ports -/

section Nodes

variable (p : MacroState)

/-- The vertex at an index in range is the node there. -/
theorem vertexAt_eq {v : ℕ} (hv : v < p.1.2.2.length) : vertexAt p v = p.1.2.2[v] := by
  simp only [vertexAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]

/-- The vertex at an index in range is a node of the state. -/
theorem vertexAt_mem {v : ℕ} (hv : v < p.1.2.2.length) : vertexAt p v ∈ p.1.2.2 := by
  rw [vertexAt_eq p hv]
  exact List.getElem_mem hv

/-- The port at an index in range is the port there. -/
theorem portOf_eq {v k : ℕ} (hk : k < (vertexAt p v).2.length) : portOf p v k = (vertexAt p v).2[k] := by
  simp only [portOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- The port at an index in range is a port of the vertex. -/
theorem portOf_mem {v k : ℕ} (hk : k < (vertexAt p v).2.length) : portOf p v k ∈ (vertexAt p v).2 := by
  rw [portOf_eq p hk]
  exact List.getElem_mem hk

/-- The two ends of a ribbon have words of one length. -/
theorem portLen_dual (q : ℕ × Bool) : portLen p (q.1, !q.2) = portLen p q := rfl

/-- A place of a node exists for every node of the state. -/
theorem exists_index_of_mem {v : MacroVertex} (hv : v ∈ p.1.2.2) : ∃ i, i < p.1.2.2.length ∧ vertexAt p i = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨i, hi, vertexAt_eq p hi⟩

/-- A place of a port exists for every port of a node. -/
theorem exists_port_index {v : ℕ} {q : ℕ × Bool} (hq : q ∈ (vertexAt p v).2) :
    ∃ k, k < (vertexAt p v).2.length ∧ portOf p v k = q := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  exact ⟨k, hk, portOf_eq p hk⟩

end Nodes

/-! ## The facts of the drawing -/

/-- **The facts of the drawing the cut graph reads** (Lemma 14.23): the ports of the nodes are distinct, the other
end of the ribbon of every port is a port, the owners read distinct addresses, the target of every owner recipe has
the length of the words of its ports, and its tables continue every letter at most once. -/
structure PortFacts (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) : Prop where
  ports : (p.1.2.2.flatMap Prod.snd).Nodup
  dual : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, (q.1, !q.2) ∈ p.1.2.2.flatMap Prod.snd
  addrs : (recipeAddrsOf p.1.2.2).Nodup
  tgt : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → (Expr.tgtEnds p.1.1 r).length = (v.2.map (portLen p)).sum
  once : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc

section Facts

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- **Two owners reading one address are one owner.** -/
theorem eq_of_mem_ownerAddrs (hnd : (recipeAddrsOf p.1.2.2).Nodup) {u v : ℕ} (hu : u < p.1.2.2.length)
    (hv : v < p.1.2.2.length) {w : ℕ} (hwu : w ∈ ownerAddrs p.1.2.2[u]) (hwv : w ∈ ownerAddrs p.1.2.2[v]) : u = v := by
  have hP := (List.nodup_flatMap.mp hnd).2
  rw [List.pairwise_iff_getElem] at hP
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hP u v hu hv h hwu hwv
  · exact hP v u hv hu h hwv hwu

/-- The addresses of an owner recipe are its owner addresses. -/
theorem mem_ownerAddrs_of_inr {v : MacroVertex} {r : Recipe} (hr : v.1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) :
    w ∈ ownerAddrs v := by
  simp only [ownerAddrs, hr]
  exact hw

/-- **The owner of an address of an owner recipe is that owner** (the owners read distinct addresses). -/
theorem ownerOf_vertex (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses) : ownerOf p w = some (v, r) := by
  set f : ℕ → Option (ℕ × Recipe) := fun v =>
    match (vertexAt p v).1 with
    | .inr r => if w ∈ r.addresses then some (v, r) else none
    | .inl _ => none with hf
  have hall : ∀ a ∈ (List.range p.1.2.2.length).filterMap f, a = (v, r) := by
    intro a ha
    obtain ⟨u, hu, hua⟩ := List.mem_filterMap.mp ha
    have hu' := List.mem_range.mp hu
    simp only [hf] at hua
    split at hua
    · rename_i r' hr'
      split_ifs at hua with hw'
      · have e : u = v := by
          refine eq_of_mem_ownerAddrs (w := w) hnd hu' hv ?_ ?_
          · rw [← vertexAt_eq p hu']
            exact mem_ownerAddrs_of_inr hr' hw'
          · rw [← vertexAt_eq p hv]
            exact mem_ownerAddrs_of_inr hr hw
        subst e
        rw [hr] at hr'
        cases hr'
        exact (Option.some.inj hua).symm
    · exact absurd hua (by simp)
  have hmem : (v, r) ∈ (List.range p.1.2.2.length).filterMap f := by
    refine List.mem_filterMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
    simp only [hf, hr, hw, ↓reduceIte]
  unfold ownerOf
  change ((List.range p.1.2.2.length).filterMap f).head? = some (v, r)
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  rw [hl, List.head?_cons, hall a (by rw [hl]; exact List.mem_cons_self)]

/-- An owner found for an address reads it. -/
theorem ownerOf_spec {w : ℕ} {v : ℕ} {r : Recipe} (h : ownerOf p w = some (v, r)) :
    v < p.1.2.2.length ∧ (vertexAt p v).1 = .inr r ∧ w ∈ r.addresses := by
  unfold ownerOf at h
  have hm := List.mem_of_mem_head? h
  obtain ⟨u, hu, hua⟩ := List.mem_filterMap.mp hm
  split at hua
  · rename_i r' hr'
    split_ifs at hua with hw'
    · simp only [Option.some.injEq, Prod.mk.injEq] at hua
      obtain ⟨rfl, rfl⟩ := hua
      exact ⟨List.mem_range.mp hu, hr', hw'⟩
  · exact absurd hua (by simp)

/-- **Two places holding one port are one place** (the ports are distinct). -/
theorem port_place_unique (hP : (p.1.2.2.flatMap Prod.snd).Nodup) {u v k k' : ℕ} (hu : u < p.1.2.2.length)
    (hv : v < p.1.2.2.length) (hk : k < (vertexAt p u).2.length) (hk' : k' < (vertexAt p v).2.length)
    (he : portOf p u k = portOf p v k') : u = v ∧ k = k' := by
  obtain ⟨hrows, hdisj⟩ := List.nodup_flatMap.mp hP
  rw [List.pairwise_iff_getElem] at hdisj
  have hmu : portOf p u k ∈ (p.1.2.2[u]).2 := by rw [← vertexAt_eq p hu]; exact portOf_mem p hk
  have hmv : portOf p u k ∈ (p.1.2.2[v]).2 := by rw [he, ← vertexAt_eq p hv]; exact portOf_mem p hk'
  have huv : u = v := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hdisj u v hu hv h hmu hmv
    · exact hdisj v u hv hu h hmv hmu
  subst huv
  refine ⟨rfl, ?_⟩
  have hnd := hrows _ (vertexAt_mem p hu)
  rw [portOf_eq p hk, portOf_eq p hk'] at he
  exact (hnd.getElem_inj_iff).mp he

/-- **The place of a port** is found at its unique place. -/
theorem portVertex_eq (hP : (p.1.2.2.flatMap Prod.snd).Nodup) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) : portVertex p (portOf p v k) = some (v, k) := by
  set L := (List.range p.1.2.2.length).flatMap fun v' =>
    ((List.range (vertexAt p v').2.length).filter fun k' => decide (portOf p v' k' = portOf p v k)).map
      fun k' => (v', k') with hL
  have hall : ∀ a ∈ L, a = (v, k) := by
    intro a ha
    obtain ⟨u, hu, hua⟩ := List.mem_flatMap.mp ha
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hua
    obtain ⟨hk'r, hk'e⟩ := List.mem_filter.mp hk'
    obtain ⟨e1, e2⟩ := port_place_unique hP (List.mem_range.mp hu) hv (List.mem_range.mp hk'r) hk
      (of_decide_eq_true hk'e)
    rw [e1, e2]
  have hmem : (v, k) ∈ L :=
    List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_map.mpr ⟨k, List.mem_filter.mpr
      ⟨List.mem_range.mpr hk, decide_eq_true rfl⟩, rfl⟩⟩
  unfold portVertex
  rw [← hL]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  rw [hl, List.head?_cons, hall a (by rw [hl]; exact List.mem_cons_self)]

/-- A place found for a port holds it. -/
theorem portVertex_spec {q : ℕ × Bool} {u k : ℕ} (h : portVertex p q = some (u, k)) :
    u < p.1.2.2.length ∧ k < (vertexAt p u).2.length ∧ portOf p u k = q := by
  unfold portVertex at h
  have hm := List.mem_of_mem_head? h
  obtain ⟨u', hu', hua⟩ := List.mem_flatMap.mp hm
  obtain ⟨k', hk', e⟩ := List.mem_map.mp hua
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨hk'r, hk'e⟩ := List.mem_filter.mp hk'
  exact ⟨List.mem_range.mp hu', List.mem_range.mp hk'r, of_decide_eq_true hk'e⟩

/-- **The other end of the ribbon of a port is at a port.** -/
theorem exists_portVertex_dual (hD : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, (q.1, !q.2) ∈ p.1.2.2.flatMap Prod.snd)
    (hP : (p.1.2.2.flatMap Prod.snd).Nodup) {v k : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    ∃ u k', portVertex p ((portOf p v k).1, !(portOf p v k).2) = some (u, k') ∧ u < p.1.2.2.length ∧
      k' < (vertexAt p u).2.length ∧ portOf p u k' = ((portOf p v k).1, !(portOf p v k).2) := by
  have hm := hD _ (vertexAt_mem p hv) _ (portOf_mem p hk)
  obtain ⟨w, hw, hqw⟩ := List.mem_flatMap.mp hm
  obtain ⟨u, hu, rfl⟩ := exists_index_of_mem p hw
  obtain ⟨k', hk', e⟩ := exists_port_index p hqw
  refine ⟨u, k', ?_, hu, hk', e⟩
  rw [← e]
  exact portVertex_eq hP hu hk'

end Facts

/-! ## The places of the target of an owner -/

section Offsets

variable (p : MacroState)

/-- The offset of the next port adds the length of this port. -/
theorem portOffset_succ {v k : ℕ} (hk : k < (vertexAt p v).2.length) :
    portOffset p v (k + 1) = portOffset p v k + portLen p (portOf p v k) := by
  unfold portOffset
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hk, portOf_eq p hk]
  simp

/-- Port offsets are monotone in the index. -/
theorem portOffset_mono {v k k' : ℕ} (h : k ≤ k') : portOffset p v k ≤ portOffset p v k' := by
  unfold portOffset
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

/-- Every port offset is at most the total length of the ports. -/
theorem portOffset_le_sum (v k : ℕ) : portOffset p v k ≤ ((vertexAt p v).2.map (portLen p)).sum := by
  unfold portOffset
  rw [List.map_take]
  conv_rhs => rw [← List.take_append_drop k ((vertexAt p v).2.map (portLen p))]
  rw [List.sum_append]
  omega

/-- A position of a port lies inside the target of its node. -/
theorem portOffset_add_lt_sum {v k i : ℕ} (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    portOffset p v k + i < ((vertexAt p v).2.map (portLen p)).sum := by
  have h1 := portOffset_succ p hk
  have h2 := portOffset_le_sum p v (k + 1)
  omega

/-- **The port of a position of the target** is the only port whose interval of positions holds it. -/
theorem portOffset_unique {v k k' i i' : ℕ} (hk : k < (vertexAt p v).2.length) (hk' : k' < (vertexAt p v).2.length)
    (hi : i < portLen p (portOf p v k)) (hi' : i' < portLen p (portOf p v k'))
    (he : portOffset p v k + i = portOffset p v k' + i') : k = k' ∧ i = i' := by
  have key : ∀ a b j j', a < (vertexAt p v).2.length → b < (vertexAt p v).2.length →
      j < portLen p (portOf p v a) → a < b → portOffset p v a + j < portOffset p v b + j' := by
    intro a b j j' ha hb hj hab
    have h1 := portOffset_succ p ha
    have h2 := portOffset_mono p (v := v) (show a + 1 ≤ b by omega)
    omega
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact absurd he (Nat.ne_of_lt (key k k' i i' hk hk' hi h))
  · subst h
    exact ⟨rfl, by omega⟩
  · exact absurd he.symm (Nat.ne_of_lt (key k' k i' i hk' hk hi' h))

end Offsets

/-! ## The exposed ends and the port positions of the target ends -/

section Exposed

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- At a coupon node the exposed end is the end of the node. -/
theorem exposedEnd_inl {v k i : ℕ} {l : ℕ} (hl : (vertexAt p v).1 = .inl l) : exposedEnd p v k i = .term v k i := by
  simp only [exposedEnd, hl]

/-- **At an owner the exposed end at a port position is the target end there.** -/
theorem exposedEnd_owner (hF : PortFacts listOne tsrc p) {v k i : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    ∃ h : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length,
      exposedEnd p v k i = .own (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1
        (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].2 := by
  have hlen := hF.tgt _ (vertexAt_mem p hv) r hr
  have hlt : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length := by
    rw [hlen]
    exact portOffset_add_lt_sum p hk hi
  refine ⟨hlt, ?_⟩
  simp only [exposedEnd, hr, List.getElem?_eq_getElem hlt]

/-- The recipe of an owner reads distinct addresses. -/
theorem addresses_nodup_of_owner (hF : PortFacts listOne tsrc p) {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) : r.addresses.Nodup := by
  have h := (List.nodup_flatMap.mp hF.addrs).1 _ (vertexAt_mem p hv)
  simpa only [ownerAddrs, hr] using h

/-- **The port position of a target end of an owner** is found at its port. -/
theorem recPort_tgt (hF : PortFacts listOne tsrc p) {v k i : ℕ} (hv : v < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p v).1 = .inr r) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hlt : portOffset p v k + i < (Expr.tgtEnds p.1.1 r).length) :
    recPort p (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1 (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].2 =
      some (v, k, i) := by
  have hnd := addresses_nodup_of_owner hF hv hr
  set e := (Expr.tgtEnds p.1.1 r)[portOffset p v k + i] with he
  have hmem : e ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hlt
  have hidx : (Expr.tgtEnds p.1.1 r).idxOf e = portOffset p v k + i :=
    List.Nodup.idxOf_getElem (Expr.tgtEnds_nodup p.1.1 r hnd) _ hlt
  have hown : ownerOf p e.1.1 = some (v, r) :=
    ownerOf_vertex hF.addrs hv hr (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem))
  have hmem' : (e.1, e.2) ∈ Expr.tgtEnds p.1.1 r := hmem
  unfold recPort
  rw [hown]
  simp only [hmem', ↓reduceIte]
  rw [hidx]
  have hfind : ((List.range (vertexAt p v).2.length).find? fun k' =>
      decide (portOffset p v k' ≤ portOffset p v k + i ∧
        portOffset p v k + i < portOffset p v k' + portLen p (portOf p v k'))) = some k := by
    refine Expr.find?_range_eq hk ⟨Nat.le_add_right _ _, by omega⟩ ?_
    intro k' hk' ⟨h1, h2⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have hd' : d < portLen p (portOf p v k') := by omega
    exact ((portOffset_unique p hk' hk hd' hi (by omega)).1)
  rw [hfind]
  simp

/-- **A port position found for an end** is the position of a target end of its owner at a port of that owner. -/
theorem recPort_spec {x : ℕ × ℕ} {b : Bool} {v k i : ℕ} (h : recPort p x b = some (v, k, i)) :
    ∃ r, ownerOf p x.1 = some (v, r) ∧ k < (vertexAt p v).2.length ∧ i < portLen p (portOf p v k) ∧
      (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]? = some (x, b) := by
  unfold recPort at h
  split at h
  · rename_i v' r hown
    split_ifs at h with hmem
    · obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hk'r := List.mem_range.mp (List.mem_of_find?_eq_some hk')
      have hP := List.find?_some hk'
      simp only [decide_eq_true_eq] at hP
      refine ⟨r, hown, hk'r, by omega, ?_⟩
      rw [show portOffset p v' k' + ((Expr.tgtEnds p.1.1 r).idxOf (x, b) - portOffset p v' k') =
        (Expr.tgtEnds p.1.1 r).idxOf (x, b) by omega]
      exact List.getElem?_idxOf hmem
  · exact absurd h (by simp)

end Exposed

/-! ## Across a ribbon -/

section Cross

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) {listOne : ℕ
    → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- **The letter of the ribbon at a position of one end, seen from the other end**, is the reflected position. -/
theorem ribbonPos_dual (q : ℕ × Bool) (i : ℕ) : ribbonPos p (q.1, !q.2) (ribbonPos p q i) = portLen p q - 1 - i := by
  obtain ⟨e, b⟩ := q
  cases b <;> simp [ribbonPos, portLen]

/-- **The partner across a ribbon** of a position of a port: none at a read position; else the exposed end at the
reflected position of the other end of the ribbon. -/
theorem crossPartner_eq (hF : PortFacts listOne tsrc p) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (i : ℕ) :
    ∃ u k', portVertex p ((portOf p v k).1, !(portOf p v k).2) = some (u, k') ∧ u < p.1.2.2.length ∧
      k' < (vertexAt p u).2.length ∧ portOf p u k' = ((portOf p v k).1, !(portOf p v k).2) ∧
      crossPartner NT Dd p v k i = if readAt NT Dd p (portOf p v k) i = true then none
        else some (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
  obtain ⟨u, k', hpv, hu, hk', hq⟩ := exists_portVertex_dual hF.dual hF.ports hv hk
  refine ⟨u, k', hpv, hu, hk', hq, ?_⟩
  unfold crossPartner
  rw [hpv]
  split_ifs with hr
  · rfl
  · simp only [Option.map_some, ribbonPos_dual]

end Cross

end CutGraph

end SymPlGH.Record.Direct
