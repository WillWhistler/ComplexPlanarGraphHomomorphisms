module

public import SymPlGH.Even.Direct.FuseConnJoins
public import SymPlGH.Even.Direct.FuseConnFlow
public import SymPlGH.Even.Direct.TerminalEnds

/-!
# The walk back through a disk

Lemma 14.23 (a strand is a path through the nodes with one start).

The slots of the ports of a disk have two kinds of partners: across an internal ribbon the same letter read at its
other end (`ribPartner`), and through an owner of the disk the other place of the strand of its recipe (`NodeJoin`,
`nodePartner`), unique when its tables continue every letter at most once (`nodeJoin_unique`). Both are involutions,
both flip the direction of the labelled segment of the slot and keep its label (`walkPartner_flip`): across a ribbon the
segment is read from the other end, and through an owner typed by the labels of its ports the strand runs the other way
(`Expr.ownerTyped_conn_flow`). A walk alternating between the two kinds from a slot without a partner across a ribbon
stays in the finite set of slots of the disk and stops at a slot without a partner of the next kind, its direction
fixed by the parity of the walk (`pairSeq_end`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Walks alternating between two partner maps -/

section Walk

variable {α : Type} {P : Bool → α → Option α}

/-- **A quantity kept by every partner is kept along a walk.** -/
theorem pairSeq_keep {β : Type} {g : α → β} (hg : ∀ u x y, P u x = some y → g y = g x) :
    ∀ (k : ℕ) {s t : α × Bool}, pairSeq P k s = some t → g t.1 = g s.1
  | 0, s, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [h]
  | k + 1, s, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred P h
      rw [← pairSeq_keep hg k ht']
      obtain ⟨x, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      exact hg u x y hy

/-- **A walk stays in one class** of every relation containing the partner maps. -/
theorem pairSeq_rel {Q : α → α → Prop} (hQ : ∀ u x y, P u x = some y → Q x y) :
    ∀ (k : ℕ) {s t : α × Bool}, pairSeq P k s = some t → Relation.EqvGen Q s.1 t.1
  | 0, s, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [h]
      exact Relation.EqvGen.refl _
  | k + 1, s, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred P h
      obtain ⟨x, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      exact Relation.EqvGen.trans _ _ _ (pairSeq_rel hQ k ht') (Relation.EqvGen.rel _ _ (hQ u x y hy))

/-- **A walk stays in every set closed under the partner maps.** -/
theorem pairSeq_mem {D : α → Prop} (hD : ∀ u x y, P u x = some y → D x → D y) :
    ∀ (k : ℕ) {s t : α × Bool}, pairSeq P k s = some t → D s.1 → D t.1
  | 0, s, t, h, hs => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [← h]
      exact hs
  | k + 1, s, t, h, hs => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred P h
      obtain ⟨x, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      exact hD u x y hy (pairSeq_mem hD k ht' hs)

/-- **A walk inside a finite set from a state without a partner of the other kind stops** at a state without a partner
of its kind, the quantity `f` flipped by every partner fixed by the parity of the walk. -/
theorem pairSeq_end [DecidableEq α] (hinv : ∀ u x y, P u x = some y → P u y = some x) {f : α → Bool}
    (hf : ∀ u x y, P u x = some y → f y = !f x) {s : α × Bool} (hstart : P (!s.2) s.1 = none) (D : List α)
    (hD : ∀ u x y, P u x = some y → x ∈ D → y ∈ D) (hs : s.1 ∈ D) :
    ∃ L t, pairSeq P L s = some t ∧ P t.2 t.1 = none ∧ (f t.1 != t.2) = (f s.1 != s.2) ∧ t.1 ∈ D := by
  have hF : ∀ j t, pairSeq P j s = some t → t ∈ (D.flatMap fun c => [(c, false), (c, true)]).toFinset := by
    intro j t ht
    have hm := pairSeq_mem hD j ht hs
    obtain ⟨c, b⟩ := t
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨c, hm, by cases b <;> simp⟩
  obtain ⟨L, t, ht, hn⟩ := pairSeq_last hinv hstart _ hF
  refine ⟨L, t, ht, ?_, pairSeq_flip hf L ht, pairSeq_mem hD L ht hs⟩
  obtain ⟨x, u⟩ := t
  simp only [pairStep, Option.map_eq_none_iff] at hn
  exact hn

end Walk

/-! ## The labelled segments of the slots -/

/-- **The labelled segments a node reads at its ports are those of the slots of its row.** -/
theorem getElem?_flatMap_portLabels {p : MacroState} {word : ℕ → Word} {row : List (ℕ × Bool)}
    (hl : ∀ q ∈ row, (portLabels p q).length = (word q.1).length) {j : ℕ} {c : (ℕ × Bool) × ℕ}
    (hc : (fuseRowSlots word row)[j]? = some c) : (row.flatMap (portLabels p))[j]? = (portLabels p c.1)[c.2]? := by
  have e : row.flatMap (portLabels p) =
      (fuseRowSlots word row).map fun c => (portLabels p c.1).getD c.2 (none, false, false) := by
    rw [fuseRowSlots, List.map_flatMap]
    refine List.flatMap_congr fun q hq => ?_
    refine List.ext_getElem (by simp [fuseSlots, hl q hq]) fun k h₁ h₂ => ?_
    simp [fuseSlots, List.getD_eq_getElem?_getD, h₁]
  have hcm := List.mem_of_getElem? hc
  obtain ⟨hq, hk⟩ := mem_fuseRowSlots.mp hcm
  rw [e, List.getElem?_map, hc, Option.map_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hl _ hq]; exact hk)]
  rfl

/-- **The labelled segment of a letter read at the other end of its ribbon is the dual one.** -/
theorem getElem?_portLabels_mate (p : MacroState) (q : ℕ × Bool) {k : ℕ} (hk : k < (portLabels p q).length) :
    (portLabels p (q.1, !q.2))[(portLabels p q).length - 1 - k]? = ((portLabels p q)[k]?).map LabelSeg.dual := by
  obtain ⟨e, b⟩ := q
  rw [portLabels_flip p e b, getElem?_dualLabels _ (by omega)]
  congr 2
  omega

/-- **The label of the segment of a slot is the label of the letter it reads.** -/
theorem map_fst_portLabels {p : MacroState} {word : ℕ → Word} {c : (ℕ × Bool) × ℕ}
    (hlen : (replayRecord (startsLabelled p.strands) p.wiring c.1.1).length = (word c.1.1).length)
    (hc : c.2 < (word c.1.1).length) :
    ((portLabels p c.1)[c.2]?).map (·.1) = (positionLabel p (fuseSlotPlace word c)).map some := by
  obtain ⟨⟨e, b⟩, k⟩ := c
  simp only at hlen hc
  cases b with
  | false =>
      simp [portLabels, positionLabel, fuseSlotPlace, List.getElem?_map, Option.map_map, Function.comp_def]
  | true =>
      simp only [portLabels, ↓reduceIte, fuseSlotPlace]
      rw [getElem?_dualLabels _ (by simpa [hlen] using hc)]
      simp [positionLabel, List.getElem?_map, Option.map_map, Function.comp_def, hlen, LabelSeg.dual]

/-- The direction of the labelled segment of a slot (`true`: the strand leaves the node there). -/
def slotDir (p : MacroState) (c : (ℕ × Bool) × ℕ) : Bool := ((portLabels p c.1)[c.2]?.map fun z => z.2.2).getD false

/-- The label of the labelled segment of a slot. -/
def slotLab (p : MacroState) (c : (ℕ × Bool) × ℕ) : Option (Option StrandStart) := (portLabels p c.1)[c.2]?.map (·.1)

/-! ## The partners of a slot -/

section Partners

variable (word : ℕ → Word) (IO : List ℕ) (O : List MacroVertex) (ws : WordProgram) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The partner of a slot across an internal ribbon**: the same letter read at the other end. -/
def ribPartner (c : (ℕ × Bool) × ℕ) : Option ((ℕ × Bool) × ℕ) :=
  if c.1.1 ∈ IO ∧ c.2 < (word c.1.1).length then some ((c.1.1, !c.1.2), (word c.1.1).length - 1 - c.2) else none

/-- **Two slots of the ports of an owner of the disk joined by a strand of its recipe.** -/
def NodeJoin (c d : (ℕ × Bool) × ℕ) : Prop :=
  ∃ v ∈ O, ∃ r, v.1 = .inr r ∧ ∃ j j', (fuseRowSlots word v.2)[j]? = some c ∧ (fuseRowSlots word v.2)[j']? = some d ∧
    j ≠ j' ∧ r.Conn ws listOne tsrc (true, j) (true, j')

open Classical in
/-- **The partner of a slot through an owner of the disk**, when there is one. -/
def nodePartner (c : (ℕ × Bool) × ℕ) : Option ((ℕ × Bool) × ℕ) :=
  if h : ∃ d, NodeJoin word O ws listOne tsrc c d then some (Classical.choose h) else none

/-- **The partners of a slot**: through an owner (`false`) or across an internal ribbon (`true`). -/
def walkPartner (u : Bool) : (ℕ × Bool) × ℕ → Option ((ℕ × Bool) × ℕ) :=
  if u then ribPartner word IO else nodePartner word O ws listOne tsrc

variable {word IO O ws listOne tsrc}

/-- A ribbon partner is the mirrored slot at the flipped port of a ribbon of the disk. -/
theorem ribPartner_spec {c d : (ℕ × Bool) × ℕ} (h : ribPartner word IO c = some d) :
    c.1.1 ∈ IO ∧ c.2 < (word c.1.1).length ∧ d = ((c.1.1, !c.1.2), (word c.1.1).length - 1 - c.2) := by
  unfold ribPartner at h
  split_ifs at h with hc
  exact ⟨hc.1, hc.2, (Option.some.inj h).symm⟩

/-- The ribbon partner is an involution. -/
theorem ribPartner_inv {c d : (ℕ × Bool) × ℕ} (h : ribPartner word IO c = some d) : ribPartner word IO d = some c := by
  obtain ⟨hI, hk, rfl⟩ := ribPartner_spec h
  obtain ⟨⟨e, b⟩, k⟩ := c
  simp only at hI hk
  have hk' : (word e).length - 1 - k < (word e).length := by omega
  simp only [ribPartner, hI, hk', and_self, ↓reduceIte, Bool.not_not, Option.some.injEq, Prod.mk.injEq, true_and]
  omega

/-- Node joins are symmetric. -/
theorem nodeJoin_symm {c d : (ℕ × Bool) × ℕ} (h : NodeJoin word O ws listOne tsrc c d) :
    NodeJoin word O ws listOne tsrc d c := by
  obtain ⟨v, hv, r, hr, j, j', hj, hj', hne, hc⟩ := h
  exact ⟨v, hv, r, hr, j', j, hj', hj, hne.symm, Expr.conn_symm ws listOne tsrc r hc⟩

/-- **The partner through an owner is unique** when the ports of the disk are distinct and the tables of the owners
continue every letter at most once. -/
theorem nodeJoin_unique (ndO : (O.flatMap Prod.snd).Nodup)
    (hO : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce ws listOne tsrc) {c d d' : (ℕ × Bool) × ℕ}
    (h : NodeJoin word O ws listOne tsrc c d) (h' : NodeJoin word O ws listOne tsrc c d') : d = d' := by
  obtain ⟨v, hv, r, hr, j, j', hj, hj', hne, hc⟩ := h
  obtain ⟨v', hv', r', hr', i, i', hi, hi', hne', hc'⟩ := h'
  obtain rfl : v = v' := eq_of_mem_flatMap_of_nodup ndO hv hv' (mem_fuseRowSlots.mp (List.mem_of_getElem? hj)).1
    (mem_fuseRowSlots.mp (List.mem_of_getElem? hi)).1
  rw [hr] at hr'
  obtain rfl := Sum.inr.inj hr'
  have nd := nodup_fuseRowSlots word (nodup_of_mem_flatMap ndO hv)
  obtain rfl : j = i := (idxOf_eq_of_getElem? nd hj).symm.trans (idxOf_eq_of_getElem? nd hi)
  have t₁ := Expr.traceStrand_of_conn ws listOne tsrc r (hO v hv r hr) hc (fun e => hne (congrArg Prod.snd e).symm)
  have t₂ := Expr.traceStrand_of_conn ws listOne tsrc r (hO v hv r hr) hc' (fun e => hne' (congrArg Prod.snd e).symm)
  have e : j' = i' := congrArg Prod.snd (Option.some.inj (t₁.symm.trans t₂))
  subst e
  rw [hj'] at hi'
  exact Option.some.inj hi'

/-- A node partner is a node join. -/
theorem nodePartner_spec {c d : (ℕ × Bool) × ℕ} (h : nodePartner word O ws listOne tsrc c = some d) :
    NodeJoin word O ws listOne tsrc c d := by
  unfold nodePartner at h
  split_ifs at h with hd
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec hd

/-- When every owner uses each table once, the node partner of a join is its partner. -/
theorem nodePartner_eq (ndO : (O.flatMap Prod.snd).Nodup)
    (hO : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce ws listOne tsrc) {c d : (ℕ × Bool) × ℕ}
    (h : NodeJoin word O ws listOne tsrc c d) : nodePartner word O ws listOne tsrc c = some d := by
  have hd : ∃ d, NodeJoin word O ws listOne tsrc c d := ⟨d, h⟩
  unfold nodePartner
  rw [dite_eq_left hd]
  exact congrArg some (nodeJoin_unique ndO hO (Classical.choose_spec hd) h)

/-- When every owner uses each table once, the walk partner is an involution. -/
theorem walkPartner_inv (ndO : (O.flatMap Prod.snd).Nodup)
    (hO : ∀ v ∈ O, ∀ r, v.1 = .inr r → r.TablesOnce ws listOne tsrc) :
    ∀ u c d, walkPartner word IO O ws listOne tsrc u c = some d →
      walkPartner word IO O ws listOne tsrc u d = some c
  | true, _, _, h => ribPartner_inv h
  | false, _, _, h => nodePartner_eq ndO hO (nodeJoin_symm (nodePartner_spec h))

end Partners

end SymPlGH.Record.Direct
