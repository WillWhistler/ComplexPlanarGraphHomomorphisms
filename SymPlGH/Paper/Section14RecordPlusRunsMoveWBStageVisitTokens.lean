module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitReading

/-!
# The cups of the visit inserted in any order: the readings (Lemma 14.40)

The visit of the unshaded bigon (Theorem 14.10, `The diagram`) carries the string `T` of `Q` across the visits
`0, …, n-1` in host order, joined by the cups between consecutive visits: the cup `i` joins the leaving side of the
visit `i` to the entering side of the visit `i+1`. The record operation places the cups face by face, so in an order
unrelated to the host order. Follow a set `D` of placed cups: the visits are cut by `D` into blocks of consecutive
visits, and each block starting at the visit `a` carries one crossing by the node of `T`, with the passage, under the
key `tokKey a` (the key `κQ` of the crossing of `T` for the first block, the key of the visit `a` otherwise). Its near
side is read where the entering side of the visit `a` is read, its far side where the leaving side of the last visit
`b` of the block is read (`blockStart D b = a`). The sides of the cups not in `D` are not read (`shown`), and every side
read is renamed to the side of its block (`tokOf`).

Placing the cup `i` of the block from `a` to `b` cuts the block in two (`blockStart_insert`): the leaving side of the
visit `i` reads the far side of the crossing of `a`, the entering side of the visit `i+1` the near side of a new
crossing under the key of `i+1`, and only the far side read at `b` changes, from the crossing of `a` to that of `i+1`
(`tokRead_insert`, `tokRead_other`). This is a subdivision by a cup and a crossing whose moved side is the far side read
at `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The blocks -/

/-- **The first visit of the block of the visit `b`**: one after the last placed cup before `b`, or `0`. -/
def blockStart (D : Finset ℕ) (b : ℕ) : ℕ := (D.filter (· < b)).sup (· + 1)

theorem blockStart_le (D : Finset ℕ) (b : ℕ) : blockStart D b ≤ b := by
  unfold blockStart
  refine Finset.sup_le fun j hj => ?_
  have := (Finset.mem_filter.mp hj).2; omega

theorem le_blockStart {D : Finset ℕ} {b j : ℕ} (hj : j ∈ D) (hjb : j < b) : j + 1 ≤ blockStart D b := by
  unfold blockStart
  exact Finset.le_sup (f := (· + 1)) (Finset.mem_filter.mpr ⟨hj, hjb⟩)

theorem blockStart_cases (D : Finset ℕ) (b : ℕ) :
    blockStart D b = 0 ∨ ∃ j ∈ D, j < b ∧ blockStart D b = j + 1 := by
  unfold blockStart
  rcases (D.filter (· < b)).eq_empty_or_nonempty with h | h
  · left; rw [h]; rfl
  · right
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup _ h (· + 1)
    exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, e⟩

/-- **The blocks after a placed cup**: the cup `i` starts a block at `i+1` for the visits after it. -/
theorem blockStart_insert (D : Finset ℕ) (i d : ℕ) :
    blockStart (insert i D) d = if i < d then max (blockStart D d) (i + 1) else blockStart D d := by
  unfold blockStart
  split_ifs with h
  · rw [Finset.filter_insert, if_pos h, Finset.sup_insert]
    exact max_comm _ _
  · rw [Finset.filter_insert, if_neg h]

/-- Before the cup `i`, after it inside its block, or beyond the next placed cup. -/
theorem blockStart_after {D : Finset ℕ} {i d : ℕ} (hi : i ∉ D) (hid : i < d) :
    blockStart D d = blockStart D i ∨ i + 1 < blockStart D d := by
  rcases blockStart_cases D d with h | ⟨j, hj, hjd, e⟩
  · left
    have := blockStart_le D i
    rcases blockStart_cases D i with h' | ⟨j', hj', hj'i, e'⟩
    · rw [h, h']
    · have := le_blockStart hj' (show j' < d by omega); omega
  · by_cases hji : j < i
    · left
      refine le_antisymm ?_ ?_
      · rw [e]; exact le_blockStart hj hji
      · rcases blockStart_cases D i with h' | ⟨j', hj', hj'i, e'⟩
        · omega
        · rw [e']; exact le_blockStart hj' (by omega)
    · right
      have : j ≠ i := fun e' => hi (e' ▸ hj)
      omega

/-! ## The tokens -/

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The number of visits. -/
abbrev nVisits : ℕ := (V.visitTagged r).length

/-- The visit numbered `a` in host order. -/
def visitAt (a : ℕ) : Visit := ((V.visitTagged r).getD a (0, .corner 0)).2

/-- **The key of the block starting at the visit `a`**: `κQ` for the first block, the key of the visit `a`
otherwise. -/
def tokKey (a : ℕ) : ℕ := if a = 0 then V.kQ else V.visitKey r (V.visitAt r a)

/-- **The visit of a side**: its number and whether it is a leaving side, for a side of a visit. -/
def sideIdx (it : RItem) : Option (ℕ × Bool) :=
  if (V.visitTagged r).findIdx (fun p => (V.enterOf r p.2).ks == it.ks) < V.nVisits r then
    some ((V.visitTagged r).findIdx (fun p => (V.enterOf r p.2).ks == it.ks), false)
  else if (V.visitTagged r).findIdx (fun p => (V.leaveOf r p.2).ks == it.ks) < V.nVisits r then
    some ((V.visitTagged r).findIdx (fun p => (V.leaveOf r p.2).ks == it.ks), true)
  else none

/-- **A side read with the placed cups `D`**: an entering side of the first visit or after a placed cup, a leaving
side of the last visit or before a placed cup, and every item that is no side of a visit. -/
def shown (D : Finset ℕ) (it : RItem) : Bool :=
  match V.sideIdx r it with
  | some (a, false) => a == 0 || decide (a - 1 ∈ D)
  | some (a, true) => a + 1 == V.nVisits r || decide (a ∈ D)
  | none => true

/-- **An item renamed to the side of its block**: an entering side to the near side of the crossing of its block,
a leaving side to its far side, every other item to itself. -/
def tokOf (D : Finset ℕ) (it : RItem) : RItem :=
  match V.sideIdx r it with
  | some (a, false) => ⟨V.tokKey r a, some false, V.PQ⟩
  | some (a, true) => ⟨V.tokKey r (blockStart D a), some true, V.PQ⟩
  | none => it

/-- **A reading after the visit with the placed cups `D`**: the sides read, renamed to the sides of their blocks. -/
def tokRead (D : Finset ℕ) (L : List RItem) : List RItem := (L.filter (V.shown r D)).map (V.tokOf r D)

open Classical in
/-- **An old reading with the placed cups `D`**: the far side of `κQ` renamed to the far side of the last block. -/
def tokOld (D : Finset ℕ) (it : RItem) : RItem :=
  if it = ⟨V.kQ, some true, V.PQ⟩ then ⟨V.tokKey r (blockStart D (V.nVisits r - 1)), some true, V.PQ⟩ else it

open Classical in
/-- The far side of the block from `a` renamed to that of the block from `i+1`. -/
def repTok (a i : ℕ) (it : RItem) : RItem :=
  if it = ⟨V.tokKey r a, some true, V.PQ⟩ then ⟨V.tokKey r (i + 1), some true, V.PQ⟩ else it

/-! ## The visits and their sides -/

/-- **The facts of the visits** that the tokens rest on: distinct visits with dart numbers below the count, and the
key of `κQ` below the base of the new keys. -/
structure VisitsOk : Prop where
  nodup : ((V.visitTagged r).map Prod.snd).Nodup
  ok : ∀ p ∈ V.visitTagged r, visitOk r p.2
  kQ_lt : V.kQ < V.b

variable {r V}

theorem VisitsOk.ok_at (h : V.VisitsOk r) {a : ℕ} (ha : a < V.nVisits r) : visitOk r (V.visitAt r a) := by
  unfold visitAt
  rw [List.getD_eq_getElem _ _ ha]
  exact h.ok _ (List.getElem_mem ha)

theorem VisitsOk.visitAt_inj (h : V.VisitsOk r) {a a' : ℕ} (ha : a < V.nVisits r) (ha' : a' < V.nVisits r)
    (e : V.visitAt r a = V.visitAt r a') : a = a' := by
  unfold visitAt at e
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha'] at e
  have h1 : ((V.visitTagged r).map Prod.snd)[a]'(by simpa using ha) =
      ((V.visitTagged r).map Prod.snd)[a']'(by simpa using ha') := by simpa using e
  exact (h.nodup.getElem_inj_iff).mp h1

theorem VisitsOk.enter_nodup (h : V.VisitsOk r) :
    ((V.visitTagged r).map fun p => (V.enterOf r p.2).ks).Nodup := by
  refine List.nodup_iff_injective_get.mpr fun ⟨a, ha⟩ ⟨a', ha'⟩ e => ?_
  simp only [List.length_map] at ha ha'
  simp only [List.get_eq_getElem, List.getElem_map] at e
  have hv := V.enterOf_inj r (h.ok _ (List.getElem_mem ha)) (h.ok _ (List.getElem_mem ha')) e
  have := h.visitAt_inj ha ha' (by unfold visitAt; rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha']; exact hv)
  exact Fin.ext this

theorem VisitsOk.leave_nodup (h : V.VisitsOk r) :
    ((V.visitTagged r).map fun p => (V.leaveOf r p.2).ks).Nodup := by
  refine List.nodup_iff_injective_get.mpr fun ⟨a, ha⟩ ⟨a', ha'⟩ e => ?_
  simp only [List.length_map] at ha ha'
  simp only [List.get_eq_getElem, List.getElem_map] at e
  have hv := V.leaveOf_inj r (h.ok _ (List.getElem_mem ha)) (h.ok _ (List.getElem_mem ha')) e
  have := h.visitAt_inj ha ha' (by unfold visitAt; rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha']; exact hv)
  exact Fin.ext this

theorem visitAt_eq {a : ℕ} (ha : a < V.nVisits r) : V.visitAt r a = ((V.visitTagged r)[a]'ha).2 := by
  unfold visitAt; rw [List.getD_eq_getElem _ _ ha]

/-- **The key of a block is the key of its first visit, or `κQ`**, and the keys of the blocks are distinct. -/
theorem VisitsOk.tokKey_inj (h : V.VisitsOk r) {a a' : ℕ} (ha : a < V.nVisits r) (ha' : a' < V.nVisits r)
    (e : V.tokKey r a = V.tokKey r a') : a = a' := by
  unfold tokKey at e
  by_cases h0 : a = 0
  · by_cases h0' : a' = 0
    · rw [h0, h0']
    · rw [if_pos h0, if_neg h0'] at e
      have := V.visitKey_ge r (V.visitAt r a'); have := h.kQ_lt; omega
  · by_cases h0' : a' = 0
    · rw [if_neg h0, if_pos h0'] at e
      have := V.visitKey_ge r (V.visitAt r a); have := h.kQ_lt; omega
    · rw [if_neg h0, if_neg h0'] at e
      exact h.visitAt_inj ha ha' (V.visitKey_inj r (h.ok_at ha) (h.ok_at ha') e)

theorem tokKey_ge {a : ℕ} (ha : a ≠ 0) : V.b ≤ V.tokKey r a := by
  unfold tokKey; rw [if_neg ha]; exact V.visitKey_ge r _

theorem sideIdx_enter (h : V.VisitsOk r) {a : ℕ} (ha : a < V.nVisits r) {it : RItem}
    (hit : it.ks = (V.enterOf r (V.visitAt r a)).ks) : V.sideIdx r it = some (a, false) := by
  have hf : (V.visitTagged r).findIdx (fun p => (V.enterOf r p.2).ks == it.ks) = a := by
    rw [hit, visitAt_eq ha]
    exact findIdx_ks_eq (fun p => (V.enterOf r p.2).ks) h.enter_nodup ha
  unfold sideIdx
  rw [hf, if_pos ha]

theorem sideIdx_leave (h : V.VisitsOk r) {a : ℕ} (ha : a < V.nVisits r) {it : RItem}
    (hit : it.ks = (V.leaveOf r (V.visitAt r a)).ks) : V.sideIdx r it = some (a, true) := by
  have hne : ¬ (V.visitTagged r).findIdx (fun p => (V.enterOf r p.2).ks == it.ks) < V.nVisits r := by
    intro hlt
    have hg := List.findIdx_getElem (w := hlt)
    simp only [beq_iff_eq] at hg
    exact V.enterOf_ne_leaveOf r (h.ok _ (List.getElem_mem hlt)) (h.ok_at ha) (hg.trans hit)
  have hf : (V.visitTagged r).findIdx (fun p => (V.leaveOf r p.2).ks == it.ks) = a := by
    rw [hit, visitAt_eq ha]
    exact findIdx_ks_eq (fun p => (V.leaveOf r p.2).ks) h.leave_nodup ha
  unfold sideIdx
  rw [if_neg hne, hf, if_pos ha]

theorem sideIdx_some {it : RItem} {a : ℕ} {lv : Bool} (hs : V.sideIdx r it = some (a, lv)) :
    a < V.nVisits r ∧ it.ks = (if lv then V.leaveOf r (V.visitAt r a) else V.enterOf r (V.visitAt r a)).ks := by
  unfold sideIdx at hs
  split_ifs at hs with h₁ h₂
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hg := List.findIdx_getElem (w := h₁)
    simp only [beq_iff_eq] at hg
    exact ⟨h₁, by rw [if_neg (by simp), visitAt_eq h₁, hg]⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hg := List.findIdx_getElem (w := h₂)
    simp only [beq_iff_eq] at hg
    exact ⟨h₂, by rw [if_pos rfl, visitAt_eq h₂, hg]⟩

theorem sideIdx_none {it : RItem} (hs : V.sideIdx r it = none) :
    ∀ a < V.nVisits r, it.ks ≠ (V.enterOf r (V.visitAt r a)).ks ∧ it.ks ≠ (V.leaveOf r (V.visitAt r a)).ks := by
  intro a ha
  unfold sideIdx at hs
  split_ifs at hs with h₁ h₂
  refine ⟨fun e => h₁ ?_, fun e => h₂ ?_⟩
  · exact List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem ha, by rw [visitAt_eq ha] at e; simp [e]⟩
  · exact List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem ha, by rw [visitAt_eq ha] at e; simp [e]⟩

theorem sideIdx_congr {it it' : RItem} (h : it.ks = it'.ks) : V.sideIdx r it = V.sideIdx r it' := by
  unfold sideIdx; rw [h]

/-! ## Placing one cup -/

section Insert

variable (hV : V.VisitsOk r) {D : Finset ℕ} {i : ℕ} (hi : i ∉ D) (hin : i + 1 < V.nVisits r)
include hV hi hin

/-- **An item that is not a side of the cup `i`**, read with the cup placed: it is read as before, renamed as before
but for the far side of the block of `i`, now that of the block from `i+1`. -/
theorem tok_insert_other {x : RItem} (hx₁ : x.ks ≠ (V.leaveOf r (V.visitAt r i)).ks)
    (hx₂ : x.ks ≠ (V.enterOf r (V.visitAt r (i + 1))).ks)
    (hold : V.sideIdx r x = none → x ≠ ⟨V.tokKey r (blockStart D i), some true, V.PQ⟩) :
    V.shown r (insert i D) x = V.shown r D x ∧
      (V.shown r D x = true → V.tokOf r (insert i D) x = V.repTok r (blockStart D i) i (V.tokOf r D x)) := by
  rcases hs : V.sideIdx r x with _ | ⟨a, lv⟩
  · unfold shown tokOf repTok
    rw [hs]
    exact ⟨rfl, fun _ => by rw [if_neg (hold hs)]⟩
  · obtain ⟨ha, hk⟩ := sideIdx_some hs
    cases lv with
    | false =>
      have hai : a ≠ i + 1 := fun e => hx₂ (by rw [hk, e]; rfl)
      unfold shown tokOf repTok
      rw [hs]
      refine ⟨?_, fun _ => ?_⟩
      · by_cases h0 : a = 0
        · simp [h0]
        · have hne : a - 1 ≠ i := by omega
          simp [Finset.mem_insert, hne]
      · rw [if_neg (by simp)]
    | true =>
      have hai : a ≠ i := fun e => hx₁ (by rw [hk, e]; rfl)
      unfold shown tokOf repTok
      rw [hs]
      dsimp only
      refine ⟨by simp [Finset.mem_insert, hai], fun hsh => ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh
      have hbs : blockStart (insert i D) a =
          if blockStart D a = blockStart D i ∧ i < a then i + 1 else blockStart D a := by
        rw [blockStart_insert]
        by_cases hia : i < a
        · rw [if_pos hia]
          rcases blockStart_after hi hia with e | e
          · rw [if_pos ⟨e, hia⟩, e, max_eq_right (by have := blockStart_le D i; omega)]
          · have := blockStart_le D i
            rw [if_neg (by intro h; omega), max_eq_left (by omega)]
        · rw [if_neg hia, if_neg (by tauto)]
      have hiff : V.tokKey r (blockStart D a) = V.tokKey r (blockStart D i) ↔
          blockStart D a = blockStart D i ∧ i < a := by
        constructor
        · intro e'
          have e2 := hV.tokKey_inj (lt_of_le_of_lt (blockStart_le D a) ha)
            (lt_of_le_of_lt (blockStart_le D i) (by omega)) e'
          refine ⟨e2, ?_⟩
          by_contra hia
          have hai' : a < i := by omega
          rcases hsh with h1 | h1
          · omega
          · have := le_blockStart h1 hai'
            have := blockStart_le D a
            omega
        · rintro ⟨e, -⟩; rw [e]
      by_cases hc : blockStart D a = blockStart D i ∧ i < a
      · rw [hbs, if_pos hc, if_pos (by rw [hiff.mpr hc])]
      · rw [hbs, if_neg hc, if_neg (fun h => hc (hiff.mp (congrArg RItem.key h)))]

/-- The leaving side of the visit `i`, read with the cup placed, reads the far side of the block of `i`. -/
theorem tok_insert_leave {x : RItem} (hx : x.ks = (V.leaveOf r (V.visitAt r i)).ks) :
    V.shown r (insert i D) x = true ∧ V.shown r D x = false ∧
      V.tokOf r (insert i D) x = ⟨V.tokKey r (blockStart D i), some true, V.PQ⟩ := by
  have hs := sideIdx_leave hV (by omega) hx
  unfold shown tokOf
  rw [hs]
  dsimp only
  rw [blockStart_insert, if_neg (lt_irrefl i)]
  refine ⟨by simp, ?_, rfl⟩
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  exact ⟨by omega, hi⟩

/-- The entering side of the visit `i+1`, read with the cup placed, reads the near side of the block from `i+1`. -/
theorem tok_insert_enter {x : RItem} (hx : x.ks = (V.enterOf r (V.visitAt r (i + 1))).ks) :
    V.shown r (insert i D) x = true ∧ V.shown r D x = false ∧
      V.tokOf r (insert i D) x = ⟨V.tokKey r (i + 1), some false, V.PQ⟩ := by
  have hs := sideIdx_enter hV hin hx
  unfold shown tokOf
  rw [hs]
  refine ⟨by simp, ?_, rfl⟩
  simp [hi]

/-- **A reading free of the sides of the cup `i`**, with the cup placed. -/
theorem tokRead_other {L : List RItem} (hL₁ : ∀ x ∈ L, x.ks ≠ (V.leaveOf r (V.visitAt r i)).ks)
    (hL₂ : ∀ x ∈ L, x.ks ≠ (V.enterOf r (V.visitAt r (i + 1))).ks)
    (hold : ∀ x ∈ L, V.sideIdx r x = none → x ≠ ⟨V.tokKey r (blockStart D i), some true, V.PQ⟩) :
    V.tokRead r (insert i D) L = (V.tokRead r D L).map (V.repTok r (blockStart D i) i) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih' := ih (fun y hy => hL₁ y (List.mem_cons_of_mem _ hy)) (fun y hy => hL₂ y (List.mem_cons_of_mem _ hy))
      (fun y hy => hold y (List.mem_cons_of_mem _ hy))
    obtain ⟨e₁, e₂⟩ := tok_insert_other hV hi hin (hL₁ x List.mem_cons_self) (hL₂ x List.mem_cons_self)
      (hold x List.mem_cons_self)
    unfold tokRead at ih' ⊢
    rw [List.filter_cons, List.filter_cons, e₁]
    cases hsh : V.shown r D x
    · simpa using ih'
    · simp only [if_true, List.map_cons, e₂ hsh, ih']

/-- **The reading of the face of the cup `i`**, with the cup placed: the far side of the block of `i` and the near
side of the block from `i+1` between the two parts, renamed as before but for the far side of the block of `i`. -/
theorem tokRead_insert {A B : List RItem} {lv en : RItem} (hlv : lv.ks = (V.leaveOf r (V.visitAt r i)).ks)
    (hen : en.ks = (V.enterOf r (V.visitAt r (i + 1))).ks)
    (hA₁ : ∀ x ∈ A ++ B, x.ks ≠ (V.leaveOf r (V.visitAt r i)).ks)
    (hA₂ : ∀ x ∈ A ++ B, x.ks ≠ (V.enterOf r (V.visitAt r (i + 1))).ks)
    (hold : ∀ x ∈ A ++ B, V.sideIdx r x = none → x ≠ ⟨V.tokKey r (blockStart D i), some true, V.PQ⟩) :
    V.tokRead r D (A ++ [lv, en] ++ B) = V.tokRead r D A ++ V.tokRead r D B ∧
      V.tokRead r (insert i D) (A ++ [lv, en] ++ B) =
        (V.tokRead r D A).map (V.repTok r (blockStart D i) i) ++
          [⟨V.tokKey r (blockStart D i), some true, V.PQ⟩, ⟨V.tokKey r (i + 1), some false, V.PQ⟩] ++
          (V.tokRead r D B).map (V.repTok r (blockStart D i) i) := by
  obtain ⟨l₁, l₂, l₃⟩ := tok_insert_leave hV hi hin hlv
  obtain ⟨e₁, e₂, e₃⟩ := tok_insert_enter hV hi hin hen
  have hA := tokRead_other hV hi hin (L := A) (fun x hx => hA₁ x (List.mem_append_left _ hx))
    (fun x hx => hA₂ x (List.mem_append_left _ hx)) (fun x hx => hold x (List.mem_append_left _ hx))
  have hB := tokRead_other hV hi hin (L := B) (fun x hx => hA₁ x (List.mem_append_right _ hx))
    (fun x hx => hA₂ x (List.mem_append_right _ hx)) (fun x hx => hold x (List.mem_append_right _ hx))
  unfold tokRead at hA hB ⊢
  refine ⟨?_, ?_⟩
  · simp [List.filter_append, l₂, e₂]
  · rw [← hA, ← hB]
    simp [List.filter_append, l₁, e₁, l₃, e₃]

/-- **An old reading**, with the cup placed: the far side of `κQ` renamed as the far side of the last block. -/
theorem tokOld_insert (x : RItem) (hold : x ≠ ⟨V.tokKey r (blockStart D i), some true, V.PQ⟩ ∨
      x = ⟨V.kQ, some true, V.PQ⟩) :
    V.tokOld r (insert i D) x = V.repTok r (blockStart D i) i (V.tokOld r D x) := by
  unfold tokOld repTok
  by_cases hx : x = ⟨V.kQ, some true, V.PQ⟩
  · rw [if_pos hx, if_pos hx, blockStart_insert, if_pos (by omega)]
    rcases blockStart_after hi (show i < V.nVisits r - 1 by omega) with e | e
    · rw [e, max_eq_right (by have := blockStart_le D i; omega), if_pos rfl]
    · have hne : V.tokKey r (blockStart D (V.nVisits r - 1)) ≠ V.tokKey r (blockStart D i) := fun e' => by
        have := hV.tokKey_inj (lt_of_le_of_lt (blockStart_le D _) (by omega))
          (lt_of_le_of_lt (blockStart_le D i) (by omega)) e'
        have := blockStart_le D i
        omega
      rw [max_eq_left (by omega), if_neg (by simp [hne])]
  · rw [if_neg hx, if_neg hx]
    rcases hold with h | h
    · rw [if_neg h]
    · exact absurd h hx

end Insert

end WBVisitKeys

end SymPlGH.Paper.Section14Record
