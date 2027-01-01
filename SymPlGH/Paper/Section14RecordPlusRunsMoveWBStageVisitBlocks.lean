module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitTokens
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvCups
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# The cups of the visit inserted in any order: the faces (Lemma 14.40)

The facts of the faces of the visit of the unshaded bigon (Theorem 14.10, `The diagram`) that the readings with
placed cups rest on (`VisitGeom`): the new reading of every face, started at its last item when a cup wraps and read
without the sides of its cups and with the two sides of `κQ` named back, is the old reading rotated, and is made of
single items and cups (`ReadingSpot`); the cup `i` lies in the face `cf i` and its two sides are read there; an item of
a new reading is an old item, the entering side of the first visit, the leaving side of the last, or a side of a cup of
its face; the far side of `κQ` is read in the face where the leaving side of the last visit is read.

With no cup of a face placed, the new reading of the face started at the shift, with the placed cups `D`, is the old
reading with the placed cups rotated by the shift (`tokRead_start`). The cup `i` lies in a block whose far side is read
at the leaving side of its last visit `b`: the last visit, or the first visit before a placed cup (`blockEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The facts of the record before the visit** that the row rests on: its keys lie below the base of the new keys,
and the crossing `κQ` by the node `PQ` with the passage is a crossing of its trees. -/
structure VisitBaseFacts (r : Record) (V : WBVisitKeys) : Prop where
  crossKey : ∀ κ p, (κ, p) ∈ Record.crossingItems r → κ < V.b
  readKey : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → κ < V.b
  invKey : ∀ κ ∈ (Record.crossingInvs r).map Prod.fst, κ < V.b
  itemKey : ∀ it ∈ r.allItems, it.key < V.b
  kQcross : (V.kQ, V.PQ) ∈ Record.crossingItems r
  kQinv : (Record.crossingInvs r).lookup V.kQ = some false
  kQlt : V.kQ < V.b
  PQlt : V.PQ < r.program.length

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The old reading of the face `g`. -/
abbrev faceO (g : ℕ) : List RItem := Record.faceReading (faceAt r g)

/-- The new reading of the face `g`. -/
abbrev faceN (g : ℕ) : List RItem := Record.faceReading (V.faceAfter r (faceAt r g))

/-- The cups of the face `g`. -/
abbrev faceC (g : ℕ) : List (RItem × RItem) := V.faceCups r (faceAt r g)

/-- The new reading of the face `g`, started at its last item when a cup wraps. -/
abbrev faceN' (g : ℕ) : List RItem := startReading (V.faceC r g) (V.faceN r g)

/-- The leaving side of the visit `a`. -/
abbrev leaveIt (a : ℕ) : RItem := V.leaveOf r (V.visitAt r a)

/-- The entering side of the visit `a`. -/
abbrev enterIt (a : ℕ) : RItem := V.enterOf r (V.visitAt r a)

/-- **The facts of the faces of the visit** (see the head of the file), with the face `cf i` of the cup `i`. -/
structure VisitGeom (cf : ℕ → ℕ) : Prop where
  vok : V.VisitsOk r
  npos : 0 < V.nVisits r
  spot : ∀ g < r.faces.length, V.ReadingSpot r g
  nodupN : ∀ g < r.faces.length, ((V.faceN r g).map RItem.ks).Nodup
  cf_lt : ∀ i, i + 1 < V.nVisits r → cf i < r.faces.length
  cupMem : ∀ i, i + 1 < V.nVisits r → ∃ c ∈ V.faceC r (cf i),
    c.1.ks = (V.leaveIt r i).ks ∧ c.2.ks = (V.enterIt r (i + 1)).ks
  cupClass : ∀ g < r.faces.length, ∀ c ∈ V.faceC r g, ∃ i, i + 1 < V.nVisits r ∧ cf i = g ∧
    c.1.ks = (V.leaveIt r i).ks ∧ c.2.ks = (V.enterIt r (i + 1)).ks
  sideMem : ∀ i, i + 1 < V.nVisits r → (∃ x ∈ V.faceN r (cf i), x.ks = (V.leaveIt r i).ks)
  newClass : ∀ g < r.faces.length, ∀ x ∈ V.faceN r g,
    (V.sideIdx r x = none ∧ x.key < V.b ∧ x ≠ ⟨V.kQ, some true, V.PQ⟩) ∨ x.ks = (V.enterIt r 0).ks ∨
      x.ks = (V.leaveIt r (V.nVisits r - 1)).ks ∨
      ∃ i, i + 1 < V.nVisits r ∧ cf i = g ∧ (x.ks = (V.leaveIt r i).ks ∨ x.ks = (V.enterIt r (i + 1)).ks)
  sideLen : ∀ g < r.faces.length, ∀ x ∈ V.faceN r g, V.sideIdx r x ≠ none →
    (r.program.word x.node).length = (r.program.word V.PQ).length
  last : ∃ Y < r.faces.length, (∃ x ∈ V.faceN r Y, x.ks = (V.leaveIt r (V.nVisits r - 1)).ks) ∧
    (⟨V.kQ, some true, V.PQ⟩ : RItem) ∈ faceO r Y
  oldClass : ∀ g < r.faces.length, ∀ x ∈ faceO r g, x.key < V.b ∧
    (x.key = V.kQ → x = ⟨V.kQ, some false, V.PQ⟩ ∨ x = ⟨V.kQ, some true, V.PQ⟩)
  first : V.firstKs r = some (V.enterIt r 0).ks
  final : V.lastKs r = some (V.leaveIt r (V.nVisits r - 1)).ks
  nodeLt : ∀ g < r.faces.length, ∀ x ∈ V.faceN r g, x.node < r.program.length
  oldNodeLt : ∀ g < r.faces.length, ∀ x ∈ faceO r g, x.node < r.program.length

variable {r V} {cf : ℕ → ℕ}

/-! ## Sides of visits -/

theorem VisitGeom.enter_ne_leave (G : V.VisitGeom r cf) {a a' : ℕ} (ha : a < V.nVisits r) (ha' : a' < V.nVisits r) :
    (V.enterIt r a).ks ≠ (V.leaveIt r a').ks :=
  V.enterOf_ne_leaveOf r (G.vok.ok_at ha) (G.vok.ok_at ha')

theorem VisitGeom.enter_inj (G : V.VisitGeom r cf) {a a' : ℕ} (ha : a < V.nVisits r) (ha' : a' < V.nVisits r)
    (e : (V.enterIt r a).ks = (V.enterIt r a').ks) : a = a' :=
  G.vok.visitAt_inj ha ha' (V.enterOf_inj r (G.vok.ok_at ha) (G.vok.ok_at ha') e)

theorem VisitGeom.leave_inj (G : V.VisitGeom r cf) {a a' : ℕ} (ha : a < V.nVisits r) (ha' : a' < V.nVisits r)
    (e : (V.leaveIt r a).ks = (V.leaveIt r a').ks) : a = a' :=
  G.vok.visitAt_inj ha ha' (V.leaveOf_inj r (G.vok.ok_at ha) (G.vok.ok_at ha') e)

/-- **An item of the cups of a face is a side of one of its cups**, and conversely. -/
theorem VisitGeom.inCups_iff (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) (x : RItem) :
    inCups (V.faceC r g) x = true ↔ ∃ i, i + 1 < V.nVisits r ∧ cf i = g ∧
      (x.ks = (V.leaveIt r i).ks ∨ x.ks = (V.enterIt r (i + 1)).ks) := by
  unfold inCups
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨i, hi, hcf, h1, h2⟩ := G.cupClass g hg c hc
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨i, hi, hcf, h.imp (fun e => e.symm.trans h1) (fun e => e.symm.trans h2)⟩
  · rintro ⟨i, hi, rfl, h⟩
    obtain ⟨c, hc, h1, h2⟩ := G.cupMem i hi
    refine ⟨c, hc, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact h.imp (fun e => h1.trans e.symm) (fun e => h2.trans e.symm)

/-! ## The reading at the start of a face -/

/-- **An item that is no side of a cup, read with the placed cups**, is the item named back with the far side of `κQ`
renamed. -/
theorem VisitGeom.tok_unrename (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) (D : Finset ℕ)
    {x : RItem} (hx : x ∈ V.faceN r g) (hc : inCups (V.faceC r g) x = false) :
    V.tokOf r D x = V.tokOld r D (V.unrename r x) := by
  have hn := G.npos
  rcases G.newClass g hg x hx with ⟨hs, hb, hq⟩ | h0 | hl | ⟨i, hi, hcf, h⟩
  · have hu : V.unrename r x = x := by
      rw [unrename_eq, G.first, G.final]
      have h1 : ¬ (some (V.enterIt r 0).ks = some x.ks) := fun e => by
        have := (sideIdx_none hs) 0 hn; exact this.1 (Option.some.inj e).symm
      have h2 : ¬ (some (V.leaveIt r (V.nVisits r - 1)).ks = some x.ks) := fun e => by
        have := (sideIdx_none hs) (V.nVisits r - 1) (by omega); exact this.2 (Option.some.inj e).symm
      rw [if_neg h1, if_neg h2]
    rw [hu]
    unfold tokOf tokOld
    rw [hs]
    dsimp only
    rw [if_neg hq]
  · have hs := sideIdx_enter G.vok hn h0
    have hu : V.unrename r x = ⟨V.kQ, some false, V.PQ⟩ := by
      rw [unrename_eq, G.first, if_pos (by rw [h0])]
    rw [hu]
    unfold tokOf tokOld
    rw [hs]
    dsimp only
    rw [if_neg (by simp)]
    unfold tokKey; simp
  · have hs := sideIdx_leave G.vok (by omega) hl
    have hu : V.unrename r x = ⟨V.kQ, some true, V.PQ⟩ := by
      rw [unrename_eq, G.first, G.final, if_neg, if_pos (by rw [hl])]
      intro e
      exact G.enter_ne_leave hn (by omega : V.nVisits r - 1 < V.nVisits r) ((Option.some.inj e).trans hl)
    rw [hu]
    unfold tokOf tokOld
    rw [hs]
    dsimp only
    rw [if_pos rfl]
  · exact absurd ((G.inCups_iff hg x).mpr ⟨i, hi, hcf, h⟩) (by rw [hc]; simp)

/-- **With no cup of a face placed, an item of its new reading is read exactly when it is no side of a cup.** -/
theorem VisitGeom.shown_start (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) {D : Finset ℕ}
    (hD : ∀ j ∈ D, cf j ≠ g) {x : RItem} (hx : x ∈ V.faceN r g) :
    V.shown r D x = !inCups (V.faceC r g) x := by
  have hn := G.npos
  rcases G.newClass g hg x hx with ⟨hs, -, -⟩ | h0 | hl | ⟨i, hi, hcf, h⟩
  · have hc : inCups (V.faceC r g) x = false := by
      by_contra hc
      obtain ⟨i, hi, -, h⟩ := (G.inCups_iff hg x).mp (by simpa using hc)
      have := sideIdx_none hs
      rcases h with h | h
      · exact (this i (by omega)).2 h
      · exact (this (i + 1) hi).1 h
    unfold shown; rw [hs, hc]; rfl
  · have hc : inCups (V.faceC r g) x = false := by
      by_contra hc
      obtain ⟨i, hi, -, h⟩ := (G.inCups_iff hg x).mp (by simpa using hc)
      rcases h with h | h
      · exact G.enter_ne_leave hn (by omega : i < V.nVisits r) (h0.symm.trans h)
      · have := G.enter_inj hn hi (h0.symm.trans h); omega
    have hs := sideIdx_enter G.vok hn h0
    unfold shown; rw [hs, hc]; simp
  · have hc : inCups (V.faceC r g) x = false := by
      by_contra hc
      obtain ⟨i, hi, -, h⟩ := (G.inCups_iff hg x).mp (by simpa using hc)
      rcases h with h | h
      · have := G.leave_inj (by omega) (by omega : i < V.nVisits r) (hl.symm.trans h); omega
      · exact G.enter_ne_leave hi (by omega : V.nVisits r - 1 < V.nVisits r) (h.symm.trans hl)
    have hs := sideIdx_leave G.vok (by omega) hl
    unfold shown; rw [hs, hc]
    simp only [Bool.not_false, Bool.or_eq_true, beq_iff_eq]
    left; omega
  · have hc := (G.inCups_iff hg x).mpr ⟨i, hi, hcf, h⟩
    have hiD : i ∉ D := fun h' => hD i h' hcf
    rw [hc]
    rcases h with h | h
    · have hs := sideIdx_leave G.vok (by omega) h
      unfold shown; rw [hs]
      simp only [Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨by omega, hiD⟩
    · have hs := sideIdx_enter G.vok hi h
      unfold shown; rw [hs]
      simp only [Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨by omega, by simpa using hiD⟩

theorem faceN'_mem {x : RItem} {g : ℕ} (h : x ∈ V.faceN' r g) : x ∈ V.faceN r g := by
  unfold faceN' startReading at h
  split at h
  · exact (List.mem_rotate).mp h
  · exact h

/-- **The new reading of a face started at the shift, with no cup of the face placed**, is the old reading with the
placed cups rotated by the shift. -/
theorem VisitGeom.tokRead_start (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) {D : Finset ℕ}
    (hD : ∀ j ∈ D, cf j ≠ g) :
    ((faceO r g).map (V.tokOld r D)).rotate (V.shift r (V.faceC r g) (faceO r g) (V.faceN r g)) =
      V.tokRead r D (V.faceN' r g) := by
  rw [← List.map_rotate, ← (G.spot g hg).1, List.map_map]
  unfold tokRead
  have hf : (V.faceN' r g).filter (V.shown r D) = (V.faceN' r g).filter (fun it => !inCups (V.faceC r g) it) :=
    List.filter_congr fun x hx => G.shown_start hg hD (faceN'_mem hx)
  rw [hf]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := List.mem_filter.mp hx
  exact (G.tok_unrename hg D (faceN'_mem hx₁) (by simpa using hx₂)).symm

/-! ## The block of a cup -/

/-- **The last visit of the block of the cup `i`**: the last visit, or the first visit of a placed cup after `i`;
the cups between are not placed. -/
theorem blockEnd {D : Finset ℕ} {i n : ℕ} (hi : i ∉ D) (hin : i + 1 < n) (hD : ∀ j ∈ D, j + 1 < n) :
    ∃ b, i < b ∧ b < n ∧ (b + 1 = n ∨ b ∈ D) ∧ blockStart D b = blockStart D i := by
  by_cases h : ∃ j ∈ D, i < j
  · classical
    let S := D.filter (i < ·)
    have hS : S.Nonempty := by obtain ⟨j, hj, hij⟩ := h; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hij⟩⟩
    set b := S.min' hS with hb
    have hbS : b ∈ S := Finset.min'_mem S hS
    obtain ⟨hbD, hib⟩ := Finset.mem_filter.mp hbS
    refine ⟨b, hib, by have := hD b hbD; omega, .inr hbD, ?_⟩
    rcases blockStart_after hi hib with e | e
    · exact e
    · exfalso
      rcases blockStart_cases D b with h0 | ⟨j, hj, hjb, ej⟩
      · omega
      · have hij : i < j := by omega
        have := Finset.min'_le S j (Finset.mem_filter.mpr ⟨hj, hij⟩)
        omega
  · push_neg at h
    refine ⟨n - 1, by omega, by omega, .inl (by omega), ?_⟩
    rcases blockStart_after hi (show i < n - 1 by omega) with e | e
    · exact e
    · exfalso
      rcases blockStart_cases D (n - 1) with h0 | ⟨j, hj, hjb, ej⟩
      · omega
      · have := h j hj; omega

/-! ## Readings with all their sides read -/

theorem tokRead_of_shown (D : Finset ℕ) {L : List RItem} (h : ∀ x ∈ L, V.shown r D x = true) :
    V.tokRead r D L = L.map (V.tokOf r D) := by
  unfold tokRead; rw [List.filter_eq_self.mpr h]

theorem tokOf_wordLen (D : Finset ℕ) {ws : WordProgram} {x : RItem}
    (hx : V.sideIdx r x ≠ none → (ws.word x.node).length = (ws.word V.PQ).length) :
    (ws.word (V.tokOf r D x).node).length = (ws.word x.node).length := by
  unfold tokOf
  rcases hs : V.sideIdx r x with _ | ⟨a, _ | _⟩
  · rfl
  · exact (hx (by rw [hs]; simp)).symm
  · exact (hx (by rw [hs]; simp)).symm

theorem tokOf_node (D : Finset ℕ) {x : RItem} (hx : V.sideIdx r x ≠ none → x.node = V.PQ) :
    (V.tokOf r D x).node = x.node := by
  unfold tokOf
  rcases hs : V.sideIdx r x with _ | ⟨a, _ | _⟩
  · rfl
  · exact (hx (by rw [hs]; simp)).symm
  · exact (hx (by rw [hs]; simp)).symm

end WBVisitKeys

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The cups lying in the faces before `k`. -/
def cupsBefore (cf : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (V.nVisits r)).filter fun j => j + 1 < V.nVisits r ∧ cf j < k

/-- The cups of the face `k` whose leaving side is read in `A`. -/
def placedIn (cf : ℕ → ℕ) (k : ℕ) (A : List RItem) : Finset ℕ :=
  (Finset.range (V.nVisits r)).filter fun j =>
    j + 1 < V.nVisits r ∧ cf j = k ∧ A.any fun x => x.ks == (V.leaveIt r j).ks

/-- **The readings between two faces**: the faces before `k` read their new readings with the placed cups, the others
their old readings with the far side of `κQ` renamed. -/
def trackRd (D : Finset ℕ) (k g : ℕ) : List RItem :=
  if g < k then V.tokRead r D (V.faceN r g) else (faceO r g).map (V.tokOld r D)

/-- **The readings in the face `k`**: the face `k` reads its new reading started at the last item when a cup wraps,
with the placed cups. -/
def midRd (D : Finset ℕ) (k g : ℕ) : List RItem :=
  if g < k then V.tokRead r D (V.faceN r g) else if g = k then V.tokRead r D (V.faceN' r k)
  else (faceO r g).map (V.tokOld r D)

/-- The number of letters of the string of the node of an item. -/
def lenIt (it : RItem) : ℕ := (r.program.word it.node).length

end WBVisitKeys

/-! ## Helpers on the readings -/

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}

theorem mem_faceN' {x : RItem} {g : ℕ} (h : x ∈ V.faceN r g) : x ∈ V.faceN' r g := by
  unfold faceN' startReading
  split
  · exact List.mem_rotate.mpr h
  · exact h

theorem nodup_faceN' {g : ℕ} (h : ((V.faceN r g).map RItem.ks).Nodup) : ((V.faceN' r g).map RItem.ks).Nodup := by
  unfold faceN' startReading
  split
  · rw [List.map_rotate]; exact List.nodup_rotate.mpr h
  · exact h

/-- An item of a new reading that is no side of a visit is an old item, below the base and not of `κQ`. -/
theorem VisitGeom.old_of_none (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) {x : RItem}
    (hx : x ∈ V.faceN r g) (hs : V.sideIdx r x = none) : x.key < V.b ∧ x ≠ ⟨V.kQ, some true, V.PQ⟩ := by
  have hn := G.npos
  rcases G.newClass g hg x hx with ⟨-, h1, h2⟩ | h0 | hl | ⟨i, hi, -, h | h⟩
  · exact ⟨h1, h2⟩
  · rw [sideIdx_enter G.vok hn h0] at hs; cases hs
  · rw [sideIdx_leave G.vok (by omega) hl] at hs; cases hs
  · rw [sideIdx_leave G.vok (by omega) h] at hs; cases hs
  · rw [sideIdx_enter G.vok hi h] at hs; cases hs

/-- An old item is not the far side of a block. -/
theorem VisitGeom.hold_new (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) {x : RItem}
    (hx : x ∈ V.faceN r g) (a : ℕ) : V.sideIdx r x = none → x ≠ ⟨V.tokKey r a, some true, V.PQ⟩ := by
  intro hs e
  obtain ⟨h1, h2⟩ := G.old_of_none hg hx hs
  rw [e] at h1 h2
  by_cases ha : a = 0
  · subst ha; exact h2 (by unfold tokKey; simp)
  · have := tokKey_ge (r := r) (V := V) ha; simp only at h1; omega

/-- A new reading of a face other than that of the cup `i` holds no side of the cup. -/
theorem VisitGeom.free_other (G : V.VisitGeom r cf) {g i : ℕ} (hg : g < r.faces.length) (hi : i + 1 < V.nVisits r)
    (hgi : g ≠ cf i) {x : RItem} (hx : x ∈ V.faceN r g) :
    x.ks ≠ (V.leaveIt r i).ks ∧ x.ks ≠ (V.enterIt r (i + 1)).ks := by
  have hn := G.npos
  constructor
  · intro e
    rcases G.newClass g hg x hx with ⟨hs, -, -⟩ | h0 | hl | ⟨j, hj, hcf, h | h⟩
    · rw [sideIdx_leave G.vok (by omega) e] at hs; cases hs
    · exact G.enter_ne_leave hn (by omega : i < V.nVisits r) (h0.symm.trans e)
    · have := G.leave_inj (by omega) (by omega : i < V.nVisits r) (hl.symm.trans e); omega
    · have := G.leave_inj (by omega) (by omega : i < V.nVisits r) (h.symm.trans e); subst this; exact hgi hcf.symm
    · exact G.enter_ne_leave hj (by omega : i < V.nVisits r) (h.symm.trans e)
  · intro e
    rcases G.newClass g hg x hx with ⟨hs, -, -⟩ | h0 | hl | ⟨j, hj, hcf, h | h⟩
    · rw [sideIdx_enter G.vok hi e] at hs; cases hs
    · have := G.enter_inj hn hi (h0.symm.trans e); omega
    · exact G.enter_ne_leave hi (by omega : V.nVisits r - 1 < V.nVisits r) (e.symm.trans hl)
    · exact G.enter_ne_leave hi (by omega : j < V.nVisits r) (e.symm.trans h)
    · have := G.enter_inj hj hi (h.symm.trans e); have : j = i := by omega
      subst this; exact hgi hcf.symm

/-- An old item, renamed with the cup `i` placed, is renamed as before up to the far side of the block of `i`. -/
theorem VisitGeom.tokOld_map (G : V.VisitGeom r cf) {g : ℕ} (hg : g < r.faces.length) {D : Finset ℕ} {i : ℕ}
    (hi : i ∉ D) (hin : i + 1 < V.nVisits r) :
    (faceO r g).map (V.tokOld r (insert i D)) =
      ((faceO r g).map (V.tokOld r D)).map (V.repTok r (blockStart D i) i) := by
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  refine tokOld_insert G.vok hi hin x ?_
  obtain ⟨hb, hq⟩ := G.oldClass g hg x hx
  by_cases ha : blockStart D i = 0
  · rw [ha]
    have hk : V.tokKey r 0 = V.kQ := by unfold tokKey; simp
    rw [hk]
    by_cases hxq : x.key = V.kQ
    · rcases hq hxq with h | h
      · left; rw [h]; simp
      · right; exact h
    · left; intro e; rw [e] at hxq; exact hxq rfl
  · left; intro e
    have := tokKey_ge (r := r) (V := V) ha
    rw [e] at hb; simp only at hb; omega

theorem VisitGeom.shown_of_cupsBefore (G : V.VisitGeom r cf) {g k : ℕ} (hg : g < r.faces.length) (hgk : g < k)
    {D : Finset ℕ} (hD : V.cupsBefore r cf k ⊆ D) {x : RItem} (hx : x ∈ V.faceN r g) : V.shown r D x = true := by
  have hn := G.npos
  rcases G.newClass g hg x hx with ⟨hs, -, -⟩ | h0 | hl | ⟨j, hj, hcf, h | h⟩
  · unfold shown; rw [hs]
  · unfold shown; rw [sideIdx_enter G.vok hn h0]; simp
  · unfold shown; rw [sideIdx_leave G.vok (by omega) hl]; simp only [Bool.or_eq_true, beq_iff_eq]; left; omega
  · have hjD : j ∈ D := hD (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj, by omega⟩)
    unfold shown; rw [sideIdx_leave G.vok (by omega) h]; simp [hjD]
  · have hjD : j ∈ D := hD (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj, by omega⟩)
    unfold shown; rw [sideIdx_enter G.vok hj h]; simp [hjD]

end WBVisitKeys


namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}

theorem mem_placedIn {k : ℕ} {A : List RItem} {j : ℕ} :
    j ∈ V.placedIn r cf k A ↔ j + 1 < V.nVisits r ∧ cf j = k ∧ ∃ x ∈ A, x.ks = (V.leaveIt r j).ks := by
  unfold placedIn
  simp only [Finset.mem_filter, Finset.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨-, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2, h3⟩

theorem mem_cupsBefore {k j : ℕ} : j ∈ V.cupsBefore r cf k ↔ j + 1 < V.nVisits r ∧ cf j < k := by
  unfold cupsBefore
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩

theorem placedIn_append (k : ℕ) (A L : List RItem) :
    V.placedIn r cf k (A ++ L) = V.placedIn r cf k A ∪ V.placedIn r cf k L := by
  ext j
  simp only [Finset.mem_union, mem_placedIn, List.mem_append]
  constructor
  · rintro ⟨h1, h2, x, hx | hx, e⟩
    · exact .inl ⟨h1, h2, x, hx, e⟩
    · exact .inr ⟨h1, h2, x, hx, e⟩
  · rintro (⟨h1, h2, x, hx, e⟩ | ⟨h1, h2, x, hx, e⟩)
    · exact ⟨h1, h2, x, .inl hx, e⟩
    · exact ⟨h1, h2, x, .inr hx, e⟩

theorem VisitGeom.placedIn_one (G : V.VisitGeom r cf) {k : ℕ} (hk : k < r.faces.length) {a : RItem}
    (ha : inCups (V.faceC r k) a = false) : V.placedIn r cf k [a] = ∅ := by
  ext j
  simp only [mem_placedIn, List.mem_singleton, exists_eq_left]
  refine iff_of_false ?_ (by simp)
  rintro ⟨h1, h2, e⟩
  have := (G.inCups_iff hk a).mpr ⟨j, h1, h2, .inl e⟩
  rw [ha] at this; cases this

theorem VisitGeom.placedIn_pair (G : V.VisitGeom r cf) {k i : ℕ} {a b : RItem} (hin : i + 1 < V.nVisits r)
    (hcf : cf i = k) (ha : a.ks = (V.leaveIt r i).ks) (hb : b.ks = (V.enterIt r (i + 1)).ks) :
    V.placedIn r cf k [a, b] = {i} := by
  ext j
  simp only [mem_placedIn, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, x, rfl | rfl, e⟩
    · exact G.leave_inj (by omega) (by omega) (ha.symm.trans e).symm
    · exact absurd (hb.symm.trans e) (G.enter_ne_leave hin (by omega))
  · rintro rfl; exact ⟨hin, hcf, a, .inl rfl, ha⟩

/-- **In a prefix of the new reading made of whole cups, every side is read** with the cups before the face and those
of the prefix placed. -/
theorem VisitGeom.shown_prefix (G : V.VisitGeom r cf) {k : ℕ} (hk : k < r.faces.length) {A : List RItem}
    (hA : ∀ x ∈ A, x ∈ V.faceN r k)
    (hAc : ∀ j, j + 1 < V.nVisits r → cf j = k → (∃ x ∈ A, x.ks = (V.enterIt r (j + 1)).ks) →
      ∃ x ∈ A, x.ks = (V.leaveIt r j).ks) :
    ∀ x ∈ A, V.shown r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) x = true := by
  intro x hx
  have hn := G.npos
  rcases G.newClass k hk x (hA x hx) with ⟨hs, -, -⟩ | h0 | hl | ⟨j, hj, hcf, h | h⟩
  · unfold shown; rw [hs]
  · unfold shown; rw [sideIdx_enter G.vok hn h0]; simp
  · unfold shown; rw [sideIdx_leave G.vok (by omega) hl]; simp only [Bool.or_eq_true, beq_iff_eq]; left; omega
  · have hjD : j ∈ V.cupsBefore r cf k ∪ V.placedIn r cf k A :=
      Finset.mem_union_right _ (mem_placedIn.mpr ⟨hj, hcf, x, hx, h⟩)
    unfold shown; rw [sideIdx_leave G.vok (by omega) h]; simp [hjD]
  · obtain ⟨y, hy, ey⟩ := hAc j hj hcf ⟨x, hx, h⟩
    have hjD : j ∈ V.cupsBefore r cf k ∪ V.placedIn r cf k A :=
      Finset.mem_union_right _ (mem_placedIn.mpr ⟨hj, hcf, y, hy, ey⟩)
    unfold shown; rw [sideIdx_enter G.vok hj h]; simp [hjD]

theorem tokOf_mem_tokRead {D : Finset ℕ} {L : List RItem} {x : RItem} (hx : x ∈ L) (hs : V.shown r D x = true) :
    V.tokOf r D x ∈ V.tokRead r D L :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)

theorem tokOf_leave {D : Finset ℕ} (G : V.VisitGeom r cf) {b : ℕ} (hb : b < V.nVisits r) {x : RItem}
    (hx : x.ks = (V.leaveIt r b).ks) : V.tokOf r D x = ⟨V.tokKey r (blockStart D b), some true, V.PQ⟩ := by
  unfold tokOf; rw [sideIdx_leave G.vok hb hx]

theorem shown_leave {D : Finset ℕ} (G : V.VisitGeom r cf) {b : ℕ} (hb : b < V.nVisits r) {x : RItem}
    (hx : x.ks = (V.leaveIt r b).ks) (h : b + 1 = V.nVisits r ∨ b ∈ D) : V.shown r D x = true := by
  unfold shown; rw [sideIdx_leave G.vok hb hx]
  rcases h with h | h <;> simp [h]

/-- **The far side of the block of a cup not placed is read in some face.** -/
theorem VisitGeom.locate (G : V.VisitGeom r cf) {k : ℕ} (hk : k < r.faces.length) {A : List RItem} {i : ℕ}
    (hi : i ∉ V.cupsBefore r cf k ∪ V.placedIn r cf k A) (hin : i + 1 < V.nVisits r) :
    ∃ g < r.faces.length, (⟨V.tokKey r (blockStart (V.cupsBefore r cf k ∪ V.placedIn r cf k A) i), some true, V.PQ⟩ :
      RItem) ∈ V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) k g := by
  set D := V.cupsBefore r cf k ∪ V.placedIn r cf k A with hD
  have hseams : ∀ j ∈ D, j + 1 < V.nVisits r := by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · exact (mem_cupsBefore.mp h).1
    · exact (mem_placedIn.mp h).1
  obtain ⟨b, hib, hbn, hbD, hbs⟩ := blockEnd hi hin hseams
  rw [← hbs]
  rcases hbD with hlast | hbD
  · obtain ⟨Y, hY, ⟨x, hx, ex⟩, hq⟩ := G.last
    have hbx : b = V.nVisits r - 1 := by omega
    subst hbx
    refine ⟨Y, hY, ?_⟩
    unfold midRd
    by_cases hYk : Y < k
    · rw [if_pos hYk, ← tokOf_leave (D := D) G (by omega) ex]
      exact tokOf_mem_tokRead hx (shown_leave G (by omega) ex (.inl (by omega)))
    · rw [if_neg hYk]
      by_cases hYe : Y = k
      · rw [if_pos hYe, ← tokOf_leave (D := D) G (by omega) ex]
        subst hYe
        exact tokOf_mem_tokRead (mem_faceN' hx) (shown_leave G (by omega) ex (.inl (by omega)))
      · rw [if_neg hYe]
        refine List.mem_map.mpr ⟨_, hq, ?_⟩
        unfold tokOld; rw [if_pos rfl]
  · have hbn' : b + 1 < V.nVisits r := hseams b hbD
    obtain ⟨x, hx, ex⟩ := G.sideMem b hbn'
    refine ⟨cf b, G.cf_lt b hbn', ?_⟩
    rw [← tokOf_leave (D := D) G (by omega) ex]
    unfold midRd
    rcases Finset.mem_union.mp hbD with hb | hb
    · have hlt := (mem_cupsBefore.mp hb).2
      rw [if_pos hlt]
      exact tokOf_mem_tokRead hx (shown_leave G (by omega) ex (.inr hbD))
    · have heq := (mem_placedIn.mp hb).2.1
      rw [if_neg (by omega), if_pos heq]
      rw [heq] at hx
      exact tokOf_mem_tokRead (mem_faceN' hx) (shown_leave G (by omega) ex (.inr hbD))

/-- **All the cups of a face lie in its new reading**: with them, the cups before the face become those before the
next face. -/
theorem VisitGeom.cupsBefore_succ (G : V.VisitGeom r cf) (k : ℕ) :
    V.cupsBefore r cf k ∪ V.placedIn r cf k (V.faceN' r k) = V.cupsBefore r cf (k + 1) := by
  ext j
  simp only [Finset.mem_union, mem_cupsBefore, mem_placedIn]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    by_cases h : cf j < k
    · exact .inl ⟨h1, h⟩
    · right
      have hcf : cf j = k := by omega
      obtain ⟨x, hx, e⟩ := G.sideMem j h1
      rw [hcf] at hx
      exact ⟨h1, hcf, x, mem_faceN' hx, e⟩

/-- **The readings after a cup of the face `k` placed**: as `VisitTrack.cup` writes them, they are those of the face
`k` with the cup placed. -/
theorem VisitGeom.midRd_insert (G : V.VisitGeom r cf) {k : ℕ} (hk : k < r.faces.length) {A rest : List RItem}
    {a b : RItem} {i : ℕ} (hN : V.faceN' r k = A ++ [a, b] ++ rest) (hin : i + 1 < V.nVisits r) (hcf : cf i = k)
    (ha : a.ks = (V.leaveIt r i).ks) (hb : b.ks = (V.enterIt r (i + 1)).ks)
    (hi : i ∉ V.cupsBefore r cf k ∪ V.placedIn r cf k A) :
    V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) k k =
      V.tokRead r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) A ++
        V.tokRead r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) rest ∧
    ∀ g < r.faces.length,
      (if g = k then
        (V.tokRead r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) A).map
            (V.repTok r (blockStart (V.cupsBefore r cf k ∪ V.placedIn r cf k A) i) i) ++
          [⟨V.tokKey r (blockStart (V.cupsBefore r cf k ∪ V.placedIn r cf k A) i), some true, V.PQ⟩,
            ⟨V.tokKey r (i + 1), some false, V.PQ⟩] ++
          (V.tokRead r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) rest).map
            (V.repTok r (blockStart (V.cupsBefore r cf k ∪ V.placedIn r cf k A) i) i)
        else (V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) k g).map
          (V.repTok r (blockStart (V.cupsBefore r cf k ∪ V.placedIn r cf k A) i) i)) =
        V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k (A ++ [a, b])) k g := by
  set D := V.cupsBefore r cf k ∪ V.placedIn r cf k A with hD
  have hD' : V.cupsBefore r cf k ∪ V.placedIn r cf k (A ++ [a, b]) = insert i D := by
    rw [placedIn_append, G.placedIn_pair hin hcf ha hb, hD]
    ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hD']
  have hnd := nodup_faceN' (G.nodupN k hk)
  rw [hN] at hnd
  have hfree : ∀ x ∈ A ++ rest, x.ks ≠ (V.leaveIt r i).ks ∧ x.ks ≠ (V.enterIt r (i + 1)).ks := by
    intro x hx
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append] at hnd
    have h1 := List.nodup_middle.mp hnd
    have hna := (List.nodup_cons.mp h1).1
    have h2 := List.nodup_middle.mp (List.nodup_cons.mp h1).2
    have hnb := (List.nodup_cons.mp h2).1
    have hxm : x.ks ∈ A.map RItem.ks ++ rest.map RItem.ks := by
      rw [← List.map_append]; exact List.mem_map_of_mem hx
    refine ⟨fun e => hna ?_, fun e => hnb ?_⟩
    · rw [ha, ← e]
      rcases List.mem_append.mp hxm with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · rw [hb, ← e]; exact hxm
  have hmemk : ∀ x ∈ A ++ rest, x ∈ V.faceN r k := fun x hx => faceN'_mem (by
    rw [hN]; rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h)
  have hIns := tokRead_insert G.vok hi hin (A := A) (B := rest) ha hb (fun x hx => (hfree x hx).1)
    (fun x hx => (hfree x hx).2) (fun x hx => G.hold_new hk (hmemk x hx) _)
  have hk' : V.midRd r D k k = V.tokRead r D (A ++ [a, b] ++ rest) := by
    unfold midRd; rw [if_neg (lt_irrefl k), if_pos rfl, hN]
  refine ⟨by rw [hk']; exact hIns.1, fun g hg => ?_⟩
  by_cases hgk : g = k
  · subst hgk
    rw [if_pos rfl]
    unfold midRd; rw [if_neg (lt_irrefl g), if_pos rfl, hN, hIns.2]
  · rw [if_neg hgk]
    unfold midRd
    by_cases hlt : g < k
    · rw [if_pos hlt, if_pos hlt]
      refine (tokRead_other G.vok hi hin (fun x hx => (G.free_other hg hin (by omega) hx).1)
        (fun x hx => (G.free_other hg hin (by omega) hx).2) (fun x hx => G.hold_new hg hx _)).symm
    · rw [if_neg hlt, if_neg hgk, if_neg hlt, if_neg hgk]
      exact (G.tokOld_map hg hi hin).symm

end WBVisitKeys

end SymPlGH.Paper.Section14Record
