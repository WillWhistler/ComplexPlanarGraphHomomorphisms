module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapMeets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeJoins
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsFaces
public import SymPlGH.Paper.Section14RecordMoveM2InvRotView
public import SymPlGH.Paper.Section14RecordMoveWLPInvWords
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvItemWords
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvRecTrees

/-!
# The closings of the merge meet their bends (Theorem 14.10, `The diagram`)

`ReadTrack r t X T`: the target items `t` of a step of the merged content read the items `X` of the old readings,
and the occurrences in their ports stand at the sides of `X` or at the old occurrences of `T`
(`Record.SlotOcc`). It holds for the contents of the faces in the record with the grown program
(`ReadTrack.face`), and passes through the rotations, the juxtaposition and the closings of the merge
(`ReadTrack.rot`, `ReadTrack.append`, `ReadTrack.close`). A closing of the two sides of one crossing, read in
turn after the items `X₁`, meets its bend (`capMeets_track`): an occurrence in the closed ports stands at a side of
the crossing, and its letters are read by the bend, unchanged on the second half and from the other end on the first;
or it stands at an old occurrence and is chained to an inherited one. The bend reads the node of the crossing or its
appended dual (`CloseNode`, `closeNode_bend`), with the passage of the crossing (`itemInv_of_lookup`). The two
closings of the merge are instances: `S` against `c` (`capMeets_mg3`) and, at a dead root, its near side against its
far side (`capMeets_mg6`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

theorem qLen_pos {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q) :
    0 < Cat.qLen r.program (Cat.flatAddr r.program q) := by
  rw [itemLen_eq_qLen hq] at hpos; exact hpos

variable (Cat K) in
/-- **The letters of an old occurrence of the node `q` in a content of the diagram.** -/
def Record.SlotOld (r : Record) (q : ℕ) (g : ℕ → WPos) : Prop :=
  ∃ f X, Record.WBlockAt Cat K r q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
    g p = Record.wLetter Cat r q (.content f X) p

/-- The clause of `Record.SlotOcc` at one occurrence, the second case as an old occurrence. -/
theorem Record.SlotOcc.clause {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W S T) {q : ℕ} (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    {L R : List (ℕ × Bool)} {w : ℕ × Bool} (hW : W = L ++ w :: R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w) :
    (∃ κ c sd, Record.SideOcc Cat r q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
      S[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p)) ∨
    ∃ g, Record.SlotOld Cat K r q g ∧ ∀ p < Cat.qLen r.program (Cat.flatAddr r.program q),
      T[Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? = some (g p) := by
  rcases h.2.2 q hq hpos L w R hW kd hk with h1 | ⟨f, X, hX, hT⟩
  · exact .inl h1
  · refine .inr ⟨Record.wLetter Cat r q (.content f X), ⟨f, X, hX, fun _ _ => rfl⟩, fun p hp => ?_⟩
    rw [← occPos_itemLen hq]
    exact hT p (by rw [itemLen_eq_qLen hq]; exact hp)

/-- **A content of the record and its own target**: the old occurrences at the letters of its target are its
occurrences there. -/
theorem backRep_face {f : ℕ} {W : List (ℕ × Bool)} {q : ℕ} (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat r q) :
    BackRep (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) W
      (Cat.flatAddr r.program q)
      (OccAtO Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 (Cat.flatAddr r.program q))
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))
      (Record.SlotOld Cat K r q) := by
  apply BackRep.base
  intro L w R kd g _ _ hg hT
  obtain ⟨f', X, ⟨-, hX⟩, hgX⟩ := hg
  have hff : f' = f := by
    obtain ⟨p0, hp0⟩ : ∃ p0, p0 < Cat.qLen r.program (Cat.flatAddr r.program q) :=
      ⟨0, qLen_pos hq hpos⟩
    have h1 := hT p0 hp0
    rw [hgX p0 (by rw [itemLen_eq_qLen hq]; exact hp0), List.getElem?_map] at h1
    obtain ⟨z, -, he⟩ := Option.map_eq_some_iff.mp h1
    simp only [Record.wLetter, WPos.content.injEq] at he
    exact he.1.symm
  subst hff
  refine ⟨X, hX, hX, fun p hp => ?_⟩
  have h1 := hT p hp
  rw [hgX p (by rw [itemLen_eq_qLen hq]; exact hp), List.getElem?_map] at h1
  obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h1
  simp only [Record.wLetter, WPos.content.injEq] at he
  rw [hz, he.2]

/-! ## Passages of crossings -/

mutual
theorem RTree.invOf_of_crossingsKI : ∀ (t : RTree) {κ : ℕ} {v : Bool}, (κ, v) ∈ t.crossingsKI → t.keys.Nodup →
    t.invOf κ = some v
  | .equality cs, _, _, h, hn => RForest.invOf_of_crossingsKI cs h hn
  | .crossing k _ i c, κ, v, h, hn => by
    simp only [RTree.crossingsKI, List.mem_cons, Prod.mk.injEq] at h
    simp only [RTree.keys, List.nodup_cons] at hn
    simp only [RTree.invOf]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have ih := RTree.invOf_of_crossingsKI c h hn.2
      have hne : k ≠ κ := fun e => hn.1 (e ▸ RTree.crossingKeys_sub_keys c κ (RTree.invOf_some_mem κ c ih))
      simp [hne, ih]
  | .readout _ _ _ _, _, _, h, _ => by simp [RTree.crossingsKI] at h
  | .corner _, _, _, h, _ => by simp [RTree.crossingsKI] at h
theorem RForest.invOf_of_crossingsKI : ∀ (cs : RForest) {κ : ℕ} {v : Bool}, (κ, v) ∈ cs.crossingsKI →
    cs.keys.Nodup → cs.invOf κ = some v
  | .nil, _, _, h, _ => by simp [RForest.crossingsKI] at h
  | .cons t rest, κ, v, h, hn => by
    simp only [RForest.crossingsKI, List.mem_append] at h
    simp only [RForest.keys, List.nodup_append] at hn
    simp only [RForest.invOf]
    rcases h with h | h
    · rw [RTree.invOf_of_crossingsKI t h hn.1]; rfl
    · have ih := RForest.invOf_of_crossingsKI rest h hn.2.1
      cases ht : t.invOf κ with
      | none => simp [ih]
      | some b =>
        exfalso
        exact hn.2.2 κ (RTree.crossingKeys_sub_keys t κ (RTree.invOf_some_mem κ t ht)) κ
          (RForest.crossingKeys_sub_keys rest κ (RForest.invOf_some_mem κ rest ih)) rfl
end

/-- **The passage of the crossing of an item is the one its key has among the crossings.** -/
theorem itemInv_of_lookup (hk : (r.trees.flatMap RTree.keys).Nodup) {κ : ℕ} {v : Bool}
    (h : (Record.crossingInvs r).lookup κ = some v) (it : RItem) (hit : it.key = κ) : r.itemInv it = v := by
  have hm := mem_of_lookup h
  unfold Record.crossingInvs at hm
  obtain ⟨t, ht, hkv⟩ := List.mem_flatMap.mp hm
  have hnd : t.keys.Nodup := (List.nodup_flatMap.mp hk).1 t ht
  unfold Record.itemInv
  rw [hit]
  exact headD_invOf ht (RTree.invOf_of_crossingsKI t hkv hnd) hk

/-- Distinct nodes have distinct flattened addresses. -/
theorem flatAddr_eq_of_flatCat (hF : Cat.FlatCat) {ws : WordProgram} (hb : Backward ws) {i j : ℕ}
    (hi : i < ws.length) (hj : j < ws.length) (h : Cat.flatAddr ws i = Cat.flatAddr ws j) : i = j := by
  rcases lt_trichotomy i j with hl | rfl | hl
  · have := (hF ws hb i hi j hj).2.2 hl; omega
  · rfl
  · have := (hF ws hb j hj i hi).2.2 hl; omega

/-- **The port of the bend of a closing** has the occurrences of the side of the crossing that it continues. -/
theorem closeNode_portOccs (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws) {n : ℕ} {b : Bool} {p p₀ q : ℕ}
    (hc : CloseNode ws n b p p₀) (hq : q < n) (hql : q < ws.length) (hp₀ : p₀ < ws.length) (kd : ℕ × Bool)
    (hk : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, !b)) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p₀, true) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hn, hd⟩
  · exact hk
  · exact (portOccs_dual_node hF hB hp₀ hql (by omega) hd kd).mpr hk

theorem closeNode_itemLen {b : Bool} {n p p₀ : ℕ} (hB : Backward r.program) (hc : CloseNode r.program n b p p₀)
    (hp₀ : p₀ < r.program.length) : Record.itemLen Cat r p₀ = Record.itemLen Cat r p := by
  rcases hc with ⟨-, rfl⟩ | ⟨-, -, hd⟩
  · rfl
  · have hdi : r.program[p₀] = .dual p := Option.some.inj ((List.getElem?_eq_getElem hp₀).symm.trans hd)
    have hpp : p < p₀ := by have := hB p₀ hp₀; rw [hdi] at this; exact this
    unfold Record.itemLen
    rw [word_dual r.program p₀ hp₀ p hpp hdi, length_flatW_dualWord]

/-! ## Following the reading through the steps -/

variable (Cat K) in
/-- **The target items `t` read the items `X`**, their ports standing at the letters of `X` or at the old
occurrences of `T`. -/
structure ReadTrack (r : Record) (t : List Item) (X : List RItem) (T : List WPos) : Prop where
  word : itemsWord r.program t = X.flatMap r.itemWord
  prog : ∀ it ∈ t, it.InProgram r.program
  slots : Record.SlotOcc Cat K r (Cat.ports r.program t) (Record.itemSlots Cat r X) T

theorem ReadTrack.rot {t t' : List Item} {X Y : List RItem} {T : List WPos}
    {o : Option (List (ℕ × Bool) × List (ℕ × Bool))} (h : ReadTrack Cat K r t (X ++ Y) T)
    (hr : RotItems Cat r.program (X.flatMap r.itemWord).length t o t') (hn : o = none → X = []) :
    ReadTrack Cat K r t' (Y ++ X) (T.rotate (Cat.rotOLen r.program o)) ∧
      rotOPorts o (Cat.ports r.program t) = Cat.ports r.program t' := by
  obtain ⟨w', i', p', W₁, W₂, e, e', l, rl⟩ := rot_reading (Cat := Cat) r h.prog h.word hr hn
  have S := (show Record.SlotOcc Cat K r (W₁ ++ W₂) _ T by rw [← e]; exact h.slots).rotate
  rw [← e', l, itemSlots_rotate, ← l, ← rl] at S
  exact ⟨⟨w', i', S⟩, p'⟩

theorem ReadTrack.append {t₁ t₂ : List Item} {X₁ X₂ : List RItem} {T₁ T₂ : List WPos}
    (h₁ : ReadTrack Cat K r t₁ X₁ T₁) (h₂ : ReadTrack Cat K r t₂ X₂ T₂) :
    ReadTrack Cat K r (t₁ ++ t₂) (X₁ ++ X₂) (T₁ ++ T₂) := by
  refine ⟨?_, fun it hit => ?_, ?_⟩
  · have w1 := h₁.word
    have w2 := h₂.word
    simp only [itemsWord, List.flatMap_append] at w1 w2 ⊢
    rw [w1, w2]
  · rcases List.mem_append.mp hit with h | h
    · exact h₁.prog it h
    · exact h₂.prog it h
  · rw [ports_append_items, itemSlots_append]; exact h₁.slots.append h₂.slots

/-- **Through a closing of the two items `a b` after the items `X₁`.** -/
theorem ReadTrack.close {t t' : List Item} {X₁ X₂ : List RItem} {a b : RItem} {T : List WPos}
    {A B : List (ℕ × Bool)} {y : ℕ × Bool} (h : ReadTrack Cat K r t (X₁ ++ a :: b :: X₂) T)
    (hc : CloseItems Cat r.program (X₁.flatMap r.itemWord).length t (some (A, y, B)) t')
    (hab : ∀ p, y.1 = Cat.flatAddr r.program p → p < r.program.length →
      (r.itemWord a ++ r.itemWord b).length = 2 * (r.program.word p).length) :
    ReadTrack Cat K r t' (X₁ ++ X₂)
      (T.take (Cat.pLen r.program A) ++ T.drop (Cat.pLen r.program A + 2 * Cat.plen r.program y)) ∧
      ∃ M, Cat.ports r.program t = A ++ M ++ B ∧ Cat.pLen r.program M = 2 * Cat.plen r.program y ∧
        Cat.pLen r.program A = (Record.itemSlots Cat r X₁).length ∧
        A ++ B = Cat.ports r.program t' := by
  obtain ⟨M, hWM, hM⟩ := (closeItems_ports hc h.prog).1 _ rfl
  have hpt := (closeItems_ports hc h.prog).2
  obtain ⟨p₀, c₁, c₂, d₁, d₂, hp₀, hs1, hs2, hw, hA, hy, hB, ht'⟩ := hc
  simp only at hA hy hB hWM hM hpt
  obtain ⟨e1, -, wc₂, lA, -⟩ := split_reading (Cat := Cat) r h.prog (X := X₁) (Y := a :: b :: X₂)
    (by rw [h.word]) hs1
  rw [← hA] at lA
  have ic₂ : ∀ it ∈ c₂, it.InProgram r.program := fun it hit => h.prog it (by rw [e1]; simp [hit])
  have hlen := hab p₀ (by rw [hy]) hp₀
  have wc₂' : itemsWord r.program c₂ = ([a, b] ++ X₂).flatMap r.itemWord := by rw [wc₂]; simp
  obtain ⟨e2, -, wd₂, lM, lB⟩ := split_reading (Cat := Cat) r ic₂ wc₂' (by
    rw [show ([a, b].flatMap r.itemWord).length = 2 * (r.program.word p₀).length by simpa using hlen]; exact hs2)
  have hTl := h.slots.2.1.trans h.slots.1
  -- the letters
  have hSs : Record.SlotOcc Cat K r (A ++ M ++ B) (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)) T := by
    rw [← hWM]; exact h.slots
  have hl := (show Record.SlotOcc Cat K r (A ++ (M ++ B)) _ T by simpa only [List.append_assoc] using hSs).left
  have hr := hSs.right (W₁ := A ++ M) (W₂ := B)
  have hap := hl.append hr
  rw [pLen_append, hM] at hap
  have hS1 : (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).take (Cat.pLen r.program A) =
      Record.itemSlots Cat r X₁ := by
    rw [itemSlots_append, lA, List.take_left]
  have hS2 : (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).drop (Cat.pLen r.program A + 2 * Cat.plen r.program y) =
      Record.itemSlots Cat r X₂ := by
    have : Cat.pLen r.program A + 2 * Cat.plen r.program y =
        (Record.itemSlots Cat r X₁).length + (Record.itemSlots Cat r [a, b]).length := by
      have hMd : M = Cat.ports r.program d₁ := by
        have h' := hWM
        rw [e1, e2, ports_append_items, ports_append_items, hA, hB] at h'
        simp only [List.append_assoc] at h'
        exact (List.append_cancel_right (List.append_cancel_left h')).symm
      rw [lA, ← lM, ← hMd, hM]
    rw [this, show X₁ ++ a :: b :: X₂ = X₁ ++ ([a, b] ++ X₂) by simp, itemSlots_append, itemSlots_append,
      ← List.append_assoc, ← List.length_append, List.drop_left]
  rw [hS1, hS2, ← itemSlots_append] at hap
  refine ⟨⟨?_, fun it hit => ?_, ?_⟩, M, hWM, hM, lA, hpt⟩
  · rw [ht']; simp only [itemsWord, List.flatMap_append] at wd₂ ⊢
    have wc₁ : itemsWord r.program c₁ = X₁.flatMap r.itemWord := by
      obtain ⟨-, w1, -⟩ := split_reading (Cat := Cat) r h.prog (X := X₁) (Y := a :: b :: X₂) (by rw [h.word]) hs1
      exact w1
    simp only [itemsWord] at wc₁ ⊢; rw [wc₁, wd₂]
  · rw [ht'] at hit
    rcases List.mem_append.mp hit with h' | h'
    · exact h.prog it (by rw [e1]; simp [h'])
    · exact ic₂ it (by rw [e2]; simp [h'])
  · rw [ht', ports_append_items, ← hA, ← hB]; exact hap


theorem itemWord_side_length (κ p : ℕ) (b : Bool) :
    (r.itemWord ⟨κ, some b, p⟩).length = (r.program.word p).length := by
  unfold Record.itemWord
  cases b <;> simp [length_crossWord, WordNode.dualWord]

/-- The key of a crossing has its node only. -/
theorem crossing_key (hk : (r.trees.flatMap RTree.keys).Nodup) {κ p : ℕ} (hc : (κ, p) ∈ Record.crossingItems r) :
    ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) → p' = p := by
  rintro p' (h | ⟨d, h⟩)
  · exact (crossing_node_unique hk hc h).symm
  · exact (cross_read_disjoint hk hc h).elim

/-- **The bend of a closing of the two sides of a crossing**: the facts `capMeets_track` asks of it. -/
theorem closeNode_bend (hF : Cat.FlatCat) (hB : Backward r.program)
    {κ p p₀ q n : ℕ} {inv : Bool} (hcn : CloseNode r.program n inv p p₀) (hp₀ : p₀ < r.program.length) (hq : q < n) (hql : q < r.program.length)
    {c : ℕ} (hc : Record.sideDual r κ c = !inv) :
    (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p, Record.sideDual r κ c) →
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p₀, true)) ∧
    Cat.plen r.program (Cat.flatAddr r.program p₀, true) = Record.itemLen Cat r p ∧
    (∀ p', (Cat.flatAddr r.program p₀, true).1 = Cat.flatAddr r.program p' → p' < r.program.length →
      (r.program.word p').length = (r.program.word p).length) := by
  refine ⟨fun kd hkd => closeNode_portOccs hF hB hcn hq hql hp₀ kd (by rw [← hc]; exact hkd), ?_, ?_⟩
  · rw [plen_flatAddr_itemLen hp₀, closeNode_itemLen hB hcn hp₀]
  · intro p' he hp'
    have := flatAddr_eq_of_flatCat hF hB hp₀ hp' he
    subst this
    rcases hcn with ⟨-, rfl⟩ | ⟨-, -, hd⟩
    · rfl
    · have hdi : r.program[p₀] = .dual p := Option.some.inj ((List.getElem?_eq_getElem hp₀).symm.trans hd)
      have hpp : p < p₀ := by have := hB p₀ hp₀; rw [hdi] at this; exact this
      rw [word_dual r.program p₀ hp₀ p hpp hdi, length_dualWord]


/-- **The target of the content of a face in the grown record reads the reading of the face**, its ports at the
sides of the reading or at the old occurrences of its target. -/
theorem ReadTrack.face {letters : List ℕ} {r₀ r' : Record} (E : Record.ExtOK Cat K r₀ r')
    (hS : StageInv K letters r₀) (hc : FaceCover Cat K r₀) {f : ℕ} (hf : f < r₀.faces.length) {t : List Item}
    (h : r₀.exprLegs K (Record.faceContent r₀ f) = some ([], t)) :
    ReadTrack Cat K r' t (Record.faceReading (r₀.faces.getD f ([], [], 0)))
      ((tgtL (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f)) 0).map
        (WPos.content f)) := by
  obtain ⟨more, hm⟩ := E.grow.more
  have hin := Record.exprLegs_inProgram K r₀ hS.typed _ _ h
  have hin' : ∀ it ∈ t, it.InProgram r₀.program := fun it hit => hin it (List.mem_append_right _ hit)
  have hmem : r₀.faces.getD f ([], [], 0) ∈ r₀.faces := by
    rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
  have hrt : r'.rtrees = r₀.rtrees := by
    unfold Record.rtrees; rw [E.grow.vertexTrees, E.grow.stretches]
  refine ReadTrack.mk ?_ (fun it hit => by rw [hm]; exact Item.inProgram_append more (hin' it hit)) ?_
  · rw [hm, itemsWord_append_prog _ _ _ hin', Record.itemsWord_faceTarget hS hf h]
    refine List.flatMap_congr fun it hit => (itemWord_of_extends hrt hm ?_).symm
    exact allItems_node_lt_mg hS it (mem_allItems_of_reading_mg hmem hit)
  · have hc' := E.face_cover hc f (by rw [E.faces]; exact hf) t (by
      have hcf : Record.faceContent r' f = Record.faceContent r₀ f := by
        unfold Record.faceContent; rw [E.grow.faces]
      rw [hcf, exprLegs_extend E.kit (Record.ProgGrow.extends E.grow) E.inv.backward E.inv.exprsBelow
        (itemsOn_of_wellTyped E.inv.typed) _ (Record.exprLegs_lt h)]
      exact h)
    rw [readingSlots_eq_itemSlots, E.grow.faces] at hc'
    exact hc'

/-- **A content without source items in the grown record**: its expansion reads nothing at its source and as many
letters at its target as the ports of its target items. -/
theorem stepState_grow {letters : List ℕ} {r₀ r' : Record} (E : Record.ExtOK Cat K r₀ r')
    (hS : StageInv K letters r₀) (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program)
    (hcov : r₀.Covered Cat K) {c : ℕ} {t : List Item} (h : r₀.exprLegs K c = some ([], t)) :
    StepState (Cat := Cat) (ws := r'.program) (Record.nodeTagged Cat K r' c) (Cat.ports r'.program t) := by
  obtain ⟨h1, h2⟩ := Record.runSrc_nodeTagged_nil hl hold hS.typed hcov h
  have hin := Record.exprLegs_inProgram K r₀ hS.typed _ _ h
  rw [E.taggedAll c]
  refine ⟨by rw [runSrc_progRename E.ren]; exact h1, ?_⟩
  rw [length_tgtL, runTgt_progRename E.ren, ← length_tgtL, h2,
    PlusCatalogue.ports_ren (Record.ProgGrow.prog_ext E.cat E.inv E.grow) t
      (fun it hit => hin it (List.mem_append_right _ hit)), E.pLen]

/-- **A closing of the two sides of one crossing meets its bend** (see the head of the file). -/
theorem capMeets_track (x : CExpr P.R.signature) {Inh : OccBlock → Prop} {t t' : List Item} {X₁ X₂ : List RItem}
    {κ p q : ℕ} {sa sb : Option Bool} {A B : List (ℕ × Bool)} {y : ℕ × Bool} {T : List WPos}
    (h : ReadTrack Cat K r t (X₁ ++ ⟨κ, sa, p⟩ :: ⟨κ, sb, p⟩ :: X₂) T)
    (hc : CloseItems Cat r.program (X₁.flatMap r.itemWord).length t (some (A, y, B)) t')
    (hab : ∀ p', y.1 = Cat.flatAddr r.program p' → p' < r.program.length →
      (r.itemWord ⟨κ, sa, p⟩ ++ r.itemWord ⟨κ, sb, p⟩).length = 2 * (r.program.word p').length)
    (hp : p < r.program.length) (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q)
    (hback : BackRep (Cat := Cat) (ws := r.program) x (Cat.ports r.program t) (Cat.flatAddr r.program q) Inh T
      (Record.SlotOld Cat K r q))
    (hkey : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) → p' = p)
    (hdual : Record.sideDual r κ (RItem.sideCode ⟨κ, sa, p⟩) = !Record.sideDual r κ (RItem.sideCode ⟨κ, sb, p⟩))
    (hy : ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p, Record.sideDual r κ (RItem.sideCode ⟨κ, sb, p⟩)) →
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) y)
    (hyl : Cat.plen r.program y = Record.itemLen Cat r p) :
    CapMeets (Cat := Cat) (ws := r.program) x (some (A, y, B)) (Cat.ports r.program t) (Cat.flatAddr r.program q)
      Inh := by
  obtain ⟨-, M, hWM, hM, lA, -⟩ := h.close hc hab
  have hS := h.slots
  rw [hWM] at hback hS ⊢
  have hS₁ : ∀ k < Record.itemLen Cat r p,
      (Record.itemSlots Cat r (X₁ ++ ⟨κ, sa, p⟩ :: ⟨κ, sb, p⟩ :: X₂))[Cat.pLen r.program A + k]? =
        some (κ, RItem.sideCode ⟨κ, sa, p⟩, k) := by
    intro k hk; rw [lA]; exact itemSlots_getElem?_of_split Cat r X₁ ⟨κ, sa, p⟩ _ hk
  have hS₂ : ∀ k < Record.itemLen Cat r p,
      (Record.itemSlots Cat r (X₁ ++ ⟨κ, sa, p⟩ :: ⟨κ, sb, p⟩ :: X₂))[Cat.pLen r.program A +
        Record.itemLen Cat r p + k]? = some (κ, RItem.sideCode ⟨κ, sb, p⟩, k) := by
    intro k hk
    have e : X₁ ++ ⟨κ, sa, p⟩ :: ⟨κ, sb, p⟩ :: X₂ = (X₁ ++ [⟨κ, sa, p⟩]) ++ ⟨κ, sb, p⟩ :: X₂ := by simp
    have hl : (Record.itemSlots Cat r (X₁ ++ [⟨κ, sa, p⟩])).length =
        Cat.pLen r.program A + Record.itemLen Cat r p := by
      rw [itemSlots_append, List.length_append, ← lA]; simp [Record.itemSlots]
    rw [e, ← hl]; exact itemSlots_getElem?_of_split Cat r _ ⟨κ, sb, p⟩ _ hk
  exact capMeets_of_slots (Cat := Cat) x hp hq hpos
    (fun L w R hW _ kd hk => hS.clause hq hpos hW hk) hback (by rw [hM, hyl]) hS₁ hS₂ hkey hdual hy hyl


/-- **The first closing of the merge meets its bend**: the face beyond reads `U S V`, the disk `DP c post`, the
contents rotated by the letters of `U S` and of `DP`, juxtaposed and closed after the letters of `V U`. -/
theorem capMeets_mg3 (hF : Cat.FlatCat) (hB : Backward r.program) (hk : (r.trees.flatMap RTree.keys).Nodup)
    {xB xD : CExpr P.R.signature} {tB tD t₁ t₂ t₄ : List Item} {U V DP post : List RItem}
    {κ p q n p₀ : ℕ} {inv : Bool} {o₁ o₂ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {A B : List (ℕ × Bool)} {TB TD : List WPos}
    (hcross : (κ, p) ∈ Record.crossingItems r) (hinv : (Record.crossingInvs r).lookup κ = some inv)
    (rB : ReadTrack Cat K r tB (U ++ [⟨κ, some true, p⟩] ++ V) TB)
    (rD : ReadTrack Cat K r tD (DP ++ ⟨κ, some false, p⟩ :: post) TD)
    (bB : BackRep (Cat := Cat) (ws := r.program) xB (Cat.ports r.program tB) (Cat.flatAddr r.program q)
      (OccAtO Cat r.program xB 0 (Cat.flatAddr r.program q)) TB (Record.SlotOld Cat K r q))
    (bD : BackRep (Cat := Cat) (ws := r.program) xD (Cat.ports r.program tD) (Cat.flatAddr r.program q)
      (OccAtO Cat r.program xD 0 (Cat.flatAddr r.program q)) TD (Record.SlotOld Cat K r q))
    (sB : StepState (Cat := Cat) (ws := r.program) xB (Cat.ports r.program tB))
    (sD : StepState (Cat := Cat) (ws := r.program) xD (Cat.ports r.program tD))
    (h₁ : RotItems Cat r.program ((U ++ [(⟨κ, some true, p⟩ : RItem)]).flatMap r.itemWord).length tB o₁ t₁)
    (n₁ : o₁ = none → U ++ [(⟨κ, some true, p⟩ : RItem)] = [])
    (h₂ : RotItems Cat r.program (DP.flatMap r.itemWord).length tD o₂ t₂) (n₂ : o₂ = none → DP = [])
    (h₃ : CloseItems Cat r.program ((V ++ U).flatMap r.itemWord).length (t₁ ++ t₂)
      (some (A, (Cat.flatAddr r.program p₀, true), B)) t₄)
    (hcn : CloseNode r.program n inv p p₀) (hp₀ : p₀ < r.program.length) (hp : p < r.program.length)
    (hq : q < n) (hql : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q) :
    CapMeets (Cat := Cat) (ws := r.program) (mgT Cat r.program xB xD o₁ o₂)
      (some (A, (Cat.flatAddr r.program p₀, true), B))
      (rotOPorts o₁ (Cat.ports r.program tB) ++ rotOPorts o₂ (Cat.ports r.program tD)) (Cat.flatAddr r.program q)
      (MgInhT Cat r.program xB xD o₁ o₂ (Cat.flatAddr r.program q)) := by
  obtain ⟨r1, p1⟩ := ReadTrack.rot (X := U ++ [(⟨κ, some true, p⟩ : RItem)]) (Y := V) rB h₁ n₁
  obtain ⟨r2, p2⟩ := ReadTrack.rot (X := DP) (Y := ⟨κ, some false, p⟩ :: post) rD h₂ n₂
  have r12 := r1.append r2
  have e : V ++ (U ++ [(⟨κ, some true, p⟩ : RItem)]) ++ (⟨κ, some false, p⟩ :: post ++ DP) =
      (V ++ U) ++ ⟨κ, some true, p⟩ :: ⟨κ, some false, p⟩ :: (post ++ DP) := by simp
  rw [e] at r12
  have hback := merge_backT (o₁ := o₁) (o₂ := o₂) (qLen_pos hql hpos) sB sD
    (rotItems_ports h₁).1 (rotItems_ports h₂).1 (rB.slots.2.1.trans rB.slots.1) (rD.slots.2.1.trans rD.slots.1) bB bD
  rw [p1, p2, ← ports_append_items] at hback ⊢
  obtain ⟨hd0, hd1⟩ := sideDual_of_lookup hinv
  obtain ⟨hy, hyl, hab⟩ := closeNode_bend hF hB hcn hp₀ hq hql (κ := κ) (c := RItem.sideCode ⟨κ, some false, p⟩)
    (by simp only [RItem.sideCode, nearSide]; exact hd0)
  exact capMeets_track _ r12 h₃
    (fun p' h1 h2 => by rw [List.length_append, itemWord_side_length, itemWord_side_length, hab p' h1 h2]; omega)
    hp hql hpos hback (crossing_key hk hcross)
    (by simp only [RItem.sideCode, nearSide, farSide]; rw [hd0, hd1, Bool.not_not]) hy hyl

/-- **The closing of the dead root meets its bend**: after the five steps the target reads `U a b V'`, `a` and `b`
the near and far sides of the root crossing, closed after the letters of `U`. -/
theorem capMeets_mg6 (hF : Cat.FlatCat) (hB : Backward r.program) (hk : (r.trees.flatMap RTree.keys).Nodup)
    {x : CExpr P.R.signature} {Inh : OccBlock → Prop} {t₅ t₆ : List Item} {U V' : List RItem}
    {κ p q n p₀ : ℕ} {inv : Bool} {A B : List (ℕ × Bool)} {T : List WPos}
    (hcross : (κ, p) ∈ Record.crossingItems r) (hinv : (Record.crossingInvs r).lookup κ = some inv)
    (r5 : ReadTrack Cat K r t₅ (U ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: V') T)
    (b5 : BackRep (Cat := Cat) (ws := r.program) x (Cat.ports r.program t₅) (Cat.flatAddr r.program q) Inh T
      (Record.SlotOld Cat K r q))
    (h₆ : CloseItems Cat r.program (U.flatMap r.itemWord).length t₅
      (some (A, (Cat.flatAddr r.program p₀, true), B)) t₆)
    (hcn : CloseNode r.program n (!inv) p p₀) (hp₀ : p₀ < r.program.length) (hp : p < r.program.length)
    (hq : q < n) (hql : q < r.program.length) (hpos : 0 < Record.itemLen Cat r q) :
    CapMeets (Cat := Cat) (ws := r.program) x (some (A, (Cat.flatAddr r.program p₀, true), B))
      (Cat.ports r.program t₅) (Cat.flatAddr r.program q) Inh := by
  obtain ⟨hd0, hd1⟩ := sideDual_of_lookup hinv
  obtain ⟨hy, hyl, hab⟩ := closeNode_bend hF hB hcn hp₀ hq hql (κ := κ) (c := RItem.sideCode ⟨κ, some true, p⟩)
    (by simp only [RItem.sideCode, farSide, hd1, Bool.not_not])
  exact capMeets_track _ r5 h₆
    (fun p' h1 h2 => by rw [List.length_append, itemWord_side_length, itemWord_side_length, hab p' h1 h2]; omega)
    hp hql hpos b5 (crossing_key hk hcross)
    (by simp only [RItem.sideCode, nearSide, farSide, hd0, hd1]) hy hyl

end SymPlGH.Paper.Section14Record
