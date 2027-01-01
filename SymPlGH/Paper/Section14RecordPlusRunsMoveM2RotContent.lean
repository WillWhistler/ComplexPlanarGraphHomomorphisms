module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotSetup
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCoverNodes
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeShared
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvKeys
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# The rotation of the white face is a content rotated in its face (Lemma 14.8)

When the content of the white face around `z` is rotated (`m2Wrap`), the view of the rotated record
(`Record.m2RotView`) is, against the record with the grown program (`Record.m2RotGrow`), a content rotated in its face
(`Record.RotContent`) by the ports of the items read first, the rest the ports of the others (`m2Rot_rotContent`):
the program, the trees and the other faces stay, the white face is read from `R (L z)` on, its content is the rotation
of the old content (`Record.nodeTagged_rotate`), the five nodes of the rotation carry no local tensor
(`rotateNodes_noLegs`), the only new port is the node for the dual of the items read first, which reaches only what
these items reach (`pushAll_reach`), the old face is covered (`Record.ExtOK.face_cover`, `Record.tgtCover_nodeTagged`)
and each side is read at one interval of the face (`itemSlots_keyed`). So the runs of the diagram go over to the view
(`m2RotRuns_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Facts on lists and programs -/

/-- The nodes written for a string of items are no leaves. -/
theorem pushNodeS_not_letter {ws : WordProgram} {acc : Option ℕ} {p : ℕ} {inv : Bool} {q : ℕ}
    (h : ∀ c o, ws.getD q .empty ≠ .letter c o) : ∀ c o, (pushNodeS ws acc p inv).2.getD q .empty ≠ .letter c o := by
  intro c o
  have hsnoc : ∀ (more : WordProgram), (∀ n ∈ more, ∀ c o, n ≠ .letter c o) →
      (ws ++ more).getD q .empty ≠ .letter c o := by
    intro more hm
    rw [List.getD_eq_getElem?_getD]
    by_cases hq : q < ws.length
    · rw [List.getElem?_append_left hq, ← List.getD_eq_getElem?_getD]; exact h c o
    · rw [List.getElem?_append_right (by omega)]
      cases hk : more[q - ws.length]? with
      | none => simp
      | some n => simpa using hm n (List.mem_of_getElem? hk) c o
  rcases acc with _ | P <;> cases inv
  · exact h c o
  · exact hsnoc [.dual p] (by simp)
  · exact hsnoc [.cat p P] (by simp)
  · exact hsnoc [.dual p, .cat ws.length P] (by simp)

theorem pushAll_not_letter {ws : WordProgram} :
    ∀ (l : List (ℕ × Bool)) (q : ℕ), ws.length ≤ q → ∀ c o, (pushAll ws l).2.getD q .empty ≠ .letter c o
  | [], q, hq, c, o => by
      simp [pushAll, List.getD_eq_getElem?_getD, List.getElem?_eq_none hq]
  | x :: xs, q, hq, c, o => by
      show (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2.getD q .empty ≠ .letter c o
      exact pushNodeS_not_letter (fun c o => pushAll_not_letter xs q hq c o) c o

theorem getD_modify_of_ne {α : Type} (l : List α) (i j : ℕ) (g : α → α) (d : α) (h : j ≠ i) :
    (l.modify i g).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify_ne _ _ (Ne.symm h)]

theorem getD_modify_self {α : Type} (l : List α) (i : ℕ) (g : α → α) (d : α) (h : i < l.length) :
    (l.modify i g).getD i d = g (l[i]) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem h]; simp

variable {P : PlusData} {Cat : PlusCatalogue P}

/-- **Each side is read at one interval of a reading** whose items have distinct keys and sides. -/
theorem itemSlots_keyed (r : Record) : ∀ (l : List RItem), (l.map RItem.vacPair).Nodup → ∀ κ c : ℕ, ∃ b : ℕ,
    ∀ j k : ℕ, (Record.itemSlots Cat r l)[j]? = some (κ, c, k) → j = b + k
  | [], _, κ, c => ⟨0, fun j k h => by simp [Record.itemSlots] at h⟩
  | it :: l, hnd, κ, c => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨b, hb⟩ := itemSlots_keyed r l hnd.2 κ c
    have hblock : ∀ j k : ℕ, ((List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k))[j]? =
        some (κ, c, k) → it.key = κ ∧ it.sideCode = c ∧ j = k := by
      intro j k h
      rw [List.getElem?_map] at h
      by_cases hj : j < Record.itemLen Cat r it.node
      · rw [List.getElem?_range hj] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.1, h.2.2⟩
      · rw [List.getElem?_eq_none (by simpa using hj)] at h
        cases h
    have hside : ∀ {a a' : RItem}, a.key = a'.key → a.sideCode = a'.sideCode → a.vacPair = a'.vacPair := by
      intro a a' h1 h2
      simp only [RItem.vacPair, Prod.mk.injEq]
      refine ⟨h1, ?_⟩
      unfold RItem.sideCode at h2
      rcases ha : a.side with _ | _ | _ <;> rcases ha' : a'.side with _ | _ | _ <;> simp only [ha, ha'] at h2 <;>
        first | rfl | (simp [nearSide, farSide, readSide] at h2)
    have hrest : ∀ j k : ℕ, (Record.itemSlots Cat r l)[j]? = some (κ, c, k) → it.key = κ → it.sideCode = c → False := by
      intro j k h hk hc
      have hm := List.mem_of_getElem? h
      simp only [Record.itemSlots, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨it', hit', k', -, e1, e2, -⟩ := hm
      exact hnd.1 (List.mem_map.mpr ⟨it', hit', (hside (hk.trans e1.symm) (hc.trans e2.symm)).symm⟩)
    have hlen : (Record.itemSlots Cat r (it :: l)) =
        ((List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)) ++
          Record.itemSlots Cat r l := by simp [Record.itemSlots]
    by_cases hkc : it.key = κ ∧ it.sideCode = c
    · refine ⟨0, fun j k h => ?_⟩
      rw [hlen] at h
      by_cases hj : j < (List.range (Record.itemLen Cat r it.node)).length
      · rw [List.getElem?_append_left (by simpa using hj)] at h
        have := (hblock j k h).2.2; omega
      · rw [List.getElem?_append_right (by simpa using hj)] at h
        exact (hrest _ k h hkc.1 hkc.2).elim
    · refine ⟨Record.itemLen Cat r it.node + b, fun j k h => ?_⟩
      rw [hlen] at h
      by_cases hj : j < (List.range (Record.itemLen Cat r it.node)).length
      · rw [List.getElem?_append_left (by simpa using hj)] at h
        obtain ⟨e1, e2, -⟩ := hblock j k h
        exact (hkc ⟨e1, e2⟩).elim
      · rw [List.getElem?_append_right (by simpa using hj)] at h
        have := hb _ k (by simpa using h)
        simp at hj this; omega

/-- **The nodes of the rotation carry no local tensor.** -/
theorem rotateNodes_noLegs {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (t : Record) (fm : BVForm) (p k : ℕ) :
    ∀ e ∈ rotateNodes ops t fm p k, e.NoLegs := by
  intro e he
  unfold rotateNodes at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · cases fm.right <;> trivial
  · cases fm.left <;> trivial
  · trivial
  · trivial
  · trivial

/-! ## The rotation as a content rotated in its face -/

section Stage

variable (Cat) {K : RecordKit} {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The rotation of the white face is a content rotated in its face**, from the record with the grown program to
the view, by the ports of the items `T₁` read first, the rest the ports of the others `T₂`; the white face has the
items `T₁ T₂` before and `T₂ T₁` after, and the other faces keep their contents. -/
theorem m2Rot_rotContent (hrot : ops.rotInv = true) (hI : RunInv K r) (hFS : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hw : r.m2Wrap d = true)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hcv : FaceCover Cat K r) (hcovr : Record.Covered Cat K r) (hcovs : Record.Covered Cat K (r.m2RotGrow d)) :
    ∃ T₁ T₂ : List Item,
      Record.RotContent Cat K (r.m2RotGrow d) (r.m2RotView ops d) (r.m2WhiteIdx d)
        (Cat.ports (r.m2RotGrow d).program T₁) (Cat.ports (r.m2RotGrow d).program T₂) ∧
      (r.m2RotGrow d).exprLegs K (Record.faceContent (r.m2RotGrow d) (r.m2WhiteIdx d)) = some ([], T₁ ++ T₂) ∧
      (r.m2RotView ops d).exprLegs K (Record.faceContent (r.m2RotView ops d) (r.m2WhiteIdx d)) =
        some ([], T₂ ++ T₁) ∧
      ∀ f, f ≠ r.m2WhiteIdx d → (r.m2RotView ops d).exprLegs K (Record.faceContent (r.m2RotView ops d) f) =
        (r.m2RotGrow d).exprLegs K (Record.faceContent (r.m2RotGrow d) f) := by
  have hon' := m2RotStage_progOn (d := d) ops hI hon
  obtain ⟨fm, p, its, hfm, hfn, hfi, hget, hpeq, hp, hVprog, hVex, hVfaces, hVvt, hVst, -, hlegc, -, hwT, hT1, hT2,
    hlegV, -, hread⟩ := m2Rot_setup ops hrot hI hFS hK hdim PL MC hbank hon' hw
  set s := r.m2RotGrow d with hsdef
  set V := r.m2RotView ops d with hVdef
  set fi := r.m2WhiteIdx d
  set W := r.m2White d
  set n := r.exprs.length
  set T₁ := (its.take (r.m2RotPre d).length).flatten
  set T₂ := (its.drop (r.m2RotPre d).length).flatten
  have hl : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := m2RotItems_below hI
  obtain ⟨hB', ⟨more, hmore⟩, -, -⟩ := m2RotDual_spec hI.backward (m2RotItems_ne hw) hl
  have hsp : s.program = r.program ++ more := hmore
  have hEs : r.Extends s := ⟨⟨more, hsp⟩, ⟨[], by simp [hsdef, Record.m2RotGrow]⟩⟩
  have hTs : s.WellTyped K := wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ hEs
    (fun i h₁ h₂ => by simp [hsdef, Record.m2RotGrow] at h₂; omega)
  have hbelow : ∀ e ∈ s.exprs, e.NodesBelow s.program.length := fun e he =>
    ENode.nodesBelow_mono (by rw [hsp, List.length_append]; omega) e (hI.exprsBelow e he)
  have hEBs : s.ExprsBackward := hI.exprBackward
  have hBs : Backward s.program := hB'
  have hEV : s.Extends V := ⟨⟨[], by rw [hVprog]; simp [hsdef, Record.m2RotGrow]⟩, ⟨_, hVex⟩⟩
  have hErV : r.Extends V := ⟨⟨more, by rw [hVprog]; exact hmore⟩, ⟨_, hVex⟩⟩
  have hc0 : fm.node < n := (form_lt hI.toCore hfm).1
  obtain ⟨hfiL, -⟩ := m2White_get hw
  have hWfi : r.faces[fi] = W := by
    have := List.getElem?_eq_getElem hfiL; rw [hget] at this; exact (Option.some.inj this).symm
  -- the contents
  have hfcs : ∀ f, Record.faceContent s f = Record.faceContent r f := fun f => rfl
  have hfcO : ∀ f, f ≠ fi → Record.faceContent V f = Record.faceContent s f := by
    intro f hf
    unfold Record.faceContent; rw [hVfaces, getD_modify_of_ne _ _ _ _ _ hf]; rfl
  have hfcW : Record.faceContent V fi = n + 4 := by
    unfold Record.faceContent; rw [hVfaces, getD_modify_self _ _ _ _ hfiL]
  have hfcsW : Record.faceContent s fi = fm.node := by
    show (r.faces.getD fi ([], [], 0)).2.2 = fm.node
    rw [List.getD_eq_getElem _ _ hfiL, hWfi, hfn]
  have hcontent_lt : ∀ f, Record.faceContent s f < n := by
    intro f
    by_cases hf : f < r.faces.length
    · obtain ⟨its', hl', -⟩ := hI.contentItems _ (List.getElem_mem hf)
      have := Record.exprLegs_lt hl'
      show (r.faces.getD f ([], [], 0)).2.2 < n
      rw [List.getD_eq_getElem _ _ hf]; exact this
    · show (r.faces.getD f ([], [], 0)).2.2 < n
      rw [List.getD_eq_default _ _ (by omega)]
      show 0 < n; omega
  have hgrow : ∀ c < n, Record.nodeTagged Cat K V c = Record.nodeTagged Cat K s c := fun c hc =>
    nodeTagged_grow_same Cat K hCat hK hBs hTs hbelow hEBs hcovs hVprog ⟨_, hVex⟩ hc
  have hlsr : ∀ c < n, s.exprLegs K c = r.exprLegs K c := fun c hc =>
    exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) c hc
  have hlVr : ∀ c < n, V.exprLegs K c = r.exprLegs K c := fun c hc =>
    exprLegs_extend hK hErV hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) c hc
  have hlegs : s.exprLegs K fm.node = some ([], T₁ ++ T₂) := by rw [hlsr _ hc0]; exact hlegc
  -- the items of the white content
  obtain ⟨srcW, tgtW, heW, -, -, honW⟩ := hI.typed _ hc0
  rw [hlegc] at heW
  cases heW
  have hin : ∀ it ∈ T₁ ++ T₂, it.InProgram r.program := fun it hit => honW it (by simpa using hit)
  have hin₁ : ∀ it ∈ T₁, it.InProgram r.program := fun it hit => hin it (List.mem_append_left _ hit)
  have hT₁V : itemsWord V.program T₁ = itemsWord r.program T₁ := by
    rw [hVprog, show (r.m2RotDual d).2 = r.program ++ more from hmore]; exact itemsWord_append_prog _ _ _ hin₁
  have hneT : ∀ it ∈ T₁, it.word V.program ≠ [] := by
    intro it hit
    rw [hVprog, show (r.m2RotDual d).2 = r.program ++ more from hmore, Item.word_append _ _ _ (hin₁ it hit)]
    exact item_word_ne_m2r hI.wordsNonempty (hin₁ it hit)
  have hkk : ((r.m2RotDual d).2.word p).length = (itemsWord V.program T₁).length := by
    rw [hT₁V, hwT, length_dualWord']
  have hsplit : splitItems V.program ((r.m2RotDual d).2.word p).length (T₁ ++ T₂) = some (T₁, T₂) := by
    rw [hkk]; exact splitItems_of_append _ T₁ T₂ hneT
  -- the expansion of the white content
  obtain ⟨X, hX⟩ := Record.plusFrom_some (hWL _) (hOW _) hTs hcovs hlegs
  have hXs : Record.nodeTagged Cat K s fm.node = X := by unfold Record.nodeTagged; rw [hX]; rfl
  have hXV : (Cat.plusFrom V.program (Cat.legTag V.program) K (V.exprLegs K) 0 [] V.exprs).getD fm.node none =
      some X := by
    rw [plusFrom_extendOf hCat hK hBs hTs hbelow hEBs hcovs hEV hc0, hX]
    have e : extRen Cat s V = fun a => a := by
      funext a; show Cat.plusRen s.program V.program a = a; rw [hVprog]; exact plusRen_self Cat _ a
    rw [e]; simp [renameP_self]
  have hiV : n + 4 < V.exprs.length := by rw [hVex, List.length_append]; simp [rotateNodes, n]
  have heV : V.exprs[n + 4] = .rotate fm.node ((r.m2RotDual d).2.word p).length := by
    have : V.exprs[n + 4]? = some (.rotate fm.node ((r.m2RotDual d).2.word p).length) := by
      rw [hVex, List.getElem?_append_right (by simp [n])]; simp [rotateNodes, n]
    exact (List.getElem?_eq_some_iff.mp this).2
  obtain ⟨hrotT, -⟩ := nodeTagged_rotate Cat K V hiV heV (by omega) (by rw [hlVr _ hc0]; exact hlegc) hsplit hXV
  -- the readings
  have hslotsO : ∀ f, f ≠ fi → Record.readingSlots Cat V f = Record.readingSlots Cat s f := by
    intro f hf
    unfold Record.readingSlots Record.itemLen
    rw [hVfaces, getD_modify_of_ne _ _ _ _ _ hf, hVprog]
    rfl
  have hslots_s : Record.readingSlots Cat s fi = Record.itemSlots Cat s (r.m2RotPre d ++ r.m2RotPost d) := by
    rw [readingSlots_eq_itemSlots]
    show Record.itemSlots Cat s (Record.faceReading (r.faces.getD fi ([], [], 0))) = _
    rw [List.getD_eq_getElem _ _ hfiL, hWfi, m2White_reading]
  have hslots_V : Record.readingSlots Cat V fi = Record.itemSlots Cat s (r.m2RotPost d ++ r.m2RotPre d) := by
    rw [readingSlots_eq_itemSlots, hVfaces, getD_modify_self _ _ _ _ hfiL, hWfi, hread]
    unfold Record.itemSlots Record.itemLen
    rw [hVprog]
    rfl
  -- the letters of the items read first
  have hpre : ∀ it ∈ r.m2RotPre d ++ r.m2RotPost d, it.node < r.program.length := by
    intro it hit
    rw [← m2White_reading] at hit
    have hm := m2White_mem hw
    have hit' : it ∈ r.allItems := by
      unfold Record.faceReading at hit
      exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset hit⟩
    obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
    exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
  have hvt : s.rtrees = r.rtrees := rfl
  have hiw : ∀ l : List RItem, (∀ it ∈ l, it.node < r.program.length) → l.flatMap s.itemWord = l.flatMap r.itemWord := by
    intro l hl'
    exact List.flatMap_congr fun it hit => WBVisitKeys.itemWord_extend hvt hsp (hl' it hit)
  have hws : itemsWord s.program (T₁ ++ T₂) = (r.m2RotPre d ++ r.m2RotPost d).flatMap s.itemWord := by
    rw [hsp, itemsWord_append_prog _ _ _ hin, hiw _ hpre, List.flatMap_append]
    simp only [itemsWord, List.flatMap_append]
    rw [← itemsWord, ← itemsWord, hT1, hT2]
  have hneTs : ∀ it ∈ T₁, it.word s.program ≠ [] := by
    intro it hit
    rw [hsp, Item.word_append _ _ _ (hin₁ it hit)]
    exact item_word_ne_m2r hI.wordsNonempty (hin₁ it hit)
  have hT₁s : itemsWord s.program T₁ = itemsWord r.program T₁ := by rw [hsp]; exact itemsWord_append_prog _ _ _ hin₁
  have hsplit_s : splitItems s.program ((r.m2RotPre d).flatMap s.itemWord).length (T₁ ++ T₂) = some (T₁, T₂) := by
    rw [hiw _ (fun it hit => hpre it (List.mem_append_left _ hit)), ← hT1, ← hT₁s]
    exact splitItems_of_append _ T₁ T₂ hneTs
  have hins : ∀ it ∈ T₁ ++ T₂, it.InProgram s.program := by
    rw [hsp]; intro it hit
    have h0 := hin it hit
    cases it with
    | node i b => exact Nat.lt_of_lt_of_le h0 (by simp)
    | wire a => trivial
  obtain ⟨-, -, -, hpl₁, -⟩ := split_reading (Cat := Cat) s hins hws hsplit_s
  -- the legs of the local tensors
  obtain ⟨hleaf, hstarts, haux⟩ := markers_noLegs (Cat := Cat) (K := K) (r := s) (s := V) hK hBs hbelow
    (more := []) (by rw [hVprog, List.append_nil]; rfl) hVex (rotateNodes_noLegs ops _ fm p _)
  -- the cover of the white face
  have hgrowS : Record.ProgGrow r s := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hcs := (⟨hCat, hNew, hK, hI.growInv, hcovr, hgrowS⟩ : Record.ExtOK Cat K r s).face_cover hcv
  have hcover := hcs fi hfiL (T₁ ++ T₂) (by rw [hfcsW]; exact hlegs)
  rw [ports_append] at hcover
  -- the sides are intervals
  have hnd : ((r.m2RotPre d ++ r.m2RotPost d).map RItem.vacPair).Nodup := by
    rw [← m2White_reading]; exact vac_pairs_face hI.keyed (m2White_mem hw)
  -- the items of the faces
  have hall : (V.allItems).Perm s.allItems := by
    show ((V.faces).flatMap fun f => f.2.1.flatten).Perm (r.faces.flatMap fun f => f.2.1.flatten)
    rw [hVfaces, List.modify_eq_take_cons_drop hfiL]
    conv_rhs => rw [← List.take_append_drop fi r.faces, ← List.getElem_cons_drop hfiL]
    simp only [List.flatMap_append, List.flatMap_cons]
    exact List.Perm.append_left _ (List.Perm.append_right _ (List.rotate_perm _ _).flatten)
  have hcrV : Record.crossingItems V = Record.crossingItems s := by
    unfold Record.crossingItems Record.trees; rw [hVvt, hVst]; rfl
  have hroV : Record.readoutItems V = Record.readoutItems s := by
    unfold Record.readoutItems Record.trees; rw [hVvt, hVst]; rfl
  have hinvV : Record.crossingInvs V = Record.crossingInvs s := by
    unfold Record.crossingInvs Record.trees; rw [hVvt, hVst]; rfl
  have hitemN : ∀ x, x ∈ Record.itemNodes V ↔ x ∈ Record.itemNodes s := by
    intro x
    unfold Record.itemNodes
    rw [hcrV, hroV]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨it, hit, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨it, hall.subset hit, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
    · rintro ((⟨it, hit, rfl⟩ | h) | h)
      · exact .inl (.inl ⟨it, hall.symm.subset hit, rfl⟩)
      · exact .inl (.inr h)
      · exact .inr h
  -- the new port reaches only what the items read first reach
  set lI := (r.m2RotItems d).reverse.map fun x => (x.1, !x.2) with hlI
  have hlI' : ∀ x ∈ lI, x.1 < r.program.length := by
    intro x hx
    simp only [hlI, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hl y hy
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, (pushAll r.program lI).1 = some P₀ := by
    have hne : lI ≠ [] := by
      simp only [hlI, ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]; exact m2RotItems_ne hw
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]; exact ⟨_, rfl⟩
  have hpP : p = P₀ := by rw [hpeq]; show (pushAll r.program lI).1.getD 0 = P₀; rw [hP₀]; rfl
  have hshared : ∀ q < s.program.length, Record.SharedLeaf K V q ↔ Record.SharedLeaf K s q := by
    intro q _
    refine sharedLeaf_congr_roots (by rw [hVprog]; rfl) fun hbk => ?_
    obtain ⟨c, o, hco, -⟩ := hbk
    constructor
    · rintro ⟨p', hp', hr⟩
      rw [hVprog] at hr
      unfold Record.roots at hp' ⊢
      rw [hVex, List.flatMap_append] at hp'
      simp only [List.mem_append] at hp'
      rcases hp' with h1 | h1 | h1
      · exact ⟨p', List.mem_append_left _ ((hitemN p').mp h1), hr⟩
      · exact ⟨p', List.mem_append_right _ h1, hr⟩
      · rw [portRoots_rotateNodes ops _ fm p _ p' h1, hpP] at hr
        have hq : q < r.program.length := by
          by_contra hq
          exact pushAll_not_letter lI q (by omega) c o hco
        obtain ⟨x, hx, hrx⟩ := pushAll_reach hI.backward lI hlI' P₀ hP₀ q hq hr
        simp only [hlI, List.mem_map, List.mem_reverse] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [m2RotItems_eq, List.mem_map] at hy
        obtain ⟨it, hit, rfl⟩ := hy
        have hitA : it ∈ s.allItems := by
          have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
          unfold Record.faceReading at this
          exact List.mem_flatMap.mpr ⟨_, m2White_mem hw, (List.reverse_perm _).flatten.subset this⟩
        refine ⟨it.node, List.mem_append_left _ ?_, ?_⟩
        · unfold Record.itemNodes
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hitA, rfl⟩))
        · show ProgReach s.program it.node q
          rw [hsp]
          exact (progReach_append hI.backward more (hpre it (List.mem_append_left _ hit))).mpr hrx
    · rintro ⟨p', hp', hr⟩
      refine ⟨p', ?_, by rw [hVprog]; exact hr⟩
      unfold Record.roots at hp' ⊢
      rw [hVex, List.flatMap_append]
      simp only [List.mem_append] at hp' ⊢
      rcases hp' with h1 | h1
      · exact .inl ((hitemN p').mpr h1)
      · exact .inr (.inl h1)
  obtain ⟨hsrc, htl⟩ := Record.runSrc_nodeTagged_nil (hWL _) (hOW _) hTs hcovs hlegs
  rw [ports_append, pLen_append] at htl
  refine ⟨T₁, T₂, ⟨hVprog, hcrV, hroV, hinvV, by rw [hVfaces, List.length_modify]; rfl, hfiL,
    fun f hf => ?_, hslotsO, ?_, ?_, by rw [hfcsW]; exact hsrc, by rw [hfcsW]; exact htl, hleaf, hstarts, haux,
    hshared, hcover, fun q hq => ?_, fun κ c => ?_⟩, by rw [hfcsW]; exact hlegs, by rw [hfcW]; exact hlegV,
    fun f hf => ?_⟩
  · show Record.nodeTagged Cat K V (Record.faceContent V f) = Record.nodeTagged Cat K s (Record.faceContent s f)
    rw [hfcO f hf]; exact hgrow _ (hcontent_lt f)
  · show Record.nodeTagged Cat K V (Record.faceContent V fi) =
      Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) _ _
    rw [hfcW, hrotT, hfcsW, hXs, hVprog]
    rfl
  · rw [hslots_V, hslots_s, itemSlots_append, itemSlots_append, hpl₁, List.rotate_append_length_eq]
  · have := Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) hTs hcovs hq fm.node hlegs
    rw [ports_append, ← hfcsW] at this; exact this
  · rw [hslots_s]; exact itemSlots_keyed s _ hnd κ c
  · rw [hfcO f hf, hlVr _ (hcontent_lt f), hlsr _ (hcontent_lt f)]

end Stage

section Runs

variable (Cat) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The runs of the diagram go over to the view of the rotated record.** -/
theorem m2RotRuns_holds : M2RotRuns Cat Kt K letters decs PM ops := by
  intro hrot _ hdim PL MC hbank Dt _ _ st r nm d facts _ hCat hNew hK hWL hOW hw hcv hcovr hP'
  obtain ⟨T₁, T₂, h, -⟩ := m2Rot_rotContent Cat ops hrot facts.2.2.2.1 facts.2.2.2.2.1 hK hdim PL MC hbank
    facts.2.2.2.2.2.1 hw hCat hNew hWL hOW hcv hcovr hP'.covered
  exact h.plusRunInvW hP'.runs

end Runs

end SymPlGH.Paper.Section14Record
