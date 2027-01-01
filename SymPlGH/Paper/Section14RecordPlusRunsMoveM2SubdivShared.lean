module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBareRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivWrap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2MovedItems
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# The shared leaves of the subdivision (Lemma 14.8)

The subdivision of the view has the shared leaves of the view with the program of the subdivision
(`Record.m2SubProg`): its items are the items of the view, re-labelled, with the two sides of the crossing `K₀` by the
string `Y` of the pieces, and its new expressions place the cups of the pieces. The string `Y` lies above the pieces
only (`writePieces_reach`), and each piece is the node of a moved item or its dual, so a leaf below a new root lies
below the node of an item of the view (`m2Subdiv_sharedLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {K : RecordKit}

/-- **Two records with one program and the same roots up to new roots that lie above old ones** have the same
shared leaves. -/
theorem sharedLeaf_of_roots {rs vg : Record} {Y : ℕ} {Dn : List ℕ} (hp : vg.program = rs.program)
    (hi₁ : ∀ p ∈ Record.itemNodes vg, p ∈ Record.itemNodes rs)
    (hi₂ : ∀ p ∈ Record.itemNodes rs, p ∈ Record.itemNodes vg ∨ p = Y)
    (he₁ : ∀ p ∈ vg.exprs.flatMap ENode.portRoots, p ∈ rs.exprs.flatMap ENode.portRoots)
    (he₂ : ∀ p ∈ rs.exprs.flatMap ENode.portRoots, p ∈ vg.exprs.flatMap ENode.portRoots ∨ p ∈ Dn)
    (hY : ∀ q c o, rs.program.getD q .empty = .letter c o → ProgReach rs.program Y q →
      ∃ p ∈ Dn, ProgReach rs.program p q)
    (hD : ∀ p ∈ Dn, ∀ q c o, rs.program.getD q .empty = .letter c o → ProgReach rs.program p q →
      ∃ x ∈ Record.itemNodes vg, ProgReach rs.program x q)
    (q : ℕ) : Record.SharedLeaf K rs q ↔ Record.SharedLeaf K vg q := by
  refine sharedLeaf_congr_roots (by rw [hp]) fun ⟨c, o, hl, _⟩ => ?_
  rw [hp] at hl
  rw [hp]
  constructor
  · rintro ⟨p, hpr, hr⟩
    unfold Record.roots at hpr ⊢
    rcases List.mem_append.mp hpr with h | h
    · rcases hi₂ p h with h' | rfl
      · exact ⟨p, List.mem_append_left _ h', hr⟩
      · obtain ⟨p', hp', hr'⟩ := hY q c o hl hr
        obtain ⟨x, hx, hrx⟩ := hD p' hp' q c o hl hr'
        exact ⟨x, List.mem_append_left _ hx, hrx⟩
    · rcases he₂ p h with h' | h'
      · exact ⟨p, List.mem_append_right _ h', hr⟩
      · obtain ⟨x, hx, hrx⟩ := hD p h' q c o hl hr
        exact ⟨x, List.mem_append_left _ hx, hrx⟩
  · rintro ⟨p, hpr, hr⟩
    unfold Record.roots at hpr ⊢
    rcases List.mem_append.mp hpr with h | h
    · exact ⟨p, List.mem_append_left _ (hi₁ p h), hr⟩
    · exact ⟨p, List.mem_append_right _ (he₁ p h), hr⟩

/-! ## The string of the pieces lies above the pieces -/

theorem getD_writePiece_ext {ws : WordProgram} {ps : List (ℕ × Bool)} {s : WordProgram × ℕ}
    (h : ∃ more, ws = (ps.foldl writePiece s).1 ++ more) {i : ℕ} (hi : i < s.1.length) :
    ws.getD i .empty = s.1.getD i .empty := by
  obtain ⟨more, hm⟩ := h
  obtain ⟨m, hm'⟩ := foldl_writePiece_extends ps s
  rw [hm, hm', List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD]

theorem foldl_writePiece_reach {ws : WordProgram} : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ) (Dn : List ℕ),
    (∃ more, ws = (ps.foldl writePiece s).1 ++ more) →
    (∀ q, ProgReach ws s.2 q → (∃ a b, ws.getD q .empty = .cat a b) ∨ ∃ p ∈ Dn, ProgReach ws p q) →
    ∀ q, ProgReach ws (ps.foldl writePiece s).2 q →
      (∃ a b, ws.getD q .empty = .cat a b) ∨ ∃ p ∈ Dn ++ pieceNodesFrom s.1.length ps, ProgReach ws p q
  | [], s, Dn, _, h, q, hq => by simpa [pieceNodesFrom] using h q hq
  | x :: ps, s, Dn, hext, h, q, hq => by
    rw [List.foldl_cons] at hext hq
    by_cases hx : x.2 = true
    · have hw : writePiece s x = (s.1 ++ [.dual x.1, .cat s.2 s.1.length], s.1.length + 1) := by
        unfold writePiece; rw [if_pos hx]
      have hc : ws.getD (s.1.length + 1) .empty = .cat s.2 s.1.length := by
        rw [getD_writePiece_ext hext (by rw [hw]; simp)]
        rw [hw]; simp
      have ih := foldl_writePiece_reach ps (writePiece s x) (Dn ++ [s.1.length]) hext (by
        intro q' hq'
        rw [hw] at hq'
        rcases (progReach_cat_iff hc).mp hq' with rfl | h' | h'
        · exact .inl ⟨_, _, hc⟩
        · rcases h q' h' with h'' | ⟨p, hp, hr⟩
          · exact .inl h''
          · exact .inr ⟨p, List.mem_append_left _ hp, hr⟩
        · exact .inr ⟨s.1.length, by simp, h'⟩) q hq
      rcases ih with ih | ⟨p, hp, hr⟩
      · exact .inl ih
      · refine .inr ⟨p, ?_, hr⟩
        have hl : (writePiece s x).1.length = s.1.length + 2 := by rw [hw]; simp
        rw [hl] at hp
        simp only [pieceNodesFrom, if_pos hx]
        simpa [List.append_assoc] using hp
    · have hx' : x.2 = false := by simpa using hx
      have hw : writePiece s x = (s.1 ++ [.cat s.2 x.1], s.1.length) := by
        unfold writePiece; rw [if_neg hx]
      have hc : ws.getD s.1.length .empty = .cat s.2 x.1 := by
        rw [getD_writePiece_ext hext (by rw [hw]; simp)]
        rw [hw]; simp
      have ih := foldl_writePiece_reach ps (writePiece s x) (Dn ++ [x.1]) hext (by
        intro q' hq'
        rw [hw] at hq'
        rcases (progReach_cat_iff hc).mp hq' with rfl | h' | h'
        · exact .inl ⟨_, _, hc⟩
        · rcases h q' h' with h'' | ⟨p, hp, hr⟩
          · exact .inl h''
          · exact .inr ⟨p, List.mem_append_left _ hp, hr⟩
        · exact .inr ⟨x.1, by simp, h'⟩) q hq
      rcases ih with ih | ⟨p, hp, hr⟩
      · exact .inl ih
      · refine .inr ⟨p, ?_, hr⟩
        have hl : (writePiece s x).1.length = s.1.length + 1 := by rw [hw]; simp
        rw [hl] at hp
        simp only [pieceNodesFrom, if_neg hx]
        simpa [List.append_assoc] using hp

/-- **The string of the pieces lies above the pieces**: a node below it is a concatenation or lies below a piece. -/
theorem writePieces_reach {ws ws₀ : WordProgram} {ps : List (ℕ × Bool)} (hne : ps ≠ [])
    (hext : ∃ more, ws = (writePieces ws₀ ps).1 ++ more) (q : ℕ)
    (hq : ProgReach ws (writePieces ws₀ ps).2 q) :
    (∃ a b, ws.getD q .empty = .cat a b) ∨ ∃ p ∈ pieceNodes ws₀ ps, ProgReach ws p q := by
  obtain ⟨x, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact foldl_writePiece_reach ps (firstPiece ws₀ x) [(firstPiece ws₀ x).2] hext
    (fun q' hq' => .inr ⟨_, List.mem_singleton_self _, hq'⟩) q hq


/-! ## The items of the subdivision -/

theorem mem_raWrap {base moved : List RItem} {i ra na : ℕ} {x it : RItem}
    (h : it ∈ (if i = ra then base.take na ++ moved ++ [x] ++ base.drop na else base)) :
    it ∈ base ∨ (it ∈ moved ∨ it = x) := by
  split_ifs at h
  · simp only [List.mem_append, List.mem_singleton] at h
    rcases h with ((h | h) | h) | h
    · exact .inl (List.mem_of_mem_take h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (List.mem_of_mem_drop h)
  · exact .inl h

theorem mem_raWrap_base {base moved : List RItem} {i ra na : ℕ} {x it : RItem} (h : it ∈ base) :
    it ∈ (if i = ra then base.take na ++ moved ++ [x] ++ base.drop na else base) := by
  split_ifs
  · rw [← List.take_append_drop na base] at h
    simp only [List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | h
    · exact .inl (.inl (.inl h))
    · exact .inr h
  · exact h

theorem mem_raWrap_moved {base moved : List RItem} {ra na : ℕ} {x it : RItem} (h : it ∈ moved) :
    it ∈ (if ra = ra then base.take na ++ moved ++ [x] ++ base.drop na else base) := by
  rw [if_pos rfl]; simp [h]

theorem m2Entry_eq (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem) (K₀ Y i : ℕ) :
    m2Entry old Lb rc ra na nc moved K₀ Y i =
      if i = ra then (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i).take na ++ moved ++
          [⟨K₀, some false, Y⟩] ++ (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i).drop na
      else (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i) := rfl

/-- **An item of an entry of the subdivision** is an old item of the dart or of `rc`, a moved item or a side of
`K₀` by `Y`. -/
theorem mem_m2Entry_cases {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y i : ℕ} {it : RItem}
    (h : it ∈ m2Entry old Lb rc ra na nc moved K₀ Y i) : it ∈ old i ∨ it ∈ old rc ∨ it ∈ moved ∨ it.node = Y := by
  rw [m2Entry_eq] at h
  rcases mem_raWrap h with h | h | rfl
  · split_ifs at h with hi
    · subst hi
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | rfl) | h
      · exact .inl h
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inl (List.mem_of_mem_drop h))
    · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr rfl))

theorem mem_m2Entry_old {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y i : ℕ} {it : RItem}
    (h : it ∈ old i) : it ∈ m2Entry old Lb rc ra na nc moved K₀ Y i := by
  rw [m2Entry_eq]
  refine mem_raWrap_base ?_
  split_ifs with hi
  · subst hi; simp [h]
  · exact h

theorem mem_m2Entry_rc {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y : ℕ} {it : RItem}
    (h : it ∈ (old rc).drop nc) : it ∈ m2Entry old Lb rc ra na nc moved K₀ Y Lb := by
  rw [m2Entry_eq]
  refine mem_raWrap_base ?_
  rw [if_pos rfl]; simp [h]

theorem mem_m2Entry_moved {old : ℕ → List RItem} {Lb rc ra na nc : ℕ} {moved : List RItem} {K₀ Y : ℕ} {it : RItem}
    (h : it ∈ moved) : it ∈ m2Entry old Lb rc ra na nc moved K₀ Y ra := by
  rw [m2Entry_eq]; exact mem_raWrap_moved h

theorem mem_allItems_of_faceItems {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    {it : RItem} (h : it ∈ faceItems f i) : it ∈ r.allItems := by
  unfold faceItems at h
  rw [List.getD_eq_getElem?_getD] at h
  cases hh : f.2.1[f.1.idxOf i]? with
  | none => rw [hh] at h; simp at h
  | some l =>
    rw [hh] at h
    exact List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hh, h⟩⟩

theorem mem_m2Old {v : Record} {d : ℕ} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ v.faces) {i : ℕ} {it : RItem}
    (h : it ∈ v.m2Old d f i) : ∃ it₀ ∈ v.allItems, it₀.node = it.node := by
  unfold Record.m2Old at h
  obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp h
  exact ⟨it₀, mem_allItems_of_faceItems hf h₀, (relabel_node _ _ _).symm⟩

theorem cupChain_portRoots (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ),
    ∀ p ∈ (cupChain ws ps a i n).flatMap ENode.portRoots, p ∈ ps
  | [], _, _, _, p, hp => by simp [cupChain] at hp
  | x :: ps, a, i, n, p, hp => by
    simp only [cupChain, List.flatMap_cons, ENode.portRoots, List.mem_append, List.mem_singleton] at hp
    rcases hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (cupChain_portRoots ws ps _ _ _ p hp)

section Items

variable {v rs : Record} {d fa fW : ℕ} {A B : List ℕ} (hs : m2Subdiv v d = some rs)
  (F : M2SlotFacts v d fa fW A B)
include hs

theorem mem_allItems_m2Subdiv {g : ℕ} (hg : g < v.faces.length) {i : ℕ} (hi : i ∈ (v.faces[g]).1)
    (hk : v.graph.m2Keep (v.m2z d) i = true) {it : RItem} (h : it ∈ v.m2SubdivE d (v.faces[g]) i) :
    it ∈ rs.allItems :=
  (mem_allItems_reading rs it).mpr ⟨g, by rw [m2Subdiv_faces_length hs]; exact hg, by
    rw [m2Subdiv_faceReading hs hg]
    exact List.mem_flatMap.mpr ⟨i, List.mem_reverse.mpr (List.mem_filter.mpr ⟨hi, hk⟩), h⟩⟩

omit hs in
include F in
theorem M2SlotFacts.moved_allItems {it : RItem} (h : it ∈ intervalItems (v.m2Fz d)) : it ∈ v.allItems := by
  rw [← F.movedW] at h
  rcases List.mem_append.mp h with h | h
  · exact mem_allItems_of_faceItems (List.getElem_mem F.hfW) h
  · exact mem_allItems_of_faceItems (List.getElem_mem F.hfW) (List.mem_of_mem_take h)

variable (hps : intervalPieces (v.m2Fz d) ≠ [])
include F hps

/-- **An item of the subdivision has the node of an item of the view, or the node `Y`.** -/
theorem M2SlotFacts.items_sub {it : RItem} (h : it ∈ rs.allItems) :
    (∃ it₀ ∈ v.allItems, it₀.node = it.node) ∨ it.node = (v.m2Wy d).2 := by
  obtain ⟨g, hg, hit⟩ := (mem_allItems_reading rs it).mp h
  rw [m2Subdiv_faces_length hs] at hg
  rw [m2Subdiv_faceReading hs hg] at hit
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hit
  rw [M2SlotFacts.subE hps g hg] at hi
  rcases mem_m2Entry_cases hi with h | h | h | h
  · exact .inl (mem_m2Old (List.getElem_mem hg) h)
  · exact .inl (mem_m2Old (List.getElem_mem hg) h)
  · exact .inl ⟨it, F.moved_allItems h, rfl⟩
  · exact .inr h

/-- **An item of the view has its node in an item of the subdivision.** -/
theorem M2SlotFacts.items_sup {it₀ : RItem} (h : it₀ ∈ v.allItems) : ∃ it ∈ rs.allItems, it.node = it₀.node := by
  have hmoved : ∀ it ∈ intervalItems (v.m2Fz d), it ∈ rs.allItems := fun it hit =>
    mem_allItems_m2Subdiv hs F.hfa F.raIn F.raKeep (by rw [M2SlotFacts.subE hps fa F.hfa]; exact mem_m2Entry_moved hit)
  have hold : ∀ g (hg : g < v.faces.length) i, i ∈ (v.faces[g]).1 → v.graph.m2Keep (v.m2z d) i = true →
      it₀ ∈ faceItems (v.faces[g]) i → ∃ it ∈ rs.allItems, it.node = it₀.node := by
    intro g hg i hi hk hit
    refine ⟨relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys) it₀, mem_allItems_m2Subdiv hs hg hi hk ?_,
      relabel_node _ _ _⟩
    rw [M2SlotFacts.subE hps g hg]
    exact mem_m2Entry_old (List.mem_map_of_mem hit)
  obtain ⟨g, hg, hit⟩ := (mem_allItems_reading v it₀).mp h
  rw [List.getD_eq_getElem _ _ hg] at hit
  by_cases hgW : g = fW
  · subst hgW
    rw [F.readW] at hit
    obtain ⟨j, hj, hjt⟩ := List.mem_flatMap.mp hit
    rw [List.mem_reverse] at hj
    have hkeep : ∀ i ∈ A ++ v.graph.L (v.graph.R (v.m2z d)) :: B,
        i ∈ (v.faces[g]).1 ∧ v.graph.m2Keep (v.m2z d) i = true := by
      intro i hi
      rw [← F.filterW] at hi
      exact List.mem_filter.mp hi |>.imp_right (by simp)
    have hLb := hkeep _ (List.mem_append_right _ List.mem_cons_self)
    simp only [List.mem_append, List.mem_cons] at hj
    rcases hj with hj | rfl | rfl | rfl | hj
    · exact hold g hg j (hkeep j (List.mem_append_left _ hj)).1 (hkeep j (List.mem_append_left _ hj)).2 hjt
    · rw [← List.take_append_drop (v.stretchItems (v.graph.L (v.m2z d))).length
        (faceItems (v.faces[g]) (v.graph.R (v.graph.L (v.m2z d))))] at hjt
      rcases List.mem_append.mp hjt with hjt | hjt
      · exact ⟨it₀, hmoved it₀ (by rw [← F.movedW]; exact List.mem_append_right _ hjt), rfl⟩
      · refine ⟨relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys) it₀,
          mem_allItems_m2Subdiv hs hg hLb.1 hLb.2 ?_, relabel_node _ _ _⟩
        rw [M2SlotFacts.subE hps g hg]
        refine mem_m2Entry_rc ?_
        unfold Record.m2Old
        rw [← List.map_drop]
        exact List.mem_map_of_mem hjt
    · exact ⟨it₀, hmoved it₀ (by rw [← F.movedW]; exact List.mem_append_left _ hjt), rfl⟩
    · exact hold g hg _ hLb.1 hLb.2 hjt
    · exact hold g hg j (hkeep j (by simp [hj])).1 (hkeep j (by simp [hj])).2 hjt
  · obtain ⟨i, hi, hit'⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit
    exact hold g hg i hi (F.otherKeep g hg hgW i hi) hit'

end Items

section View

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The subdivision of the view has the shared leaves of the view with the program of the subdivision.** -/
theorem m2RotView_sharedLeaf {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) {rs : Record} (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (q : ℕ) :
    Record.SharedLeaf K rs q ↔ Record.SharedLeaf K (Record.m2SubProg (r.m2RotView ops d) rs) q := by
  obtain ⟨fa, fW, A₀, B₀, F, -, -⟩ := m2RotView_slotFacts_cut ops hM hC hK
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hRI := m2Relab_rerootItems Fv
  have hperm := R.m2Subdiv_view_crossings hu hI hS hs
  have hreadP := R.m2Subdiv_view_readouts hu hI hS hs
  have hcrR : ∀ p, (∃ κ, (κ, p) ∈ Record.crossingItems (v.m2Relab d)) ↔ ∃ κ, (κ, p) ∈ Record.crossingItems v := by
    intro p
    constructor
    · rintro ⟨κ, h⟩
      obtain ⟨y, hy, e⟩ := (hRI.crossings _).mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact ⟨y.1, hy⟩
    · rintro ⟨κ, h⟩
      exact ⟨_, (hRI.crossings _).mpr ⟨_, h, rfl⟩⟩
  have hrdR : ∀ p, (∃ κ e, (κ, p, e) ∈ Record.readoutItems (v.m2Relab d)) ↔
      ∃ κ e, (κ, p, e) ∈ Record.readoutItems v := by
    intro p
    constructor
    · rintro ⟨κ, e, h⟩
      obtain ⟨⟨y₁, y₂, y₃⟩, hy, e'⟩ := (hRI.readouts _).mp h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨-, rfl, rfl⟩ := e'
      exact ⟨y₁, _, hy⟩
    · rintro ⟨κ, e, h⟩
      exact ⟨_, _, (hRI.readouts _).mpr ⟨_, h, rfl⟩⟩
  have hrd : ∀ x, x ∈ Record.readoutItems rs ↔ x ∈ Record.readoutItems (v.m2Relab d) := fun x => hreadP.mem_iff
  by_cases hps : intervalPieces (v.m2Fz d) = []
  · have hpn : v.m2Pn d = [] := by unfold Record.m2Pn; rw [hps]; rfl
    have hexprs : rs.exprs = v.exprs := by rw [m2Subdiv_exprs hs, hpn]; simp [cupChain]
    rw [if_pos hps, List.nil_append] at hperm
    refine sharedLeaf_congr (r' := rs) (r := Record.m2SubProg v rs) rfl hexprs (fun p => ?_) q
    change p ∈ Record.itemNodes rs ↔ p ∈ Record.itemNodes v
    rw [mem_itemNodes, mem_itemNodes]
    refine or_congr ?_ (or_congr ((exists_congr fun κ => hperm.mem_iff).trans (hcrR p))
      ((exists_congr fun κ => exists_congr fun e => hrd _).trans (hrdR p)))
    constructor
    · intro h
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h
      obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading rs it).mp hit
      rw [m2Subdiv_faces_length hs] at hg
      rw [F.reading_bare hs hps hg, m2Relab_faceReading_map hg] at hg'
      obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hg'
      exact List.mem_map.mpr ⟨it₀, (mem_allItems_reading v it₀).mpr ⟨g, hg, by rwa [List.getD_eq_getElem _ _ hg]⟩,
        (relabel_node _ _ _).symm⟩
    · intro h
      obtain ⟨it₀, hit, rfl⟩ := List.mem_map.mp h
      obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading v it₀).mp hit
      rw [List.getD_eq_getElem _ _ hg] at hg'
      refine List.mem_map.mpr ⟨relabel v.keyBound ((v.m2Tx d).keys ++ (v.m2Tx' d).keys) it₀,
        (mem_allItems_reading rs _).mpr ⟨g, by rw [m2Subdiv_faces_length hs]; exact hg, ?_⟩, relabel_node _ _ _⟩
      rw [F.reading_bare hs hps hg, m2Relab_faceReading_map hg]
      exact List.mem_map_of_mem hg'
  · rw [if_neg hps] at hperm
    have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔
        (κ = 2 * v.keyBound ∧ p = (v.m2Wy d).2) ∨ (κ, p) ∈ Record.crossingItems (v.m2Relab d) := by
      intro κ p
      unfold Record.crossingItems
      rw [hperm.mem_iff]
      simp
    have hwy : v.m2Wy d = writePieces v.program (intervalPieces (v.m2Fz d)) := by
      unfold Record.m2Wy m2Write; rw [if_neg hps]
    obtain ⟨m₂, h₂⟩ := RTree.norm_grow
      (m2Merge (intervalPieces (v.m2Fz d)) (2 * v.keyBound) (v.m2Wy d).2 (v.m2Tx d) (v.m2Tx' d))
      ((v.m2Wy d).1, 2 * v.keyBound + 1)
    have hext' : (v.m2Nf d).2.1.1 = (v.m2Wy d).1 ++ m₂ := by unfold Record.m2Nf; exact h₂
    have hext : ∃ more, rs.program = (writePieces v.program (intervalPieces (v.m2Fz d))).1 ++ more :=
      ⟨m₂, by rw [m2Subdiv_program hs, hext', hwy]⟩
    refine sharedLeaf_of_roots (rs := rs) (vg := Record.m2SubProg v rs) (Y := (v.m2Wy d).2) (Dn := v.m2Pn d) rfl ?_ ?_ ?_ ?_ ?_ ?_ q
    · intro p h
      change p ∈ Record.itemNodes v at h
      rcases mem_itemNodes.mp h with h | h | h
      · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp h
        obtain ⟨it, hit, e⟩ := F.items_sup hs hps hit₀
        exact mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, hit, e⟩))
      · obtain ⟨κ, h'⟩ := (hcrR p).mpr h
        exact mem_itemNodes.mpr (.inr (.inl ⟨κ, (hcross _ _).mpr (.inr h')⟩))
      · obtain ⟨κ, e, h'⟩ := (hrdR p).mpr h
        exact mem_itemNodes.mpr (.inr (.inr ⟨κ, e, (hrd _).mpr h'⟩))
    · intro p h
      change p ∈ Record.itemNodes v ∨ p = (v.m2Wy d).2
      rcases mem_itemNodes.mp h with h | ⟨κ, h⟩ | ⟨κ, e, h⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h
        rcases F.items_sub hs hps hit with ⟨it₀, hit₀, e⟩ | e
        · exact .inl (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it₀, hit₀, e⟩)))
        · exact .inr e
      · rcases (hcross _ _).mp h with ⟨-, rfl⟩ | h
        · exact .inr rfl
        · exact .inl (mem_itemNodes.mpr (.inr (.inl ((hcrR p).mp ⟨κ, h⟩))))
      · exact .inl (mem_itemNodes.mpr (.inr (.inr ((hrdR p).mp ⟨κ, e, (hrd _).mp h⟩))))
    · intro p h
      change p ∈ v.exprs.flatMap ENode.portRoots at h
      rw [m2Subdiv_exprs hs, List.flatMap_append, List.flatMap_append]
      exact List.mem_append_left _ (List.mem_append_left _ h)
    · intro p h
      change p ∈ v.exprs.flatMap ENode.portRoots ∨ p ∈ v.m2Pn d
      rw [m2Subdiv_exprs hs, List.flatMap_append, List.flatMap_append] at h
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (cupChain_portRoots _ _ _ _ _ p h)
      · exact .inr (cupChain_portRoots _ _ _ _ _ p h)
    · intro q c o hl hr
      rcases writePieces_reach hps hext q (by rw [← hwy]; exact hr) with ⟨a, b, hab⟩ | ⟨p, hp, hr'⟩
      · rw [hl] at hab; cases hab
      · exact ⟨p, hp, hr'⟩
    · intro p hp q c o hl hr
      change ∃ x ∈ Record.itemNodes v, ProgReach rs.program x q
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hlen : (v.m2Pn d).length = (intervalPieces (v.m2Fz d)).length := length_pieceNodes _ _
      have hk' : k < (intervalPieces (v.m2Fz d)).length := by omega
      have hy : ((v.m2Pn d)[k], (intervalPieces (v.m2Fz d))[k]) ∈ (v.m2Pn d).zip (intervalPieces (v.m2Fz d)) :=
        List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩
      have hmp := Fv.moved_pieces F.relabId
      have hall : ∀ y ∈ intervalPieces (v.m2Fz d), y.1 ∈ Record.itemNodes v := by
        intro y hm
        rw [hmp] at hm
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hm
        exact mem_itemNodes.mpr (.inl (List.mem_map_of_mem (F.moved_allItems hit)))
      have hx : (intervalPieces (v.m2Fz d))[k].1 ∈ Record.itemNodes v := hall _ (List.getElem_mem hk')
      rcases pieceNodes_kinds v.program (intervalPieces (v.m2Fz d)) _ hy with ⟨-, e⟩ | ⟨-, -, hdual⟩
      · exact ⟨_, hx, by simp only at e; rw [← e]; exact hr⟩
      · simp only at hdual
        have hlt : (v.m2Pn d)[k] < (writePieces v.program (intervalPieces (v.m2Fz d))).1.length := by
          by_contra hn
          rw [List.getD_eq_default _ _ (by omega)] at hdual
          cases hdual
        obtain ⟨more, hm⟩ := hext
        have hd' : rs.program.getD (v.m2Pn d)[k] .empty = .dual (intervalPieces (v.m2Fz d))[k].1 := by
          rw [getD_of_ext hm hlt]; exact hdual
        have hne : q ≠ (v.m2Pn d)[k] := fun e => by rw [e, hd'] at hl; cases hl
        exact ⟨_, hx, (progReach_paid (.inr hd') hne).mp hr⟩

end View

end SymPlGH.Paper.Section14Record
