module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShape
public import SymPlGH.Paper.Section14RecordMoveWBClearSpotEntries

/-!
# The unshaded bigon on records: the two faces of the merge read off the state (Theorem 14.10)

For a record describing an unmarked state with the invariant: the near side of the crossing directly above the corner
leaf of a black corner `k` ends the entry of `L (L k)`, and its far side follows the items of the stretch of `R k` in the
entry of `k` (`merge_near`, `merge_far`, for a given tree). At the dart `d` of a white bigon whose vertex has the root
crossing of the visit above the chain of the deleted `P`, these give the shape of the two faces of the merge
(`mergeContentShape_of_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-! ## Lists of faces and items -/

/-- **The face found by a dart** is the face holding it, when the faces hold disjoint darts. -/
theorem faces_findIdx_getD {β : Type} (d₀ : List ℕ × β) :
    ∀ l : List (List ℕ × β), (l.flatMap Prod.fst).Nodup → ∀ f ∈ l, ∀ j ∈ f.1,
      l.findIdx (fun g => decide (j ∈ g.1)) < l.length ∧ l.getD (l.findIdx fun g => decide (j ∈ g.1)) d₀ = f
  | [], _, f, hf, _, _ => absurd hf List.not_mem_nil
  | a :: l, hnd, f, hf, j, hj => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hf with rfl | hfl
    · simp [List.findIdx_cons, hj]
    · have hja : j ∉ a.1 := fun h => hnd.2.2 j h j (List.mem_flatMap.mpr ⟨f, hfl, hj⟩) rfl
      obtain ⟨h₁, h₂⟩ := faces_findIdx_getD d₀ l hnd.2.1 f hfl j hj
      simp only [List.findIdx_cons, hja, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      exact ⟨by omega, by simpa using h₂⟩

/-- A list of items with nonempty strings reading no legs is empty. -/
theorem items_nil_of_legs {ws : WordProgram} {nm : Naming} {l : List RItem} (hw : ∀ it ∈ l, ws.word it.node ≠ [])
    (h : readingLegs ws nm l = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons it l =>
    exfalso
    have h₁ : it.legs ws nm = [] := by
      simp only [readingLegs, List.flatMap_cons, List.append_eq_nil_iff] at h
      exact h.1
    have := length_names nm it.key it.sideCode 0 (ws.word it.node).length
    unfold RItem.legs at h₁
    rw [h₁] at this
    exact hw it List.mem_cons_self (List.eq_nil_of_length_eq_zero this.symm)

/-- **A face with two darts, one reading nothing**, reads the entry of the other. -/
theorem faceReading_two {f : List ℕ × List (List RItem) × ℕ} {x y : ℕ} (hf : f.1 = [x, y] ∨ f.1 = [y, x])
    (hxy : x ≠ y) (hlen : f.2.1.length = 2) (hy : faceItems f y = []) : Record.faceReading f = faceItems f x := by
  obtain ⟨E₀, E₁, hE⟩ : ∃ E₀ E₁, f.2.1 = [E₀, E₁] := by
    match h : f.2.1, hlen with
    | [E₀, E₁], _ => exact ⟨E₀, E₁, rfl⟩
  unfold Record.faceReading faceItems at *
  rw [hE] at hy ⊢
  rcases hf with hf | hf <;> rw [hf] at hy ⊢
  · have h1 : List.idxOf y [x, y] = 1 := by simp [List.idxOf_cons, hxy]
    have h0 : List.idxOf x [x, y] = 0 := by simp
    rw [h1] at hy
    rw [h0]
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hy ⊢
    simp [hy]
  · have h1 : List.idxOf x [y, x] = 1 := by simp [List.idxOf_cons, hxy.symm]
    have h0 : List.idxOf y [y, x] = 0 := by simp
    rw [h0] at hy
    rw [h1]
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hy ⊢
    simp [hy]

/-- A dart of a face of length two is its first dart or the next one. -/
theorem cycleList_two {p : Equiv.Perm Dt} {l : List Dt} (hc : IsCycleList p l) {d : Dt} (hd : d ∈ l)
    (hpp : p (p d) = d) : ∀ y ∈ l, y = d ∨ y = p d := by
  have hinv : p⁻¹ d = p d := by
    rw [Equiv.Perm.inv_eq_iff_eq, hpp]
  have key : ∀ n : ℤ, (p ^ n) d = d ∨ (p ^ n) d = p d := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl hpp
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr hinv
      · exact Or.inl (by simp)
  intro y hy
  obtain ⟨n, rfl⟩ := hc.sameCycle_of_mem hd hy
  exact key n

/-! ## The chain of the deleted `P` in the record -/

theorem pKey_wrapRoot (ρ : Option (ℕ × ℕ × Bool)) (k : ℕ) (body : RTree) :
    (wrapRoot ρ body).pKey ρ.isSome k = body.bodyChainKey k := by
  cases ρ <;> rfl

theorem cornerCrossing_chain (ρ : Option (ℕ × ℕ × Bool)) {body Ar : RTree} {rest : RForest}
    (hbody : body = .equality (.cons Ar rest) ∨ body = Ar) {κ p : ℕ} {inv : Bool} {k : ℕ}
    (hAr : Ar = .crossing κ p inv (.corner k)) : (wrapRoot ρ body).cornerCrossing k = some (κ, p, inv) := by
  subst hAr
  cases ρ <;> rcases hbody with rfl | rfl <;>
    simp [wrapRoot, RTree.cornerCrossing, RForest.cornerCrossing, RTree.isCornerOf]

theorem keys_chain {body Ar : RTree} {rest : RForest} (hbody : body = .equality (.cons Ar rest) ∨ body = Ar)
    {κ p : ℕ} {inv : Bool} {k : ℕ} (hAr : Ar = .crossing κ p inv (.corner k)) : κ ∈ body.keys := by
  subst hAr
  rcases hbody with rfl | rfl <;> simp [RTree.keys, RForest.keys]

theorem bodyChainKey_chain {body Ar : RTree} {rest : RForest} (hbody : body = .equality (.cons Ar rest) ∨ body = Ar)
    {k : ℕ} : (∀ κ p inv, Ar = .crossing κ p inv (.corner k) → body.bodyChainKey k = some κ) ∧
      (Ar = .corner k → body.bodyChainKey k = none) := by
  refine ⟨fun κ p inv hAr => ?_, fun hAr => ?_⟩ <;> subst hAr <;> rcases hbody with rfl | rfl <;>
    simp [RTree.bodyChainKey, RTree.chainKeyOf]

theorem forall₂_right_of_mem_mg {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, P a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab rest, a, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := forall₂_right_of_mem_mg rest h'
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_left_of_mem_mg' {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, P a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := forall₂_left_of_mem_mg' rest h'
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem roots_nodup_mg {D : Type} : ∀ l : List (VRec D),
    ((l.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2).Nodup → (l.map VRec.root).Nodup
  | [], _ => List.nodup_nil
  | v :: l, h => by
    simp only [List.map_cons, List.flatMap_cons, List.nodup_append, List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hv => ?_, roots_nodup_mg l h.2.1⟩
    obtain ⟨u, hu, hur⟩ := List.mem_map.mp hv
    exact h.2.2 v.root List.mem_cons_self v.root
      (List.mem_flatMap.mpr ⟨(u.root, u.ds), List.mem_map_of_mem hu, by simp [hur]⟩) rfl

/-- A stretch of a record with its key listed once is found by its key. -/
theorem lookup_of_mem_mg {β : Type} : ∀ {l : List (ℕ × β)}, (l.map Prod.fst).Nodup → ∀ {s : ℕ × β}, s ∈ l →
    l.lookup s.1 = some s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hnd, s, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h'
    · simp [List.lookup]
    · have hne : s.1 ≠ a.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem h')
      simp only [List.lookup]
      rw [show (s.1 == a.1) = false from by simpa using hne]
      exact lookup_of_mem_mg hnd.2 h'

/-- Two faces of a list with disjoint darts sharing a dart are at the same place. -/
theorem idx_eq_of_mem_mg {β : Type} {l : List (List ℕ × β)} (hnd : (l.flatMap Prod.fst).Nodup) {j k : ℕ}
    (hj : j < l.length) (hk : k < l.length) {x : ℕ} (hxj : x ∈ (l[j]).1) (hxk : x ∈ (l[k]).1) : j = k := by
  by_contra hne
  rw [List.nodup_flatMap] at hnd
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (List.pairwise_iff_getElem.mp hnd.2 j k hj hk h) hxj hxk
  · exact (List.pairwise_iff_getElem.mp hnd.2 k j hk hj h) hxk hxj

section Sides

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
  (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hS : StageInv K letters r)

include hD hS in
/-- A crossing directly above a corner leaf in a vertex tree: its node is written, and the tree has the contour of a
vertex of the state. -/
theorem merge_crossing {cn : ℕ} {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {κ p : ℕ} {inv : Bool}
    (hcc : w.2.cornerCrossing cn = some (κ, p, inv)) :
    p < r.program.length ∧ ∃ u ∈ st.verts, u.tree.items = (w.2.toCTree r.program nm).items := by
  obtain ⟨-, hnear, -⟩ := RTree.cornerCrossing_items r.program nm cn w.2 hcc
  have hp := (RTree.mem_ritems w.2 (hS.treesBelow w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))) _ hnear).2
  obtain ⟨vs, hvp, hvf⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨u, hu₀, -, hM⟩ := forall₂_mem_right_ex hvf hw
  exact ⟨hp, u, hvp.subset hu₀, hM.1.1⟩

include hD hu hS

/-- **The near side of the crossing above the corner leaf of `k` ends the entry of `L (L k)`.** -/
theorem merge_near {k : Dt} (hb : st.black k = true) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {κ p : ℕ} {inv : Bool}
    (hcc : w.2.cornerCrossing (st.cname k) = some (κ, p, inv)) :
    ∃ f ∈ r.faces, (e (st.S.left (st.S.left k))).val ∈ f.1 ∧ ∃ l, faceItems f (e (st.S.left (st.S.left k))).val = l ++ [⟨κ, some false, p⟩] := by
  obtain ⟨hp, u, hu₁, hit⟩ := merge_crossing hD hS hw hcc
  have hwp : r.program.word p ≠ [] := hS.wordsNonempty p hp
  have hpos : 0 < (crossWord r.program p inv).length := by
    rw [length_crossWord]; exact List.length_pos_of_ne_nil hwp
  obtain ⟨hnearS, -⟩ := corner_sides hu hu₁ hb hit hcc hpos
  have hbcol : st.C.faceColour (st.S.left (st.S.left k)) = false := by
    have : st.black (st.S.left k) = false := by rw [black_left, hb]; rfl
    exact this
  obtain ⟨f, hf, hbf, dsf, R, rd, hm, hc⟩ := spot_faceMatch hD hu hbcol
  obtain ⟨hnd, hlt, hlen⟩ := face_facts hS hf
  refine ⟨f, hf, hbf, ?_⟩
  have hent := faceMatch_entry e hm hc hnd hlt hlen hbf
  have hL : readingLegs r.program nm (faceItems f (e (st.S.left (st.S.left k))).val) =
      st.deco.fringeLegs (st.S.right (st.S.left (st.S.left k))) ++ itemLegs (st.seg (st.S.left k)) := by
    have h := congrArg itemLegs hent
    rw [itemLegs_map_inl, itemLegs_entry] at h
    rw [← h]
    show st.deco.fringeLegs (st.S.right (st.S.left (st.S.left k))) ++
      itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ (st.S.left (st.S.left k))))) = _
    rw [spot_right_facePerm_inv]
    simp
  have hseg := itemLegs_of_getLast hnearS
  have hne : itemLegs (st.seg (st.S.left k)) ≠ [] := by
    intro h; rw [h] at hseg; simp at hseg
  have hlast : (readingLegs r.program nm (faceItems f (e (st.S.left (st.S.left k))).val)).getLast? =
      some ((names nm κ nearSide 0 (crossWord r.program p inv).length).getLast?.getD 0) := by
    rw [hL, List.getLast?_append_of_ne_nil _ hne, hseg]
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  have hwr : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨-, hnear, -⟩ := RTree.cornerCrossing_items r.program nm _ w.2 hcc
  have hg : (⟨κ, some false, p⟩ : RItem) ∈ r.treeItems := List.mem_flatMap.mpr ⟨w.2, hwr, hnear⟩
  have hn : (names nm κ nearSide 0 (crossWord r.program p inv).length).getLast?.getD 0 ∈
      (⟨κ, some false, p⟩ : RItem).legs r.program nm := by
    have hne' : names nm κ nearSide 0 (crossWord r.program p inv).length ≠ [] := by
      intro h; have := length_names nm κ nearSide 0 (crossWord r.program p inv).length
      rw [h] at this; simp at this; omega
    obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne')
    rw [hm']
    have hmem := List.mem_of_getLast? hm'
    simp only [Option.getD_some]
    show m ∈ names nm κ nearSide 0 (r.program.word p).length
    rw [← length_crossWord r.program p inv]
    exact hmem
  have hl : ∀ it ∈ faceItems f (e (st.S.left (st.S.left k))).val, it ∈ r.treeItems := fun it h =>
    hS.itemsOfTrees it (mem_allItems hf hbf hnd hlen h)
  exact last_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) hl hg hn hlast

/-- **The far side of the crossing above the corner leaf of `k` follows the items of the stretch of `R k` in the
entry of `k`.** -/
theorem merge_far {k : Dt} (hb : st.black k = true) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) {κ p : ℕ} {inv : Bool}
    (hcc : w.2.cornerCrossing (st.cname k) = some (κ, p, inv)) :
    ∃ f ∈ r.faces, (e k).val ∈ f.1 ∧ ∃ l, (faceItems f (e k).val).drop (r.passNR (e k).val) = ⟨κ, some true, p⟩ :: l := by
  obtain ⟨hp, u, hu₁, hit⟩ := merge_crossing hD hS hw hcc
  have hwp : r.program.word p ≠ [] := hS.wordsNonempty p hp
  have hpos : 0 < (crossWord r.program p inv).length := by
    rw [length_crossWord]; exact List.length_pos_of_ne_nil hwp
  obtain ⟨-, hfarS⟩ := corner_sides hu hu₁ hb hit hcc hpos
  obtain ⟨f, hf, hkf, dsf, R, rd, hm, hc⟩ := spot_faceMatch hD hu (black_dart_white hb)
  obtain ⟨hnd, hlt, hlen⟩ := face_facts hS hf
  refine ⟨f, hf, hkf, ?_⟩
  have hent := faceMatch_entry e hm hc hnd hlt hlen hkf
  have hL : readingLegs r.program nm (faceItems f (e k).val) =
      st.deco.fringeLegs (st.S.right k) ++ itemLegs (st.seg (st.S.left⁻¹ k)) := by
    have h := congrArg itemLegs hent
    rw [itemLegs_map_inl, itemLegs_entry] at h
    rw [← h]
    show st.deco.fringeLegs (st.S.right k) ++ itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ k))) = _
    rw [spot_right_facePerm_inv]
  obtain ⟨t, ht⟩ := stretch_prefix hS hf hkf
  have hfit : ∀ g ∈ r.stretchOf (e (st.S.right k)).val, g.2.ReadoutsFit r.program := fun g hg =>
    hS.fit _ (stretchOf_trees _ g hg)
  have hR : readingLegs r.program nm (r.stretchItems (r.graph.R (e k).val)) = st.deco.fringeLegs (st.S.right k) := by
    rw [spot_R hD]
    show readingLegs r.program nm (intervalItems (r.stretchOf (e (st.S.right k)).val)) = _
    rw [readingLegs_intervalItems r.program nm _ hfit]
    exact (fringeLegs_of_matches r.program nm (hD.2.1.2.2.2.2.2.2.1 (st.S.right k))).symm
  have hLt : readingLegs r.program nm t = itemLegs (st.seg (st.S.left⁻¹ k)) := by
    rw [← ht] at hL
    unfold readingLegs at hL hR ⊢
    rw [List.flatMap_append] at hL
    rw [hR] at hL
    exact List.append_cancel_left hL
  have hdrop : (faceItems f (e k).val).drop (r.passNR (e k).val) = t := by
    rw [← ht]
    exact List.drop_left
  rw [hdrop]
  obtain ⟨rest, hrest⟩ := itemLegs_of_head hfarS
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts_stage hu hS hD
  have hwr : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨-, -, hfar⟩ := RTree.cornerCrossing_items r.program nm _ w.2 hcc
  have hg : (⟨κ, some true, p⟩ : RItem) ∈ r.treeItems := List.mem_flatMap.mpr ⟨w.2, hwr, hfar⟩
  have hl : ∀ it ∈ t, it ∈ r.treeItems := fun it h =>
    hS.itemsOfTrees it (mem_allItems hf hkf hnd hlen (by rw [← ht]; exact List.mem_append_right _ h))
  have hhd : (names nm κ farSide 0 (crossWord r.program p inv).length).head?.getD 0 = nm κ farSide 0 := by
    obtain ⟨m, hm'⟩ : ∃ m, (crossWord r.program p inv).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hm']
    simp [names, List.range_succ_eq_map]
  have hLg : readingLegs r.program nm t = nm (⟨κ, some true, p⟩ : RItem).key (⟨κ, some true, p⟩ : RItem).sideCode 0 ::
      rest := by
    rw [hLt, hrest, hhd]; rfl
  obtain ⟨l', hl'⟩ := head_of_legs r.program nm hTnd hTL (fun it h => (hTw it h).2) hl hg hLg
  exact ⟨l', hl'⟩


end Sides

end SymPlGH.Paper.Section14Record
