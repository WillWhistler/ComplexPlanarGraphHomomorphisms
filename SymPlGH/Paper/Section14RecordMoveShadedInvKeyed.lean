module

public import SymPlGH.Paper.Section14RecordMoveShadedInvItems
public import SymPlGH.Paper.Section14RecordMoveM2InvItemsNf
public import SymPlGH.Paper.Section14RecordMoveM2InvItemsNodup

/-!
# The shaded bigon on records: the items are keyed after the move (Lemma 14.9(a), proof of Lemma 14.23)

Before the steps of the normal forms the items of the readings after the shaded bigon are the old items of the other
faces (`Record.sbO`) and the items of the new entries of the merged face (`Record.sbB`). These are the old items but
those of the stretches `I` and `J` at the heads of the entries of `Q_y` and `P_x`, with the items of the two grafts,
which hold the items of `J I` again and the sides of the new crossings, with keys from `2b` on
(`Record.sb_pre_nodup`). Re-keyed they stay distinct (`Record.sb_rr_nodup`), and the steps of the normal forms, which
write fresh keys, keep them distinct (`applyAll_keySide_nodup`). With every item an item of a tree, the items after
the move are keyed (`Record.sb_itemsKeyed`, `Record.sbF_itemsKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Lists -/

theorem nodup_map_of_inj {α β γ : Type} (k : α → β) (g : α → γ) :
    ∀ l : List α, (l.map k).Nodup → (∀ a ∈ l, ∀ a' ∈ l, g a = g a' → k a = k a') → (l.map g).Nodup
  | [], _, _ => by simp
  | x :: l, h, hi => by
    rw [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨fun hm => ?_, nodup_map_of_inj k g l h.2 fun a ha a' ha' => hi a (List.mem_cons_of_mem _ ha) a'
      (List.mem_cons_of_mem _ ha')⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    exact h.1 (List.mem_map.mpr ⟨y, hy, (hi x List.mem_cons_self y (List.mem_cons_of_mem _ hy) e.symm).symm⟩)

theorem list_head_mid_last {α : Type} (l : List (List α)) (h : 2 ≤ l.length) :
    l = l.headD [] :: ((l.drop 1).dropLast ++ [l.getLastD []]) := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, l = a :: rest := by
    cases l with
    | nil => simp at h
    | cons a rest => exact ⟨a, rest, rfl⟩
  have hne : rest ≠ [] := by rintro rfl; simp at h
  obtain ⟨m, z, rfl⟩ := List.eq_nil_or_concat rest |>.resolve_left hne
  simp [List.getLastD]

theorem getLastD_rotate_succ_sb {α : Type} (l : List α) (i : ℕ) (hi : i < l.length) (dflt : α) :
    (l.rotate (i + 1)).getLastD dflt = l[i] := by
  have ht : (l.take (i + 1)).getLast? = some l[i] := by
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (show i + 1 ≤ l.length by omega),
      List.getElem?_take]
    simp [hi]
  rw [List.rotate_eq_drop_append_take (by omega)]
  simp [List.getLastD_eq_getLast?, List.getLast?_append, ht]

/-! ## Counting items of the grafts -/

/-- The items of the trees of the left side of a list of hanging trees. -/
def leftItems (fs : List (Bool × RTree)) : List RItem := (fs.filter fun f => !f.1).flatMap fun f => f.2.ritems

/-- The items of the trees of the right side of a list of hanging trees. -/
def rightItems (fs : List (Bool × RTree)) : List RItem := (fs.filter fun f => f.1).flatMap fun f => f.2.ritems

theorem leftRightItems_perm (fs : List (Bool × RTree)) : (leftItems fs ++ rightItems fs).Perm (stretchItemsOf fs) := by
  have h := (List.filter_append_perm (fun f : Bool × RTree => !f.1) fs).flatMap_right fun f => f.2.ritems
  rw [List.flatMap_append] at h
  simp only [Bool.not_not] at h
  exact h

theorem xgR_ksCount (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) (v : ℕ × Option Bool) (hv : v.1 ≠ key) :
    ksCount v (xgR key p fs).ritems = ksCount v (leftItems fs) := by
  have e : (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).ritems = leftItems fs := by
    simp [RTree.ritems, RForest.ritems_ofListS_eq, leftItems, List.flatMap_map]
  cases p with
  | some p =>
    simp only [xgR, RTree.ritems]
    rw [← e]
    simp only [ksCount, List.map_cons, List.map_append, List.count_cons, List.count_append, List.map_nil,
      List.count_nil, RItem.kside]
    have h1 : ((key, some false) == v) = false := by
      simp only [beq_eq_false_iff_ne]; intro h'; exact hv (by rw [← h'])
    have h2 : ((key, some true) == v) = false := by
      simp only [beq_eq_false_iff_ne]; intro h'; exact hv (by rw [← h'])
    simp [h1, h2, RTree.ritems]
  | none => rw [← e]; rfl

theorem ygR_ksCount (v : ℕ × Option Bool) : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    ks.length = ns.length → (∀ k ∈ ks, k ≠ v.1) → ksCount v (ygR fs ks ns).ritems = ksCount v (rightItems fs)
  | [], _, _, _, _ => by simp [ygR, rightItems, RTree.ritems, RForest.ritems, ksCount]
  | f :: fs, ks, ns, hl, hk => by
    unfold ygR
    split
    · next hf =>
      have ih := ygR_ksCount v fs ks ns hl hk
      have e : rightItems (f :: fs) = f.2.ritems ++ rightItems fs := by simp [rightItems, hf]
      simp only [RTree.ritems, RForest.ritems, List.append_nil, e, ksCount_append, ih]
    · next hf =>
      have e : rightItems (f :: fs) = rightItems fs := by simp [rightItems, hf]
      rw [e]
      have hl' : ks.tail.length = ns.tail.length := by simp [hl]
      have ih := ygR_ksCount v fs ks.tail ns.tail hl' (fun k hk' => hk k (List.mem_of_mem_tail hk'))
      split
      · next p hp =>
        obtain ⟨k₀, ks', rfl⟩ : ∃ k₀ ks', ks = k₀ :: ks' := by
          cases ks with
          | nil => cases ns with
            | nil => simp at hp
            | cons _ _ => simp at hl
          | cons k₀ ks' => exact ⟨k₀, ks', rfl⟩
        have hk₀ := hk k₀ List.mem_cons_self
        simp only [List.tail_cons] at ih
        simp only [RTree.ritems, List.headD_cons, List.tail_cons, ksCount, List.map_cons, List.map_append,
          List.count_cons, List.count_append, List.map_nil, List.count_nil, RItem.kside] at ih ⊢
        have h1 : ((k₀, some false) == v) = false := by
          simp only [beq_eq_false_iff_ne]; intro h'; exact hk₀ (by rw [← h'])
        have h2 : ((k₀, some true) == v) = false := by
          simp only [beq_eq_false_iff_ne]; intro h'; exact hk₀ (by rw [← h'])
        simp [h1, h2, ih]
      · exact ih

/-! ## The items before the steps -/

namespace Record

variable {r : Record} {d : ℕ}

/-- The old items of the faces other than the two faces across the bigon. -/
def sbO (r : Record) (d : ℕ) : List RItem :=
  (((List.range r.faces.length).filter fun i => decide (i ≠ Section14Record.faceOf r (r.graph.sbQ d) ∧
    i ≠ Section14Record.faceOf r (r.graph.sbP d))).map fun i => r.faces.getD i ([], [], 0)).flatMap
      fun f => f.2.1.flatten

/-- The items of the new entries of the merged face, before the renaming. -/
def sbB (r : Record) (d : ℕ) : List RItem :=
  ((r.sbE₁' d :: ((r.sbG₁ d).2.1.drop 1).dropLast) ++ (r.sbE₂' d :: ((r.sbG₂ d).2.1.drop 1).dropLast)).flatten

theorem key_lt_allItems' {it : RItem} (h : it ∈ r.allItems) : it.key < r.sbKeyBound := by
  have := le_foldr_max_sh ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)) it.key
    (List.mem_append_right _ (List.mem_map.mpr ⟨it, h, rfl⟩))
  unfold Record.sbKeyBound
  omega

theorem map_flatten_sublist {α β : Type} {f g : α → List β} (hfg : ∀ x, (f x).Sublist (g x)) :
    ∀ L : List α, ((L.map f).flatten).Sublist ((L.map g).flatten)
  | [] => List.Sublist.slnil
  | x :: L => by simp only [List.map_cons, List.flatten_cons]; exact (hfg x).append (map_flatten_sublist hfg L)

theorem RItem.reroot_cases_sb (b : ℕ) (keys : List ℕ) (it : RItem) :
    it.reroot b keys = it ∨ (it.key ∈ keys ∧ ∃ s, it.side = some s ∧ (it.reroot b keys).key = b + it.key ∧
      (it.reroot b keys).side = some (!s)) := by
  unfold RItem.reroot
  split
  · next hk =>
    split
    · next s hs => exact Or.inr ⟨hk, s, hs, rfl, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

section Shape

variable (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d) (hd : d < r.graph.count)
  (hFd : r.graph.F d < r.graph.count)
  (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)

include hFS hd hFd in
omit hI h in
/-- The darts of the bigon are darts. -/
theorem sbE_lt : r.graph.sbE₁ d < r.graph.count ∧ r.graph.sbE₂ d < r.graph.count := by
  unfold DartCode.sbE₂ DartCode.sbE₁
  by_cases hs : r.graph.shore.getD d false = true
  · simp only [hs, ↓reduceIte, hFS.FF]; exact ⟨hFd, hd⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact ⟨hd, hFd⟩

include hI hRR in
omit h in
/-- **The entry of a corner, the last of its face listed to end at it, starts with the stretch of the bigon's dart.** -/
theorem sb_last_entry (f : List ℕ × List (List RItem) × ℕ) (hf : f ∈ r.faces) (c e : ℕ) (hc : c ∈ f.1)
    (hce : c = r.graph.R e) (he : e < r.graph.count) :
    (f.2.1.rotate (f.1.idxOf c + 1)).getLastD [] =
      r.stretchItems e ++ ((f.2.1.rotate (f.1.idxOf c + 1)).getLastD []).drop (r.stretchItems e).length := by
  have hl : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hi : f.1.idxOf c < f.1.length := List.idxOf_lt_length_of_mem hc
  rw [getLastD_rotate_succ_sb _ _ (by omega)]
  have hp : (f.1[f.1.idxOf c], f.2.1[f.1.idxOf c]'(by omega)) ∈ f.1.zip f.2.1 := by
    have : (f.1.zip f.2.1)[f.1.idxOf c]'(by simp; omega) = (f.1[f.1.idxOf c], f.2.1[f.1.idxOf c]'(by omega)) := by
      simp
    rw [← this]; exact List.getElem_mem _
  have hs := hI.entriesStart f hf _ hp
  simp only [List.getElem_idxOf] at hs
  have hR : r.graph.right.getD c 0 = e := by
    rw [hce]; exact (hRR e he).2
  rw [hR] at hs
  obtain ⟨T, hT⟩ := hs
  rw [← hT]; simp

include hI hFS hd hFd hRR in
omit h in
/-- **The items before the steps, counted**: with the items of `I` and `J`, those of the other faces and of the new
entries are the old items with those of the two grafts. -/
theorem sb_pre_count (v : ℕ × Option Bool) :
    ksCount v (sbO r d ++ sbB r d) + ksCount v (stretchItemsOf (r.sbParts d).I) +
      ksCount v (stretchItemsOf (r.sbParts d).J) =
    ksCount v r.allItems + ksCount v (r.sbParts d).xg.ritems + ksCount v (r.sbParts d).yg.ritems := by
  have hl₁ := hI.facesNodup.2.2 _ (sbF₁_mem hFS)
  have hl₂ := hI.facesNodup.2.2 _ (sbF₂_mem hFS)
  have n₁ := hFS.len₁
  have n₂ := hFS.len₂
  obtain ⟨he₁, he₂⟩ := sbE_lt hFS hd hFd
  -- the faces
  have hA : ksCount v r.allItems = ksCount v (sbO r d) + ksCount v (r.sbF₁ d).2.1.flatten +
      ksCount v (r.sbF₂ d).2.1.flatten := by
    have hp := flatMap_perm_two r.faces (fun f => f.2.1.flatten) ([], [], 0) hFS.i₁_lt hFS.i₂_lt hFS.ne
    have := (hp.map RItem.kside).count_eq v
    unfold ksCount Record.allItems
    rw [this]
    simp only [List.map_append, List.count_append, sbO, Record.sbF₁, Record.sbF₂]
    omega
  -- the first face
  have hlen₁ : 2 ≤ (r.sbG₁ d).2.1.length := by simp [Record.sbG₁, endAt]; omega
  have hlen₂ : 2 ≤ (r.sbG₂ d).2.1.length := by simp [Record.sbG₂, endAt]; omega
  have hF₁ : ksCount v (r.sbF₁ d).2.1.flatten = ksCount v (r.sbG₁ d).2.1.flatten := by
    have := (((List.rotate_perm (r.sbF₁ d).2.1 ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1)).flatten).map
      RItem.kside).count_eq v
    exact this.symm
  have hF₂ : ksCount v (r.sbF₂ d).2.1.flatten = ksCount v (r.sbG₂ d).2.1.flatten := by
    have := (((List.rotate_perm (r.sbF₂ d).2.1 ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1)).flatten).map
      RItem.kside).count_eq v
    exact this.symm
  have hQ : r.graph.sbQ d = r.graph.R (r.graph.sbE₁ d) := rfl
  have hP : r.graph.sbP d = r.graph.R (r.graph.sbE₂ d) := rfl
  have hL₁ := sb_last_entry hI hRR _ (sbF₁_mem hFS) _ _ hFS.q_mem hQ he₁
  have hL₂ := sb_last_entry hI hRR _ (sbF₂_mem hFS) _ _ hFS.p_mem hP he₂
  have eI : r.stretchItems (r.graph.sbE₁ d) = stretchItemsOf (r.sbParts d).I := rfl
  have eJ : r.stretchItems (r.graph.sbE₂ d) = stretchItemsOf (r.sbParts d).J := rfl
  rw [eI] at hL₁
  rw [eJ] at hL₂
  have hg₁ : (r.sbG₁ d).2.1 = (r.sbF₁ d).2.1.rotate ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1) := rfl
  have hg₂ : (r.sbG₂ d).2.1 = (r.sbF₂ d).2.1.rotate ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1) := rfl
  rw [← hg₁] at hL₁
  rw [← hg₂] at hL₂
  have d₁ := list_head_mid_last _ hlen₁
  have d₂ := list_head_mid_last _ hlen₂
  have c₁ : ksCount v (r.sbG₁ d).2.1.flatten = ksCount v ((r.sbG₁ d).2.1.headD []) +
      ksCount v (((r.sbG₁ d).2.1.drop 1).dropLast).flatten + ksCount v (stretchItemsOf (r.sbParts d).I) +
      ksCount v (((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) := by
    conv_lhs => rw [d₁]
    rw [List.flatten_cons, List.flatten_append, List.flatten_singleton]
    have hc := congrArg (ksCount v) hL₁
    rw [ksCount_append] at hc
    simp only [ksCount_append]; omega
  have c₂ : ksCount v (r.sbG₂ d).2.1.flatten = ksCount v ((r.sbG₂ d).2.1.headD []) +
      ksCount v (((r.sbG₂ d).2.1.drop 1).dropLast).flatten + ksCount v (stretchItemsOf (r.sbParts d).J) +
      ksCount v (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) := by
    conv_lhs => rw [d₂]
    rw [List.flatten_cons, List.flatten_append, List.flatten_singleton]
    have hc := congrArg (ksCount v) hL₂
    rw [ksCount_append] at hc
    simp only [ksCount_append]; omega
  have cB : ksCount v (sbB r d) = ksCount v ((r.sbG₁ d).2.1.headD []) + ksCount v (r.sbParts d).xg.ritems +
      ksCount v (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) +
      ksCount v (((r.sbG₁ d).2.1.drop 1).dropLast).flatten + ksCount v ((r.sbG₂ d).2.1.headD []) +
      ksCount v (r.sbParts d).yg.ritems +
      ksCount v (((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) +
      ksCount v (((r.sbG₂ d).2.1.drop 1).dropLast).flatten := by
    simp only [sbB, Record.sbE₁', Record.sbE₂', List.flatten_append, List.flatten_cons, ksCount_append]
    omega
  rw [ksCount_append, cB, hA, hF₁, hF₂, c₁, c₂]
  omega

omit hI h hFS hd hFd hRR in
/-- The items before the steps are old items or items of the grafts. -/
theorem sb_pre_src : ∀ it ∈ sbO r d ++ sbB r d,
    it ∈ r.allItems ∨ it ∈ (r.sbParts d).xg.ritems ∨ it ∈ (r.sbParts d).yg.ritems := by
  intro it hit
  have G : ∀ {i : ℕ} {e : List RItem}, e ∈ (r.faces.getD i ([], [], 0)).2.1 →
      ∀ x ∈ e, x ∈ r.allItems := fun he x hx => entry_getD_items he hx
  have g₁ : ∀ e ∈ (r.sbG₁ d).2.1, e ∈ (r.sbF₁ d).2.1 := fun e he => List.mem_rotate.mp he
  have g₂ : ∀ e ∈ (r.sbG₂ d).2.1, e ∈ (r.sbF₂ d).2.1 := fun e he => List.mem_rotate.mp he
  have mid : ∀ {l : List (List RItem)} {e : List RItem}, e ∈ (l.drop 1).dropLast → e ∈ l :=
    fun h => List.mem_of_mem_drop ((List.dropLast_sublist _).subset h)
  rcases List.mem_append.mp hit with hO | hB
  · obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp hO
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hf
    obtain ⟨e, he, hx⟩ := List.mem_flatten.mp hfe
    exact Or.inl (G he it hx)
  · obtain ⟨e₀, he₀, hit⟩ := List.mem_flatten.mp hB
    rcases List.mem_append.mp he₀ with hb | hb <;> rcases List.mem_cons.mp hb with rfl | hb
    · simp only [Record.sbE₁', List.mem_append] at hit
      rcases hit with (h₁ | h₁) | h₁
      · obtain ⟨e, he, hx⟩ := headD_mem_sub h₁
        exact Or.inl (G (g₁ e he) it hx)
      · exact Or.inr (Or.inl h₁)
      · obtain ⟨e, he, hx⟩ := getLastD_mem_sub (List.mem_of_mem_drop h₁)
        exact Or.inl (G (g₂ e he) it hx)
    · exact Or.inl (G (g₁ e₀ (mid hb)) it hit)
    · simp only [Record.sbE₂', List.mem_append] at hit
      rcases hit with (h₁ | h₁) | h₁
      · obtain ⟨e, he, hx⟩ := headD_mem_sub h₁
        exact Or.inl (G (g₂ e he) it hx)
      · exact Or.inr (Or.inr h₁)
      · obtain ⟨e, he, hx⟩ := getLastD_mem_sub (List.mem_of_mem_drop h₁)
        exact Or.inl (G (g₁ e he) it hx)
    · exact Or.inl (G (g₂ e₀ (mid hb)) it hit)

include hI h in
omit hFS hd hFd hRR in
/-- The keys of the items of the grafts. -/
theorem sb_graft_keys :
    ((r.sbParts d).xg.ritems.map RItem.kside).Nodup ∧ ((r.sbParts d).yg.ritems.map RItem.kside).Nodup ∧
    (∀ it ∈ (r.sbParts d).xg.ritems, it.key = 2 * r.sbKeyBound ∨ it.key < r.sbKeyBound) ∧
    (∀ it ∈ (r.sbParts d).yg.ritems, (2 * r.sbKeyBound + 1 ≤ it.key ∧
      it.key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ∨ it.key < r.sbKeyBound) := by
  set b := r.sbKeyBound
  have hb : 0 < b := Nat.succ_pos _
  have hLlt : ∀ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I), κ < b := fun κ hκ =>
    sb_seg_lt hI h (κ := κ) (by have := List.count_pos_iff.mpr hκ; omega)
  have hRlt : ∀ κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I), κ < b := fun κ hκ =>
    sb_seg_lt hI h (κ := κ) (by have := List.count_pos_iff.mpr hκ; omega)
  have hLn : (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := List.nodup_iff_count_le_one.mpr fun κ => by
    have := sb_seg_count hI h κ; omega
  have hRn : (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := List.nodup_iff_count_le_one.mpr fun κ => by
    have := sb_seg_count hI h κ; omega
  have hxg := xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  have hksn : ks.Nodup := List.nodup_range.map fun i j hij => by simpa using hij
  have hksm : ∀ κ ∈ ks, 2 * b + 1 ≤ κ ∧ κ < 2 * b + 1 + (r.sbParts d).sL.1.length := by
    intro κ hκ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
    have := List.mem_range.mp hi
    omega
  have nx : ((r.sbParts d).xg.keys).Nodup := subperm_nodup hxg (List.nodup_cons.mpr ⟨fun hm => by
    have := hLlt _ hm; omega, hLn⟩)
  have ny : ((r.sbParts d).yg.keys).Nodup := subperm_nodup hyg (List.nodup_append.mpr ⟨hksn, hRn,
    fun a ha b' hb' e => by subst e; have := (hksm a ha).1; have := hRlt a hb'; omega⟩)
  refine ⟨RTree.ritems_ks_nodup _ nx, RTree.ritems_ks_nodup _ ny, fun it hit => ?_, fun it hit => ?_⟩
  · rcases List.mem_cons.mp (hxg.subset (RTree.key_mem_keys_of_ritems _ it hit)) with e | e
    · exact Or.inl e
    · exact Or.inr (hLlt _ e)
  · rcases List.mem_append.mp (hyg.subset (RTree.key_mem_keys_of_ritems _ it hit)) with e | e
    · exact Or.inl (hksm _ e)
    · exact Or.inr (hRlt _ e)

include hI h hFS hd hFd hRR in
/-- **The items before the steps are distinct.** -/
theorem sb_pre_nodup : ((sbO r d ++ sbB r d).map RItem.kside).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro v
  have hc := sb_pre_count hI hFS hd hFd hRR v
  obtain ⟨nxg, nyg, kxg, kyg⟩ := sb_graft_keys hI h
  set b := r.sbKeyBound
  have hb : 0 < b := Nat.succ_pos _
  have hold : ksCount v r.allItems ≤ 1 := count_ks_of_nodup hI.keyed.1 v
  show ksCount v (sbO r d ++ sbB r d) ≤ 1
  by_cases hv : v.1 < b
  · have h1 : ksCount v (r.sbParts d).xg.ritems = ksCount v (leftItems ((r.sbParts d).J ++ (r.sbParts d).I)) :=
      xgR_ksCount _ _ _ v (by omega)
    have h2 : ksCount v (r.sbParts d).yg.ritems = ksCount v (rightItems ((r.sbParts d).J ++ (r.sbParts d).I)) :=
      ygR_ksCount v _ _ _ (by simp) fun k hk => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk
        omega
    have h3 : ksCount v (leftItems ((r.sbParts d).J ++ (r.sbParts d).I)) +
        ksCount v (rightItems ((r.sbParts d).J ++ (r.sbParts d).I)) =
        ksCount v (stretchItemsOf (r.sbParts d).J) + ksCount v (stretchItemsOf (r.sbParts d).I) := by
      have := ((leftRightItems_perm ((r.sbParts d).J ++ (r.sbParts d).I)).map RItem.kside).count_eq v
      simp only [List.map_append, List.count_append, stretchItemsOf, List.flatMap_append] at this
      simpa only [ksCount, stretchItemsOf] using this
    omega
  · have h0 : ksCount v r.allItems = 0 := ksCount_eq_zero fun it hit e => by
      have := key_lt_allItems' hit
      rw [← e] at hv
      exact hv (by simpa [RItem.kside] using this)
    have hx1 := count_ks_of_nodup nxg v
    have hy1 := count_ks_of_nodup nyg v
    have hxy : ksCount v (r.sbParts d).xg.ritems = 0 ∨ ksCount v (r.sbParts d).yg.ritems = 0 := by
      rcases Nat.eq_zero_or_pos (ksCount v (r.sbParts d).xg.ritems) with z | p₁
      · exact Or.inl z
      rcases Nat.eq_zero_or_pos (ksCount v (r.sbParts d).yg.ritems) with z | p₂
      · exact Or.inr z
      exfalso
      obtain ⟨i₁, m₁, e₁⟩ := ksCount_pos p₁
      obtain ⟨i₂, m₂, e₂⟩ := ksCount_pos p₂
      have k₁ : i₁.key = v.1 := by rw [← e₁]; rfl
      have k₂ : i₂.key = v.1 := by rw [← e₂]; rfl
      rcases kxg i₁ m₁ with a | a <;> rcases kyg i₂ m₂ with c | c <;> omega
    omega

include hI h in
omit hFS hd hFd hRR in
/-- **The keys of the items before the steps**: below `b`, the key `2b`, or the keys of the graft at `Q_y`. -/
theorem sb_pre_keys : ∀ it ∈ sbO r d ++ sbB r d, it.key < r.sbKeyBound ∨ it.key = 2 * r.sbKeyBound ∨
    (2 * r.sbKeyBound + 1 ≤ it.key ∧ it.key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  intro it hit
  obtain ⟨-, -, kxg, kyg⟩ := sb_graft_keys hI h
  rcases sb_pre_src it hit with h₁ | h₁ | h₁
  · exact Or.inl (key_lt_allItems' h₁)
  · rcases kxg it h₁ with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
  · rcases kyg it h₁ with e | e
    · exact Or.inr (Or.inr e)
    · exact Or.inl e

include h in
omit hI hFS hd hFd hRR in
/-- **Re-keyed, an item keeps its key or moves it to `b + key`, flipping its side, the key a key of the path.** -/
theorem sb_rr_cases (it : RItem) : r.sbRR d it = it ∨ (it.key < r.sbKeyBound ∧ ∃ s, it.side = some s ∧
    (r.sbRR d it).key = r.sbKeyBound + it.key ∧ (r.sbRR d it).side = some (!s)) := by
  set b := r.sbKeyBound
  have hpx : ∀ κ ∈ (r.sbParts d).vx.2, κ < b := fun κ hκ =>
    r.keys_lt_sbKeyBound _ (sbX_mem h) _ (sbRerootAt_keys_sub _ _ _ _ _ hκ)
  have hpy : ∀ κ ∈ (r.sbParts d).vy.2, κ < b := fun κ hκ =>
    r.keys_lt_sbKeyBound _ (sbY_mem h) _ (sbRerootAt_keys_sub _ _ _ _ _ hκ)
  unfold Record.sbRR
  rcases RItem.reroot_cases_sb b (r.sbParts d).vy.2 it with e₁ | ⟨hm, s, hs, hk, hsd⟩
  · rw [e₁]
    rcases RItem.reroot_cases_sb b (r.sbParts d).vx.2 it with e₂ | ⟨hm', s', hs', hk', hsd'⟩
    · exact Or.inl e₂
    · exact Or.inr ⟨hpx _ hm', s', hs', hk', hsd'⟩
  · have hn : (it.reroot b (r.sbParts d).vy.2).key ∉ (r.sbParts d).vx.2 := fun hm' => by
      have := hpx _ hm'; rw [hk] at this; omega
    rw [RItem.reroot_eq_self _ hn]
    exact Or.inr ⟨hpy _ hm, s, hs, hk, hsd⟩

include hI h hFS hd hFd hRR in
/-- **The items before the steps, re-keyed, are distinct.** -/
theorem sb_rr_nodup : (((sbO r d ++ sbB r d).map (r.sbRR d)).map RItem.keySide).Nodup := by
  rw [List.map_map]
  refine nodup_map_of_inj RItem.kside _ _ (sb_pre_nodup hI h hFS hd hFd hRR) fun a ha a' ha' e => ?_
  set b := r.sbKeyBound
  have ka := sb_pre_keys hI h a ha
  have ka' := sb_pre_keys hI h a' ha'
  simp only [Function.comp, RItem.keySide, Prod.mk.injEq] at e
  simp only [RItem.kside, Prod.mk.injEq]
  rcases sb_rr_cases h a with h₁ | ⟨l₁, s₁, hs₁, k₁, d₁⟩ <;>
    rcases sb_rr_cases h a' with h₂ | ⟨l₂, s₂, hs₂, k₂, d₂⟩
  · rw [h₁, h₂] at e; exact e
  · rw [h₁] at e; rw [k₂] at e; omega
  · rw [h₂] at e; rw [k₁] at e; omega
  · rw [k₁, k₂, d₁, d₂] at e
    refine ⟨by omega, ?_⟩
    rw [hs₁, hs₂]
    have := e.2
    simp only [Option.some.injEq, Bool.not_inj_iff] at this
    rw [this]

omit hI h hFS hd hFd hRR in
theorem applyAll_append_items (steps : List NormStep) (a c : List RItem) :
    NormStep.applyAll steps (a ++ c) = NormStep.applyAll steps a ++ NormStep.applyAll steps c := by
  rw [NormStep.applyAll_eq_flatMap, NormStep.applyAll_eq_flatMap steps a, NormStep.applyAll_eq_flatMap steps c,
    List.flatMap_append]

omit hI h hFS hd hFd hRR in
theorem applyAll_flatten (steps : List NormStep) (f : RItem → RItem) : ∀ L : List (List RItem),
    NormStep.applyAll steps (L.flatten.map f) = (L.map fun e => NormStep.applyAll steps (e.map f)).flatten
  | [] => by simp [NormStep.applyAll_nil_items]
  | e :: L => by
    rw [List.flatten_cons, List.map_append, applyAll_append_items, applyAll_flatten steps f L]
    simp

omit hI h hFS hd hFd hRR in
theorem others_items (keep : ℕ → Bool) (steps : List NormStep) (f : RItem → RItem) :
    ∀ gs : List (List ℕ × List (List RItem) × ℕ),
      (gs.map fun g => renumberFace keep (g.1, g.2.1.map (fun e => NormStep.applyAll steps (e.map f)), g.2.2)).flatMap
        (fun h => h.2.1.flatten) = NormStep.applyAll steps ((gs.flatMap fun g => g.2.1.flatten).map f)
  | [] => by simp [NormStep.applyAll_nil_items]
  | g :: gs => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, applyAll_append_items,
      others_items keep steps f gs, applyAll_flatten]
    simp [renumberFace]

omit hI h hFS hd hFd hRR in
/-- **The items after the move lie, up to order, among the items before the steps, re-keyed, through the steps.** -/
theorem sb_allItems_sub : ((r.sb d).allItems).Subperm
    (NormStep.applyAll (r.sbParts d).steps ((sbO r d ++ sbB r d).map (r.sbRR d))) := by
  have hO : ((r.sbOthers d).flatMap fun f => f.2.1.flatten) =
      NormStep.applyAll (r.sbParts d).steps ((sbO r d).map (r.sbRR d)) := by
    have := others_items (ubKeep r.graph d) (r.sbParts d).steps (r.sbRR d)
      (((List.range r.faces.length).filter fun i => decide (i ≠ Section14Record.faceOf r (r.graph.sbQ d) ∧
        i ≠ Section14Record.faceOf r (r.graph.sbP d))).map fun i => r.faces.getD i ([], [], 0))
    rw [List.map_map] at this
    exact this
  have hM : ((r.sbMerged d).2.1.flatten).Sublist (NormStep.applyAll (r.sbParts d).steps ((sbB r d).map (r.sbRR d))) := by
    rw [sbB, applyAll_flatten]
    simp only [Record.sbMerged, renumberFace, Record.sbMerged₀, Record.sbMents, List.map_map]
    exact map_flatten_sublist (fun e => List.filter_sublist) _
  have hperm : ((r.sb d).allItems).Perm (((r.sbOthers d).flatMap fun f => f.2.1.flatten) ++ (r.sbMerged d).2.1.flatten) := by
    unfold Record.allItems
    rw [Record.sb_faces]
    split
    · simp only [List.flatMap_cons]; exact List.perm_append_comm
    · simp
  rw [List.map_append, applyAll_append_items, ← hO]
  exact hperm.subperm.trans ((List.Sublist.refl _).append hM).subperm

include hI h hFS hd hFd hRR in
/-- **The items after the shaded bigon are distinct.** -/
theorem sb_items_nodup : ((r.sb d).allItems.map RItem.kside).Nodup := by
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  obtain ⟨wx, mx⟩ := RTree.norm_written (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
    (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, F₀)
  obtain ⟨wy, my⟩ := RTree.norm_written (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
    (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1
  have hsteps : (r.sbParts d).steps = (r.sbParts d).nx.2.2 ++ (r.sbParts d).ny.2.2 := rfl
  have hW : KeysIn (writtenKeys (r.sbParts d).steps) F₀ (r.sbParts d).ny.2.1.2 := by
    rw [hsteps, writtenKeys_append]
    exact wx.append wy mx my
  have hfresh : ∀ it ∈ (sbO r d ++ sbB r d).map (r.sbRR d), it.key ∉ writtenKeys (r.sbParts d).steps := by
    intro it hit hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    have := (hW.2 _ hm).1
    have ka := sb_pre_keys hI h a ha
    rcases sb_rr_cases h a with e | ⟨l₁, -, -, k₁, -⟩
    · rw [e] at this; simp only [F₀] at this; omega
    · rw [k₁] at this; simp only [F₀] at this; omega
  have hn := applyAll_keySide_nodup (r.sbParts d).steps _ (sb_rr_nodup hI h hFS hd hFd hRR) hfresh hW.1
  have hn' : ((NormStep.applyAll (r.sbParts d).steps ((sbO r d ++ sbB r d).map (r.sbRR d))).map
      RItem.kside).Nodup := hn
  obtain ⟨l, hp, hs⟩ := sb_allItems_sub (r := r) (d := d)
  exact (hp.map _).nodup_iff.mp (hn'.sublist (hs.map _))

include hI h hFS hd hFd hRR in
/-- **The items after the shaded bigon are keyed.** -/
theorem sb_itemsKeyed : (r.sb d).ItemsKeyed :=
  itemsKeyed_of (sb_items_nodup hI h hFS hd hFd hRR) (sb_itemsOfTrees hI h)

include hI h hFS hd hFd hRR in
/-- **The items after the shaded bigon with its forms are keyed.** -/
theorem sbF_itemsKeyed (ops : KitFormOps K Kt letters bank Gen) : (r.sbF d ops).ItemsKeyed := by
  obtain ⟨j, c, hfa⟩ : ∃ j c, (r.sbF d ops).faces = (r.sb d).faces.modify j (fun f => (f.1, f.2.1, c)) :=
    ⟨_, _, rfl⟩
  have e : (r.sbF d ops).allItems = (r.sb d).allItems := by
    unfold Record.allItems
    rw [hfa]
    have : ((r.sb d).faces.modify j (fun f => (f.1, f.2.1, c))).map (fun f => f.2.1.flatten) =
        (r.sb d).faces.map (fun f => f.2.1.flatten) := by
      apply List.ext_getElem (by simp)
      intro m h₁ h₂
      simp only [List.getElem_map, List.getElem_modify]
      split <;> rfl
    rw [List.flatMap_def, List.flatMap_def, this]
  have hk := sb_itemsKeyed hI h hFS hd hFd hRR
  unfold Record.ItemsKeyed at hk ⊢
  rw [e]
  exact hk

end Shape

end Record

end SymPlGH.Paper.Section14Record
