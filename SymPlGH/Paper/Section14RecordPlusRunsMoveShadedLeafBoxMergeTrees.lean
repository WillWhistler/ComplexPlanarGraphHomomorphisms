module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeReading
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeKept
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreItems
public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape

/-!
# The runs of the shaded doubled leaf: the trees after the box and after the merge (proof of Lemma 14.23)

Away from the final digon the record after the box (`Record.slBoxRec`), without its fresh crossings, carries the same
crossings and readout leaves as the trees after the merge (`Record.slPostTrees`): the other vertex trees are the same;
the re-rooted tree of the hub stands in both, alone after the box and with its graft after the merge; the graft of the
hub carries the trees of `J I` of the side of the hub and the new crossings of that graft (the crossings of the trees
of the left side for the leaf at `x`, the crossing `2b` for the leaf at `y`), and these stand after the box as trees
of their own and in the stretches of the bigon; the other stretches are those that the move keeps
(`Record.slBox_post_cross`, `Record.slBox_post_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Lists -/

theorem mem_flatMap_snd_getD {β : Type} (g : RTree → List β) (L : List (ℕ × RTree)) (x : β) :
    x ∈ (L.map Prod.snd).flatMap g ↔ ∃ k < L.length, x ∈ g (L.getD k (0, .equality .nil)).2 := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨t, ⟨v, hv, rfl⟩, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; exact hx⟩
  · rintro ⟨k, hk, hx⟩
    rw [List.getD_eq_getElem _ _ hk] at hx
    exact ⟨_, ⟨_, List.getElem_mem hk, rfl⟩, hx⟩

theorem mem_flatMap_set_nil {β : Type} {g : RTree → List β} (hg : g (.equality .nil) = []) (L : List (ℕ × RTree))
    (i a : ℕ) (x : β) :
    x ∈ ((L.set i (a, .equality .nil)).map Prod.snd).flatMap g ↔
      ∃ k < L.length, k ≠ i ∧ x ∈ g (L.getD k (0, .equality .nil)).2 := by
  rw [mem_flatMap_snd_getD, List.length_set]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  by_cases hki : k = i
  · subst hki
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_set_self]
    simp [hg]
  · rw [list_getD_set_ne _ _ _ (Ne.symm hki)]
    simp [hki]

theorem mem_flatMap_eraseIdx {β : Type} (g : RTree → List β) (L : List (ℕ × RTree)) (i : ℕ) (x : β) :
    x ∈ ((L.eraseIdx i).map Prod.snd).flatMap g ↔
      ∃ k < L.length, k ≠ i ∧ x ∈ g (L.getD k (0, .equality .nil)).2 := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨t, ⟨v, hv, rfl⟩, hx⟩
    obtain ⟨k, hk, hki, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hv
    exact ⟨k, hk, hki, by rw [List.getD_eq_getElem _ _ hk]; exact hx⟩
  · rintro ⟨k, hk, hki, hx⟩
    rw [List.getD_eq_getElem _ _ hk] at hx
    exact ⟨_, ⟨_, List.mem_eraseIdx_iff_getElem.mpr ⟨k, hk, hki, rfl⟩, rfl⟩, hx⟩

theorem exists_ne_split {n iH iL : ℕ} (hH : iH < n) (hne : iH ≠ iL) (Q : ℕ → Prop) :
    (∃ k < n, k ≠ iL ∧ Q k) ↔ (∃ k < n, k ≠ iH ∧ k ≠ iL ∧ Q k) ∨ Q iH := by
  constructor
  · rintro ⟨k, hk, hkL, hQ⟩
    by_cases hkH : k = iH
    · subst hkH; exact .inr hQ
    · exact .inl ⟨k, hk, hkH, hkL, hQ⟩
  · rintro (⟨k, hk, -, hkL, hQ⟩ | hQ)
    · exact ⟨k, hk, hkL, hQ⟩
    · exact ⟨iH, hH, hne, hQ⟩

theorem mem_stretchTrees {β : Type} (g : RTree → List β) (L : List (ℕ × List (Bool × RTree))) (x : β) :
    x ∈ (L.flatMap fun s => s.2.map Prod.snd).flatMap g ↔ ∃ s ∈ L, ∃ f ∈ s.2, x ∈ g f.2 := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨t, ⟨s, hs, f, hf, rfl⟩, hx⟩; exact ⟨s, hs, f, hf, hx⟩
  · rintro ⟨s, hs, f, hf, hx⟩; exact ⟨f.2, ⟨s, hs, f, hf, rfl⟩, hx⟩

theorem lookup_of_mem_keys {β : Type} : ∀ (l : List (ℕ × β)) {s : ℕ × β}, (l.map Prod.fst).Nodup → s ∈ l →
    l.lookup s.1 = some s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | (k, v) :: l, s, hn, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have hn' := List.nodup_cons.mp hn
      have hm : s.1 ∈ l.map Prod.fst := List.mem_map_of_mem h
      have hne : s.1 ≠ k := fun e => hn'.1 (e ▸ hm)
      simp only [List.lookup, show (s.1 == k) = false from beq_false_of_ne hne]
      exact lookup_of_mem_keys l hn'.2 h

theorem slStretch_keys_apart : ∀ (l : List (ℕ × List (Bool × RTree))),
    ((l.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys).Nodup → ∀ {s s' : ℕ × List (Bool × RTree)} {κ : ℕ},
    s ∈ l → s' ∈ l → s.1 ≠ s'.1 → κ ∈ (s.2.map Prod.snd).flatMap RTree.keys →
    κ ∈ (s'.2.map Prod.snd).flatMap RTree.keys → False
  | [], _, _, _, _, h, _, _, _, _ => absurd h List.not_mem_nil
  | a :: l, hn, s, s', κ, hs, hs', hne, hκ, hκ' => by
    rw [List.flatMap_cons, List.flatMap_append] at hn
    have hd := List.nodup_append.mp hn
    have rest : ∀ {u : ℕ × List (Bool × RTree)}, u ∈ l → κ ∈ (u.2.map Prod.snd).flatMap RTree.keys →
        κ ∈ (l.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys := fun hu hk => by
      rw [List.flatMap_assoc]; exact List.mem_flatMap.mpr ⟨_, hu, hk⟩
    rcases List.mem_cons.mp hs with h1 | h1 <;> rcases List.mem_cons.mp hs' with h2 | h2
    · exact hne (by rw [h1, h2])
    · subst h1; exact hd.2.2 κ hκ κ (rest h2 hκ') rfl
    · subst h2; exact hd.2.2 κ hκ' κ (rest h1 hκ) rfl
    · exact slStretch_keys_apart l hd.2.1 h1 h2 hne hκ hκ'

/-! ## The grafts by sides -/

theorem ygR_ct_side : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ c ∈ (ygR fs keys nodes).crossT,
      c ∈ (sbStretchCross fs keys nodes).flatMap (fun e => e.2.crossT) ∨ ∃ f ∈ fs, f.1 = true ∧ c ∈ f.2.crossT
  | [], _, _, c, hc => by simp [ygR, RTree.crossT, RForest.crossT] at hc
  | f :: fs, keys, nodes, c, hc => by
    by_cases h : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by simp [ygR, h]
      have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e] at hc; rw [e']
      simp only [RTree.crossT, RForest.crossT, List.append_nil, List.mem_append] at hc
      rcases hc with hc | hc
      · exact .inr ⟨f, List.mem_cons_self, h, hc⟩
      · rcases ygR_ct_side fs keys nodes c hc with h' | ⟨g, hg, hg1, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hg1, h'⟩
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e] at hc; rw [e']
        rcases ygR_ct_side fs keys.tail nodes.tail c hc with h' | ⟨g, hg, hg1, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hg1, h'⟩
      | some p =>
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e] at hc; rw [e']
        simp only [RTree.crossT, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact .inl (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, by simp [RTree.crossT, RForest.crossT]⟩)
        · rcases ygR_ct_side fs keys.tail nodes.tail c hc with h' | ⟨g, hg, hg1, h'⟩
          · obtain ⟨e₀, he₀, hc₀⟩ := List.mem_flatMap.mp h'
            exact .inl (List.mem_flatMap.mpr ⟨e₀, List.mem_cons_of_mem _ he₀, hc₀⟩)
          · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hg1, h'⟩

theorem ygR_rd_side : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ x ∈ (ygR fs keys nodes).readoutsKND, ∃ f ∈ fs, f.1 = true ∧ x ∈ f.2.readoutsKND
  | [], _, _, x, hx => by simp [ygR, RTree.readoutsKND, RForest.readoutsKND] at hx
  | f :: fs, keys, nodes, x, hx => by
    have tail : ∀ ks ns, ∀ x ∈ (ygR fs ks ns).readoutsKND, ∃ g ∈ f :: fs, g.1 = true ∧ x ∈ g.2.readoutsKND :=
      fun ks ns x hx => by
        obtain ⟨g, hg, hg1, h'⟩ := ygR_rd_side fs ks ns x hx
        exact ⟨g, List.mem_cons_of_mem _ hg, hg1, h'⟩
    by_cases h : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by simp [ygR, h]
      rw [e] at hx
      simp only [RTree.readoutsKND, RForest.readoutsKND, List.append_nil, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨f, List.mem_cons_self, h, hx⟩
      · exact tail _ _ x hx
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        rw [e] at hx; exact tail _ _ x hx
      | some p =>
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        rw [e] at hx
        simp only [RTree.readoutsKND] at hx
        exact tail _ _ x hx

theorem sbStretchCross_reads : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (sbStretchCross fs keys nodes).flatMap (fun e => e.2.readoutsKND) = []
  | [], _, _ => rfl
  | f :: fs, keys, nodes => by
    rw [sbStretchCross.eq_2]
    split
    · exact sbStretchCross_reads fs keys nodes
    · split
      · simp [RTree.readoutsKND, RForest.readoutsKND, sbStretchCross_reads fs keys.tail nodes.tail]
      · exact sbStretchCross_reads fs keys.tail nodes.tail

theorem xgR_ct_side {key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} {c : ℕ × ℕ × Bool} :
    c ∈ (xgR key p fs).crossT ↔ (∃ P, p = some P ∧ c = (key, P, true)) ∨ ∃ f ∈ fs, f.1 = false ∧ c ∈ f.2.crossT := by
  have hf : ∀ c, c ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).crossT ↔
      ∃ f ∈ fs, f.1 = false ∧ c ∈ f.2.crossT := by
    intro c
    rw [RForest.crossT_ofListS]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · rintro ⟨t, ⟨f, ⟨hf, hf1⟩, rfl⟩, hct⟩; exact ⟨f, hf, hf1, hct⟩
    · rintro ⟨f, hf, hf1, hct⟩; exact ⟨f.2, ⟨f, ⟨hf, hf1⟩, rfl⟩, hct⟩
  cases p with
  | none => simp only [xgR, RTree.crossT, hf, reduceCtorEq, false_and, exists_false, false_or]
  | some P =>
    simp only [xgR, RTree.crossT, List.mem_cons, hf, Option.some.injEq, exists_eq_left']

theorem xgR_rd_side {key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} {x : ℕ × ℕ × ℕ} :
    x ∈ (xgR key p fs).readoutsKND ↔ ∃ f ∈ fs, f.1 = false ∧ x ∈ f.2.readoutsKND := by
  have hf : x ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).readoutsKND ↔
      ∃ f ∈ fs, f.1 = false ∧ x ∈ f.2.readoutsKND := by
    rw [RForest.readoutsKND_ofListS]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
    constructor
    · rintro ⟨t, ⟨f, ⟨hf, hf1⟩, rfl⟩, hct⟩; exact ⟨f, hf, hf1, hct⟩
    · rintro ⟨f, hf, hf1, hct⟩; exact ⟨f.2, ⟨f, ⟨hf, hf1⟩, rfl⟩, hct⟩
  cases p with
  | none => simpa only [xgR, RTree.readoutsKND] using hf
  | some P => simpa only [xgR, RTree.readoutsKND] using hf

namespace Record

variable {r : Record} {d : ℕ}

/-- **The new crossings that the box leaves as trees of their own**: the crossing `2b` for the leaf at `y`, the
crossings of the trees of the left side for the leaf at `x`. -/
def slBoxNew (r : Record) (d : ℕ) : List (ℕ × RTree) :=
  if r.graph.slSide d then
    (match (r.sbParts d).sI.1 with
      | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil))]
      | none => [])
  else sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1

theorem slBoxTrees₀_split (r : Record) (d : ℕ) : r.slBoxTrees₀ d =
    (r.sbRrTrees d).set (if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix)
      ((if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.1, .equality .nil) ++ r.slBoxNew d := rfl

variable {K : RecordKit}

/-- The vertex trees after the box, by parts. -/
theorem slBox_vert (h : SLShape r d) {β : Type} (g : RTree → List β) (hg : g (.equality .nil) = []) (x : β) :
    x ∈ (((r.sbRrTrees d).set (if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix)
      ((if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.1, .equality .nil)).map Prod.snd).flatMap g ↔
      (∃ k < r.vertexTrees.length, k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy ∧
        x ∈ g (r.vertexTrees.getD k (0, .equality .nil)).2) ∨
      x ∈ g (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2 := by
  rw [mem_flatMap_set_nil hg, slRrTrees_length]
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    rw [exists_ne_split h.iy_lt h.ix_ne.symm, slRrTrees_getD_y h]
    refine or_congr_left (exists_congr fun k => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨h1, h2, hx⟩; exact ⟨h2, h1, by rwa [slRrTrees_getD_other h h2 h1] at hx⟩
    · rintro ⟨h1, h2, hx⟩; exact ⟨h2, h1, by rwa [slRrTrees_getD_other h h1 h2]⟩
  · simp only [ite_true]
    rw [exists_ne_split h.ix_lt h.ix_ne, slRrTrees_getD_x h]
    refine or_congr_left (exists_congr fun k => and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨h1, h2, hx⟩; exact ⟨h1, h2, by rwa [slRrTrees_getD_other h h1 h2] at hx⟩
    · rintro ⟨h1, h2, hx⟩; exact ⟨h1, h2, by rwa [slRrTrees_getD_other h h1 h2]⟩

/-- The vertex trees after the merge, by parts. -/
theorem slPost_vert (h : SLShape r d) {β : Type} (g : RTree → List β) (c : ℕ) (T : RTree) (x : β) :
    x ∈ (((r.vertexTrees.set (r.slIh d) (c, T)).eraseIdx (r.slIl d)).map Prod.snd).flatMap g ↔
      (∃ k < r.vertexTrees.length, k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy ∧
        x ∈ g (r.vertexTrees.getD k (0, .equality .nil)).2) ∨ x ∈ g T := by
  rw [mem_flatMap_eraseIdx, List.length_set]
  have hHlt : r.slIh d < r.vertexTrees.length := by unfold slIh; split <;> [exact h.ix_lt; exact h.iy_lt]
  have hne : r.slIh d ≠ r.slIl d := by unfold slIh slIl; split <;> [exact h.ix_ne; exact h.ix_ne.symm]
  rw [exists_ne_split hHlt hne]
  have eH : (r.vertexTrees.set (r.slIh d) (c, T)).getD (r.slIh d) (0, .equality .nil) = (c, T) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hHlt), List.getElem_set_self]
  rw [eH]
  refine or_congr_left (exists_congr fun k => and_congr_right fun _ => ?_)
  have key : ∀ (A : Prop), (k ≠ r.slIh d ∧ k ≠ r.slIl d ∧ A) ↔
      (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy ∧ A) := by
    intro A
    unfold slIh slIl
    split <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by assumption, by assumption, h3⟩
  rw [← key]
  constructor
  · rintro ⟨h1, h2, hx⟩; exact ⟨h1, h2, by rwa [list_getD_set_ne _ _ _ (Ne.symm h1)] at hx⟩
  · rintro ⟨h1, h2, hx⟩; exact ⟨h1, h2, by rwa [list_getD_set_ne _ _ _ (Ne.symm h1)]⟩

/-- **The stretches after the box**: those that the move keeps, and the trees of `J I` of the side of the hub. -/
theorem slBoxStretches_mem (hI : RunInv K r) (h : SLShape r d)
    (hU : ubKeep r.graph d (r.graph.sbE₁ d) = false ∧ ubKeep r.graph d (r.graph.sbE₂ d) = false)
    {β : Type} (g : RTree → List β) (kf : β → ℕ) (hkey : ∀ t, ∀ x ∈ g t, kf x ∈ t.keys) (x : β) :
    x ∈ ((r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd).flatMap g ↔
      x ∈ ((r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd).flatMap g ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = !r.graph.slSide d ∧ x ∈ g f.2 := by
  rw [mem_stretchTrees, mem_stretchTrees]
  have hJI : ∀ f, f ∈ (r.sbParts d).J ++ (r.sbParts d).I ↔
      ∃ s ∈ r.stretches, (s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d) ∧ f ∈ s.2 := by
    intro f
    have hJ : (r.sbParts d).J = (r.stretches.lookup (r.graph.sbE₂ d)).getD [] := rfl
    have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.sbE₁ d)).getD [] := rfl
    rw [hJ, hI', List.mem_append]
    constructor
    · rintro (hf | hf)
      · cases hl : r.stretches.lookup (r.graph.sbE₂ d) with
        | none => rw [hl] at hf; simp at hf
        | some v =>
          rw [hl] at hf
          exact ⟨_, mem_of_lookup_eq _ _ _ hl, .inr rfl, hf⟩
      · cases hl : r.stretches.lookup (r.graph.sbE₁ d) with
        | none => rw [hl] at hf; simp at hf
        | some v =>
          rw [hl] at hf
          exact ⟨_, mem_of_lookup_eq _ _ _ hl, .inl rfl, hf⟩
    · rintro ⟨s, hs, hEs, hf⟩
      have hl := lookup_of_mem_keys _ hI.stretchesKeyed.1 hs
      rcases hEs with e | e
      · right; rw [← e, hl]; exact hf
      · left; rw [← e, hl]; exact hf
  have hstr : ((r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys).Nodup := by
    have hk := hI.keysNodup
    unfold Record.rtrees at hk
    rw [List.flatMap_append] at hk
    exact (List.nodup_append.mp hk).2.1
  have tk : ∀ (s : ℕ × List (Bool × RTree)) (f : Bool × RTree), f ∈ s.2 → ∀ κ ∈ f.2.keys,
      κ ∈ (s.2.map Prod.snd).flatMap RTree.keys := fun s f hf κ hκ =>
    List.mem_flatMap.mpr ⟨f.2, List.mem_map_of_mem hf, hκ⟩
  unfold slBoxStretches
  constructor
  · rintro ⟨s', hs', f, hf, hx⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    by_cases hEs : s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d
    · simp only [hEs, ite_true] at hf
      obtain ⟨hf, hf1⟩ := List.mem_filter.mp hf
      refine .inr ⟨f, (hJI f).mpr ⟨s, hs, hEs, hf⟩, ?_, hx⟩
      revert hf1; cases f.1 <;> cases r.graph.slSide d <;> simp
    · simp only [hEs, ite_false] at hf
      by_cases hk : ubKeep r.graph d s.1 = true
      · exact .inl ⟨s, List.mem_filter.mpr ⟨hs, hk⟩, f, hf, hx⟩
      · exfalso
        have hfr : f ∈ (r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd :=
          List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simpa using hk⟩, hf⟩
        obtain ⟨s₀, hs₀, hE₀, hf₀⟩ := (hJI f).mp (h.removed.subset hfr)
        have hne : s.1 ≠ s₀.1 := fun e => hEs (e ▸ hE₀)
        exact slStretch_keys_apart _ hstr hs hs₀ hne (tk s f hf _ (hkey _ x hx)) (tk s₀ f hf₀ _ (hkey _ x hx))
  · rintro (⟨s, hs, f, hf, hx⟩ | ⟨f, hf, hf1, hx⟩)
    · obtain ⟨hs, hk⟩ := List.mem_filter.mp hs
      have hEs : ¬ (s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d) := by
        rintro (e | e) <;> rw [e] at hk
        · rw [hU.1] at hk; cases hk
        · rw [hU.2] at hk; cases hk
      exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp only [hEs, ite_false]⟩, f, hf, hx⟩
    · obtain ⟨s, hs, hEs, hf⟩ := (hJI f).mp hf
      refine ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, f, ?_, hx⟩
      simp only [hEs, ite_true]
      refine List.mem_filter.mpr ⟨hf, ?_⟩
      rw [hf1]; cases r.graph.slSide d <;> rfl

/-- **The trees after the box without the fresh crossings, against the trees after the merge**, for a list of
data of the trees with keys. -/
theorem slBox_post_mem (hI : RunInv K r) (h : SLShape r d)
    (hU : ubKeep r.graph d (r.graph.sbE₁ d) = false ∧ ubKeep r.graph d (r.graph.sbE₂ d) = false)
    {β : Type} (g : RTree → List β) (kf : β → ℕ) (hg : g (.equality .nil) = [])
    (hkey : ∀ t, ∀ x ∈ g t, kf x ∈ t.keys)
    (hhub : ∀ x, x ∈ g (r.slHubPre d) ↔ x ∈ g (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2 ∨
      x ∈ g (if r.graph.slSide d then (r.sbParts d).xg else (r.sbParts d).yg))
    (hgraft : ∀ x, x ∈ g (if r.graph.slSide d then (r.sbParts d).xg else (r.sbParts d).yg) ↔
      x ∈ (r.slBoxNew d).flatMap (fun e => g e.2) ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = !r.graph.slSide d ∧ x ∈ g f.2) (x : β) :
    x ∈ ((r.slBoxTrees₀ d).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd).flatMap g ↔
      x ∈ (r.slPostTrees d).flatMap g := by
  rw [List.flatMap_append, List.mem_append, slBoxTrees₀_split, List.map_append, List.flatMap_append,
    List.mem_append, slBox_vert h g hg, slBoxStretches_mem hI h hU g kf hkey, List.flatMap_map]
  unfold slPostTrees slTreesWithHub
  rw [List.flatMap_append, List.mem_append, slPost_vert h g, hhub, hgraft]
  constructor
  · rintro (((hA | hB) | hC) | hD | hE)
    exacts [.inl (.inl hA), .inl (.inr (.inl hB)), .inl (.inr (.inr (.inl hC))), .inr hD,
      .inl (.inr (.inr (.inr hE)))]
  · rintro ((hA | hB | hC | hE) | hD)
    exacts [.inl (.inl (.inl hA)), .inl (.inl (.inr hB)), .inl (.inr hC), .inr (.inr hE), .inr (.inl hD)]

/-- **The tree of the hub before its normal form**, away from the final digon: the re-rooted tree of the hub and its
graft. -/
theorem slHubPre_mem (hfin : r.graph.slFinal d = false)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    {β : Type} (g : RTree → List β)
    (hsub : ∀ (k : ℕ) (s t : RTree) (x : β), x ∈ g (RTree.sbSubstCorner k s t) ↔
      x ∈ g t ∨ (k ∈ t.cornerNames ∧ x ∈ g s)) (x : β) :
    x ∈ g (r.slHubPre d) ↔ x ∈ g (if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.2 ∨
      x ∈ g (if r.graph.slSide d then (r.sbParts d).xg else (r.sbParts d).yg) := by
  unfold slHubPre
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    have hcy : r.graph.slClosedY d = false := by simp [DartCode.slClosedY, hs, hfin]
    have hm : r.graph.sbCname (r.graph.sbQ d) ∈ (r.sbParts d).vy.1.2.cornerNames :=
      List.count_pos_iff.mp (by rw [hcnt.2 hcy]; omega)
    unfold slTy
    rw [hcy]
    simp only [Bool.false_eq_true, ite_false]
    rw [hsub]
    exact or_congr_right ⟨fun h' => h'.2, fun h' => ⟨hm, h'⟩⟩
  · simp only [ite_true]
    have hcx : r.graph.slClosedX d = false := by simp [DartCode.slClosedX, hs, hfin]
    have hm : r.graph.sbCname (r.graph.sbP d) ∈ (r.sbParts d).vx.1.2.cornerNames :=
      List.count_pos_iff.mp (by rw [hcnt.1 hcx]; omega)
    unfold slTx
    rw [hcx]
    simp only [Bool.false_eq_true, ite_false]
    rw [hsub]
    exact or_congr_right ⟨fun h' => h'.2, fun h' => ⟨hm, h'⟩⟩

/-- The crossings of the graft of the hub: the new crossings that the box leaves as trees, and the crossings of the
trees of `J I` of the side of the hub. -/
theorem slGraft_cross (c : ℕ × ℕ × Bool) :
    c ∈ (if r.graph.slSide d then (r.sbParts d).xg else (r.sbParts d).yg).crossT ↔
      c ∈ (r.slBoxNew d).flatMap (fun e => e.2.crossT) ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = !r.graph.slSide d ∧ c ∈ f.2.crossT := by
  unfold slBoxNew
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false]
    have hyg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d)
        (r.sbParts d).sL.1 := rfl
    rw [hyg]
    constructor
    · exact ygR_ct_side _ _ _ c
    · rintro (h' | ⟨f, hf, hf1, hc⟩)
      · exact sbStretchCross_in_ygR _ _ _ c h'
      · exact (ygR_right _ _ _ hf hf1).1 c hc
  · simp only [ite_true, Bool.not_true]
    have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1
        ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
    rw [hxg, xgR_ct_side]
    cases (r.sbParts d).sI.1 with
    | none => simp
    | some p => simp [RTree.crossT, RForest.crossT]

/-- The readout leaves of the graft of the hub: those of the trees of `J I` of the side of the hub. -/
theorem slGraft_reads (x : ℕ × ℕ × ℕ) :
    x ∈ (if r.graph.slSide d then (r.sbParts d).xg else (r.sbParts d).yg).readoutsKND ↔
      x ∈ (r.slBoxNew d).flatMap (fun e => e.2.readoutsKND) ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = !r.graph.slSide d ∧ x ∈ f.2.readoutsKND := by
  unfold slBoxNew
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, sbStretchCross_reads, List.not_mem_nil, false_or]
    have hyg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d)
        (r.sbParts d).sL.1 := rfl
    rw [hyg]
    constructor
    · exact ygR_rd_side _ _ _ x
    · rintro ⟨f, hf, hf1, hc⟩
      exact (ygR_right _ _ _ hf hf1).2 x hc
  · simp only [ite_true, Bool.not_true]
    have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1
        ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
    rw [hxg, xgR_rd_side]
    cases (r.sbParts d).sI.1 with
    | none => simp
    | some p => simp [RTree.readoutsKND, RForest.readoutsKND]

variable (hI : RunInv K r) (h : SLShape r d)
  (hU : ubKeep r.graph d (r.graph.sbE₁ d) = false ∧ ubKeep r.graph d (r.graph.sbE₂ d) = false)
  (hfin : r.graph.slFinal d = false)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hI h hU hfin hcnt

/-- **The crossings after the box without the fresh crossings are those after the merge.** -/
theorem slBox_post_cross (c : ℕ × ℕ × Bool) :
    c ∈ ((r.slBoxTrees₀ d).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd).flatMap
      RTree.crossT ↔ c ∈ (r.slPostTrees d).flatMap RTree.crossT :=
  slBox_post_mem hI h hU RTree.crossT Prod.fst (by simp [RTree.crossT, RForest.crossT])
    (fun t c hc => RTree.crossT_keys t c hc)
    (slHubPre_mem hfin hcnt RTree.crossT (fun k s t x => RTree.mem_crossT_substCorner k s t x)) slGraft_cross c

/-- **The readout leaves after the box are those after the merge.** -/
theorem slBox_post_reads (x : ℕ × ℕ × ℕ) :
    x ∈ ((r.slBoxTrees₀ d).map Prod.snd ++ (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd).flatMap
      RTree.readoutsKND ↔ x ∈ (r.slPostTrees d).flatMap RTree.readoutsKND :=
  slBox_post_mem hI h hU RTree.readoutsKND Prod.fst (by simp [RTree.readoutsKND, RForest.readoutsKND])
    (fun t x hx => by obtain ⟨a, b, c⟩ := x; exact readoutsKND_key hx)
    (slHubPre_mem hfin hcnt RTree.readoutsKND (fun k s t x => RTree.mem_readouts_substCorner k s t x))
    slGraft_reads x

end Record

section Bigon

open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The move takes away the stretches of the two darts of the bigon.** -/
theorem sl_sbE_gone {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .shadedLeaf d) :
    ubKeep r.graph d (r.graph.sbE₁ d) = false ∧ ubKeep r.graph d (r.graph.sbE₂ d) = false := by
  obtain ⟨y, y₁, -, hyd, two, -, -, he₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have he₂ : r.graph.sbE₂ d = (e (SymPlGH.Decision.Even.Open.facePerm st.S y₁)).val := by rw [hF, he₁]; rfl
  rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [hyd] at he₁
    rw [hF, hyd] at he₂
    rw [← he₁, he₂]
    simp [ubKeep]
  · rw [hF, hyd] at he₁
    have hyy : SymPlGH.Decision.Even.Open.facePerm st.S (SymPlGH.Decision.Even.Open.facePerm st.S y) = y :=
      (SymPlGH.Decision.Even.Open.facePerm st.S).injective two.second_to_first
    rw [hyy, hyd] at he₂
    rw [← he₁, he₂]
    simp [ubKeep]

end Bigon

end SymPlGH.Paper.Section14Record
