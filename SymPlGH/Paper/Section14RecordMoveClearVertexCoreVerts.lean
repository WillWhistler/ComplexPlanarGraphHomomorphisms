module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCore

/-!
# The trees of the vertices of a state cleared at one vertex (proof of Theorem 14.10, `Clearing`)

The record of the cleared vertex is matched by the cleared tree of the record (the chains after the grafts under one
equality tensor), the other records of the state by the trees of the other vertices, which the clearing does not
touch (`VertexClearedAt.verts_match`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem le_foldr_max_cv : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max_cv h).trans (le_max_right _ _)

/-- The keys of the trees of a record lie below its fresh key. -/
theorem keys_lt_freshKey {r : Record} {t : RTree} (ht : t ∈ r.trees) {κ : ℕ} (hκ : κ ∈ t.keys) :
    κ < r.freshKey := by
  have : κ ∈ (r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩)
  have := le_foldr_max_cv this
  unfold Record.freshKey
  omega

theorem forall₂_set {α β : Type} {R R' : α → β → Prop} {l : List α} {l' : List β} (i : ℕ) (a : α) (b : β)
    (h : List.Forall₂ R l l') (hab : R' a b)
    (hj : ∀ j (hj : j < l.length) (hj' : j < l'.length), j ≠ i → R' l[j] l'[j]) :
    List.Forall₂ R' (l.set i a) (l'.set i b) := by
  have hlen := h.length_eq
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlen], fun j h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_set]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]; exact hab
  · simp only [hij, ↓reduceIte]
    exact hj j (by simpa using h₁) (by simpa using h₂) (Ne.symm hij)

/-- **The program of the clearing extends the old one.** -/
theorem clearData_program {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
    (h : r.clearData x = some (ρ, ch, gp, ws)) (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program) :
    Backward ws ∧ ∃ more, ws = r.program ++ more := by
  obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some h
  set v := r.vertexTrees[r.hubIndex x]
  have hmem : v.2 ∈ r.trees := by
    simp only [Record.trees, List.mem_append, List.mem_map]
    exact .inl ⟨v, List.getElem_mem hi, rfl⟩
  have hn : (rerootAt r.graph r.freshKey x ρ v.2).NodesBelow r.program.length := by
    unfold rerootAt
    split_ifs with hc
    · exact (RTree.rerootIn_facts r.program r.freshKey (r.graph.cname x) v.2 (.corner (r.graph.cname ρ))
        (fun κ hκ => keys_lt_freshKey hmem hκ)
        (hbelow _ hmem) (hfit _ hmem) (by simp [RTree.keys]) trivial trivial).2.1
    · exact hbelow _ hmem
  obtain ⟨h₁, h₂, -⟩ := RTree.bare_ext _ none (r.program, r.freshKey + r.freshKey) hB hn (by simp)
  rw [hws]
  exact ⟨h₁, h₂⟩

theorem dropWhile_eq_drop_cv {α : Type} (p : α → Bool) (l : List α) :
    l.dropWhile p = l.drop (l.takeWhile p).length := by
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  have : (l.takeWhile p ++ l.dropWhile p).drop (l.takeWhile p).length = l.dropWhile p := List.drop_left
  rw [h] at this
  exact this.symm

theorem perm_set_of_perm_cv {α : Type} {vs L : List α} {u a : α} {i : ℕ} (hi : i < vs.length) (hvi : vs[i] = u)
    (h : vs.Perm (u :: L)) : (vs.set i a).Perm (a :: L) := by
  have e₁ : vs.set i a = vs.take i ++ a :: vs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos hi]
  have e₂ : vs = vs.take i ++ u :: vs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i vs]
    rw [List.drop_eq_getElem_cons hi, hvi]
  have h₁ : (u :: (vs.take i ++ vs.drop (i + 1))).Perm (u :: L) := by
    have := h
    rw [e₂] at this
    exact List.perm_middle.symm.trans this
  have h₂ := (List.perm_cons u).mp h₁
  rw [e₁]
  exact List.perm_middle.trans (h₂.cons a)

theorem names_ren_cv {nm g : Naming} {σ : ℕ → ℕ} {key : ℕ} (h : ∀ s i, g key s i = σ (nm key s i))
    (side start len : ℕ) : names g key side start len = (names nm key side start len).map σ := by
  simp [names, h]

/-- **The legs of a reading under a naming that renames some keys by `σ`**, when `σ` fixes the old legs. -/
theorem readingLegs_ren (ws more : WordProgram) {nm g : Naming} {σ : ℕ → ℕ} (l : List RItem)
    (hl : ∀ it ∈ l, it.node < ws.length)
    (hg : ∀ it ∈ l, g it.key = nm it.key ∨ ∀ s i, g it.key s i = σ (nm it.key s i))
    (hfix : ∀ n ∈ readingLegs ws nm l, σ n = n) :
    readingLegs (ws ++ more) g l = readingLegs ws nm l := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  rcases hg it hit with h | h
  · exact RItem.legs_append _ _ _ _ it (hl it hit) fun s i => by rw [h]
  · simp only [RItem.legs, WordProgram.word_append ws more (hl it hit)]
    rw [names_ren_cv h]
    refine (List.map_congr_left fun n hn => hfix n ?_).trans (List.map_id' _)
    exact List.mem_flatMap.mpr ⟨it, hit, hn⟩

/-- **The trees of the vertices after the clearing match the records of the cleared state.** -/
theorem VertexClearedAt.verts_match {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm g : Naming} {e : Dt ≃ Fin r.graph.count}
    {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree} {gpR : List (Option ℕ)}
    {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) (hu : UInv Kt letters decs PM S)
    (hB : Backward r.program) (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (hL : ∀ d, (e (S.S.left d)).val = r.graph.left.getD (e d) 0) {vs : List (VRec Dt)} (hvp : vs.Perm S.verts)
    (hvF : List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) => (e v.root).val = w.1 ∧
      CTree.Matches Kt (S.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees) :
    ∃ vs' : List (VRec Dt), vs'.Perm S₃.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (S₃.C.shore v.root) v.tree (w.2.toCTree ws g)) vs'
        (r.clearVertex (e x).val).vertexTrees := by
  obtain ⟨hBw, more, hmore⟩ := clearData_program h.data hB hbelow hfit
  obtain ⟨hvt, -⟩ := Record.clearVertex_some h.data
  have hsh : S₃.C.shore = S.C.shore := OState.shore_of_base h.base
  obtain ⟨L, hL₁, hL₂⟩ := h.verts
  obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem (hvp.mem_iff.mpr h.hub)
  have hidx := hub_index hL hu (fun v w hvw => hvw.1) hvp hvF h.hub h.mem hi hvi
  rw [hvt, hidx]
  refine ⟨vs.set i ⟨x, dsx, .copy (CForest.ofList (chS.drop (graftCount chR)))⟩,
    (perm_set_of_perm_cv hi hvi (hvp.trans hL₁)).trans hL₂.symm, forall₂_set i _ _ hvF ⟨rfl, ?_⟩ ?_⟩
  · rw [hsh]
    refine collapse_matches Kt _ ws g ?_ (fun c hc => h.nonEmpty c (List.mem_of_mem_drop hc))
    rw [dropWhile_eq_drop_cv]
    exact (List.forall₂_drop _ h.chains).imp fun {_ _} hc => ⟨hc.2.2.1, hc.2.2.2⟩
  · intro j hj hj' hji
    have hF := List.forall₂_iff_get.mp hvF
    have hFj := hF.2 j hj hj'
    simp only [List.get_eq_getElem] at hFj
    refine ⟨hFj.1, ?_⟩
    rw [hsh, hmore]
    have hmem : r.vertexTrees[j].2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem hj', rfl⟩
    rw [RTree.toCTree_congr _ nm g _ fun κ hκ => h.keep_verts j hj' (hidx ▸ hji) κ hκ]
    exact matches_keep hB (fun _ _ => rfl) (hbelow _ hmem) (fun κ hκ => keys_lt_freshKey hmem hκ) hFj.2

theorem lookup_modify_first_cv (i j : ℕ) (more : List (Bool × RTree)) :
    ∀ ss : List (ℕ × List (Bool × RTree)), ss.findIdx (fun s => s.1 == i) < ss.length →
      (((ss.modify (ss.findIdx fun s => s.1 == i) fun s => (s.1, s.2 ++ more)).lookup j).getD []) =
        if j = i then (ss.lookup j).getD [] ++ more else (ss.lookup j).getD []
  | [], h => by simp at h
  | s :: ss, h => by
    obtain ⟨k, v⟩ := s
    by_cases hk : k = i
    · subst hk
      have e : (((k, v) :: ss).findIdx fun s => s.1 == k) = 0 := by simp [List.findIdx_cons]
      rw [e]
      simp only [List.modify_zero_cons, List.lookup_cons]
      by_cases hj : j = k
      · subst hj; simp
      · have hjk : (j == k) = false := by simpa using hj
        simp [hjk, hj]
    · have e : (((k, v) :: ss).findIdx fun s => s.1 == i) = (ss.findIdx fun s => s.1 == i) + 1 := by
        simp [List.findIdx_cons, hk]
      rw [e] at h ⊢
      simp only [List.length_cons] at h
      have ih := lookup_modify_first_cv i j more ss (by omega)
      simp only [List.modify_succ_cons, List.lookup_cons]
      by_cases hj : j = k
      · subst hj
        simp [hk]
      · have hjk : (j == k) = false := by simpa using hj
        simp only [hjk, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem appendStretch_lookup (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) (j : ℕ) :
    ((appendStretch ss i more).lookup j).getD [] =
      if j = i then (ss.lookup j).getD [] ++ more else (ss.lookup j).getD [] := by
  unfold appendStretch
  by_cases h₁ : ss.findIdx (fun s => s.1 == i) < ss.length
  · rw [if_pos h₁]
    exact lookup_modify_first_cv i j more ss h₁
  · rw [if_neg h₁]
    have hall : ∀ y ∈ ss, (y.1 == i) = false := by
      apply List.findIdx_eq_length.mp
      have := List.findIdx_le_length (p := fun s => s.1 == i) (xs := ss)
      omega
    have hn : ss.lookup i = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have := hall p hp
      have hne : p.1 ≠ i := by simpa using this
      simpa [bne] using Ne.symm hne
    by_cases hm : more = []
    · subst hm
      rw [if_pos rfl]
      split_ifs with hj
      · simp
      · rfl
    · rw [if_neg hm, List.lookup_append]
      split_ifs with hj
      · subst hj
        rw [hn]
        simp
      · have hj' : (j == i) = false := by simpa using hj
        cases hl : ss.lookup j with
        | none => simp [List.lookup_cons, hj']
        | some v => simp

theorem lookup_some_mem_cv {β : Type} : ∀ {ss : List (ℕ × β)} {k : ℕ} {l : β}, ss.lookup k = some l →
    ∃ s ∈ ss, s.2 = l
  | [], _, _, h => by simp at h
  | (k', v) :: ss, k, l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · simp only [Option.some.injEq] at h
      exact ⟨(k', v), List.mem_cons_self, h⟩
    · obtain ⟨s, hs, hs'⟩ := lookup_some_mem_cv h
      exact ⟨s, List.mem_cons_of_mem _ hs, hs'⟩

theorem forall₂_imp_right_mem {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → (∀ a b, b ∈ l' → R a b → S a b) → List.Forall₂ S l l'
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons (h _ _ List.mem_cons_self h₁)
      (forall₂_imp_right_mem h₂ fun a b hb hab => h a b (List.mem_cons_of_mem _ hb) hab)

theorem takeWhile_eq_take_cv {α : Type} (p : α → Bool) (l : List α) :
    l.takeWhile p = l.take (l.takeWhile p).length := by
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  have : (l.takeWhile p ++ l.dropWhile p).take (l.takeWhile p).length = l.takeWhile p := List.take_left
  rw [h] at this
  exact this.symm

/-- **The stretches after the clearing match the fringes of the cleared state.** -/
theorem VertexClearedAt.fringes_match {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hB : Backward r.program) (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (hR : ∀ d, (e (S.S.right d)).val = r.graph.right.getD (e d) 0)
    (hS : ∀ d, S.C.shore d = r.graph.shore.getD (e d) false)
    (hfr : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (t : Bool × RTree) => f.1 = t.1 ∧
      CTree.Matches Kt f.1 f.2 (t.2.toCTree r.program nm)) (S.fringes d) ((r.stretches.lookup (e d).val).getD [])) :
    ∀ d, List.Forall₂ (fun (f : Bool × CTree) (t : Bool × RTree) => f.1 = t.1 ∧
      CTree.Matches Kt f.1 f.2 (t.2.toCTree ws g)) (S₃.fringes d)
        (((r.clearVertex (e x).val).stretches.lookup (e d).val).getD []) := by
  obtain ⟨hBw, more, hmore⟩ := clearData_program h.data hB hbelow hfit
  obtain ⟨-, hst, -⟩ := Record.clearVertex_some h.data
  intro d
  rw [hst, appendStretch_lookup, h.fringes]
  have hold : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (t : Bool × RTree) => f.1 = t.1 ∧
      CTree.Matches Kt f.1 f.2 (t.2.toCTree ws g)) (S.fringes d) ((r.stretches.lookup (e d).val).getD []) := by
    intro d
    refine forall₂_imp_right_mem (hfr d) fun f t ht hft => ⟨hft.1, ?_⟩
    have hmem : t.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_flatMap, List.mem_map]
      refine .inr ?_
      cases hl : r.stretches.lookup (e d).val with
      | none => rw [hl] at ht; simp at ht
      | some l =>
        rw [hl] at ht
        obtain ⟨s, hs, hs'⟩ := lookup_some_mem_cv hl
        exact ⟨s, hs, t, by rw [hs']; exact ht, rfl⟩
    rw [hmore]
    have hkeep : ∀ κ ∈ t.2.keys, g κ = nm κ := by
      cases hl : r.stretches.lookup (e d).val with
      | none => rw [hl] at ht; simp at ht
      | some l =>
        rw [hl] at ht
        obtain ⟨s, hs, hs'⟩ := lookup_some_mem_cv hl
        exact h.keep_str s hs t (by rw [hs']; exact ht)
    rw [RTree.toCTree_congr _ nm g _ hkeep]
    exact matches_keep hB (fun _ _ => rfl) (hbelow _ hmem) (fun κ hκ => keys_lt_freshKey hmem hκ) hft.2
  by_cases hd : d = S.S.right x
  · subst hd
    rw [Function.update_self]
    have hRx : (e (S.S.right x)).val = r.graph.R (e x).val := hR x
    rw [if_pos hRx]
    refine List.rel_append (hold _) ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, takeWhile_eq_take_cv]
    have hc := List.forall₂_take (graftCount chR) h.chains
    exact (forall₂_swap hc).imp fun {c rc} hcr => ⟨by simp only; rw [hS x], hcr.2.2.1, hcr.2.2.2⟩
  · rw [Function.update_of_ne hd]
    have hne : (e d).val ≠ r.graph.R (e x).val := by
      show _ ≠ r.graph.right.getD _ 0
      rw [← hR x]
      exact fun h' => hd (e.injective (Fin.ext h'))
    rw [if_neg hne]
    exact hold d

end SymPlGH.Paper.Section14Record
