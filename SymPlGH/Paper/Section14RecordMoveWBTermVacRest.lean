module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacVerts

/-!
# The unshaded bigon on records: the legs, corners, letters and readouts after the vacuum step (Theorem 14.10)

After the vacuum step the trees of the diagram of the record are the old ones, the tree of the vertex of `φ i` with the
strip of `[M]` joined above the leaf of the deleted `Q` (`vac_ctrees`). Their legs are the old legs and the two new
legs `a₁`, `a₂` (`vac_legs`), their leaves and readout leaves are the old ones (`vac_leaves`, `vac_readoutWords`),
and the hanging trees are unchanged (`vac_fringes`). The letters of the legs of the record trees are read from the
state trees they match (`letters_of_matches`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The legs of a tree with a tree in place of a leaf -/

theorem flatMap_replace_of_not_mem {α : Type} [DecidableEq α] (a : α) (S : List α) :
    ∀ l : List α, a ∉ l → l.flatMap (fun i => if i = a then S else [i]) = l
  | [], _ => rfl
  | b :: l, h => by
      have hb : b ≠ a := fun e => h (e ▸ List.mem_cons_self)
      simp only [List.flatMap_cons, hb, ↓reduceIte, List.singleton_append]
      rw [flatMap_replace_of_not_mem a S l (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- **A tree with a tree in place of a leaf occurring once has the legs of both.** -/
theorem CTree.legs_substAt_perm (k : ℕ) (S : CTree) (t : CTree) (hk : k ∈ t.leaves) (hnd : t.leaves.Nodup) :
    (t.substAt k S).legs.Perm (t.legs ++ S.legs) := by
  have hi : Sum.inr k ∈ t.items := by
    rw [CTree.leaves_eq_items, List.mem_filterMap] at hk
    obtain ⟨x, hx, e⟩ := hk
    cases x with
    | inl _ => simp at e
    | inr j => simp only [Sum.getRight?_inr, Option.some.injEq] at e; rw [← e]; exact hx
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hi
  have hlv : t.leaves = A.filterMap Sum.getRight? ++ k :: B.filterMap Sum.getRight? := by
    rw [CTree.leaves_eq_items, hAB, List.filterMap_append, List.filterMap_cons]
    rfl
  rw [hlv, List.nodup_append] at hnd
  have hA : Sum.inr k ∉ A := fun h => hnd.2.2 k (List.mem_filterMap.mpr ⟨_, h, rfl⟩) k List.mem_cons_self rfl
  have hB : Sum.inr k ∉ B := fun h => (List.nodup_cons.mp hnd.2.1).1 (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  rw [CTree.legs_eq_items, CTree.legs_eq_items, CTree.legs_eq_items, CTree.items_substAt, hAB, List.flatMap_append,
    List.flatMap_cons, flatMap_replace_of_not_mem _ _ A hA, flatMap_replace_of_not_mem _ _ B hB]
  simp only [↓reduceIte, List.filterMap_append, List.filterMap_cons, Sum.getLeft?_inr]
  exact List.perm_append_comm.append_left _ |>.trans (by simp [List.append_assoc])

/-! ## The trees of the diagram after the vacuum step -/

section Vac

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

/-- The naming after the vacuum step. -/
abbrev vacNm (r : Record) (nm : Naming) (i a₁ a₂ : ℕ) : Naming :=
  vacNaming nm r.vacFreshKey (vacKey (r.vacCross i)) (vacLen r.program (r.vacCross i)) a₁ a₂

theorem vac_fresh (w : RTree) (hw : w ∈ r.rtrees) : ∀ κ ∈ w.keys, ∀ s j, vacNm r nm i a₁ a₂ κ s j = nm κ s j :=
  fun _ hκ s j => vacNaming_of_ne nm _ _ _ a₁ a₂
    (Nat.ne_of_lt (Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨w, hw, hκ⟩))) s j

/-- **The trees of the diagram after the vacuum step**: the old trees, the tree of the vertex of `φ i` with the strip
`([M], [a₁], [a₂])` joined above the leaf of the deleted `Q`. -/
theorem vac_ctrees (hB : Backward r.program) (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length)
    (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup)
    (hk : r.vacCorner i ∈ (r.wbTreeAt (r.graph.vacPhi i)).cornerNames)
    (hrnd : (r.vertexTrees.map Prod.fst).Nodup) :
    (r.vacTrees i M).strandTrees (vacNm r nm i a₁ a₂) =
      r.vertexTrees.map (fun w => (r.graph.shore.getD w.1 false,
        if w.1 = r.graph.vacPhi i then (w.2.toCTree r.program nm).growAt (r.vacCorner i) ([M], [a₁], [a₂])
        else w.2.toCTree r.program nm)) ++
      r.stretches.flatMap fun s => s.2.map fun t => (t.1, t.2.toCTree r.program nm) := by
  have hv : ∀ w ∈ r.vertexTrees, w.2 ∈ r.rtrees := fun w hw => List.mem_append_left _ (List.mem_map_of_mem hw)
  unfold Record.strandTrees Record.vacTrees
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro w hw
    simp only [Function.comp_apply]
    split
    · next h =>
      have htw : r.wbTreeAt (r.graph.vacPhi i) = w.2 := by rw [← h]; exact Record.wbTreeAt_eq hrnd hw
      rw [htw] at hcn hk
      have hcr : ∀ y ∈ r.vacCross i, y.2.1 < r.program.length := fun y hy =>
        RTree.crossAt_lt (hbelow w.2 (hv w hw)) (by rw [Record.vacCross, htw] at hy; exact hy)
      have hj := vacJoin_spec r.program nm r.vacFreshKey M a₁ a₂ (r.vacCross i) hcr
      have hcross : r.vacCross i = w.2.crossAt (r.vacCorner i) := by unfold Record.vacCross; rw [htw]
      rw [hcross] at hj
      simp only [h]
      rw [RTree.toCTree_vacAt r.program _ hB nm _ _ r.vacFreshKey _ [M] [a₁] [a₂] w.2 (hbelow _ (hv w hw))
        (vac_fresh w.2 (hv w hw)) hk hcn (by rw [← hcross]; rw [← hcross] at hj; exact hj)]
    · next h =>
      rw [RTree.toCTree_append r.program _ hB nm _ w.2 (hbelow _ (hv w hw)) (vac_fresh w.2 (hv w hw))]
  · apply List.flatMap_congr
    intro s hs
    apply List.map_congr_left
    intro t ht
    have htr : t.2 ∈ r.rtrees :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem ht⟩)
    rw [RTree.toCTree_append r.program _ hB nm _ t.2 (hbelow _ htr) (vac_fresh t.2 htr)]

end Vac

/-! ## Letters read from the matching state trees -/

theorem wb_mem_zip_map_self {α β : Type} (f : α → β) : ∀ (l : List α) (a : α × β), a ∈ l.zip (l.map f) → f a.1 = a.2
  | [], _, h => by simp at h
  | x :: l, a, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact wb_mem_zip_map_self f l a h

/-- **The legs of a record tree carry the letters of its word** when it matches a state tree read node by node. -/
theorem letters_of_matches {Kt : OpenKit} {s : Bool} {T t : CTree} {ltr : ℕ → Letter} (h : CTree.Matches Kt s T t)
    (hT : T.NodesRead (Kt.strand s) ltr) : ∀ a ∈ t.legs.zip (t.word (Kt.strand s)), ltr a.1 = a.2 := by
  intro a ha
  have hw : t.word (Kt.strand s) = t.legs.map ltr := by
    rw [← h.1.2.1, CTree.word_of_nodesRead T hT, h.1.legs]
  rw [hw] at ha
  exact wb_mem_zip_map_self ltr _ a ha

/-- A member of the second list of a `Forall₂` has a partner in the first. -/
theorem forall₂_partner_left {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, P a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, b, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, ha, p⟩ := forall₂_partner_left rest h'
        exact ⟨a, List.mem_cons_of_mem _ ha, p⟩

theorem wb_lookup_of_mem {β : Type} : ∀ {l : List (ℕ × β)}, (l.map Prod.fst).Nodup → ∀ {p : ℕ × β}, p ∈ l →
    l.lookup p.1 = some p.2
  | [], _, _, h => by simp at h
  | q :: l, hnd, p, h => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with rfl | h'
      · simp [List.lookup]
      · have hne : p.1 ≠ q.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem h')
        have hb : (p.1 == q.1) = false := by simpa using hne
        simp only [List.lookup, hb]
        exact wb_lookup_of_mem hnd.2 h'

/-- **The letters of the legs of the trees of a record** (the conjunct `letters` of `Denotes`) are those of the state
trees they match, when the state trees are read node by node. -/
theorem letters_of_conjuncts {Kt : OpenKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hshore : ∀ d, st.C.shore d = r.graph.shore.getD (e d) false)
    (hV : ∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees)
    (hF : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes d) ((r.stretches.lookup (e d).val).getD []))
    (hNV : ∀ v ∈ st.verts, v.tree.NodesRead (Kt.strand (st.C.shore v.root)) st.ltr)
    (hNF : ∀ d, ∀ f ∈ st.fringes d, f.2.NodesRead (Kt.strand f.1) st.ltr)
    (hstr : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) :
    ∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr a.1 = a.2 := by
  intro t ht
  unfold Record.strandTrees at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    obtain ⟨vs, hperm, hall⟩ := hV
    obtain ⟨v, hv, hroot, hm⟩ := forall₂_partner_left hall hw
    have hsh : st.C.shore v.root = r.graph.shore.getD w.1 false := by rw [hshore, hroot]
    rw [hsh] at hm
    exact letters_of_matches hm (by rw [← hsh]; exact hNV v (hperm.subset hv))
  · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
    set d := e.symm ⟨s.1, hstr.2 s hs⟩ with hd
    have hed : (e d).val = s.1 := by simp [hd]
    have hl := hF d
    rw [hed, wb_lookup_of_mem hstr.1 hs, Option.getD_some] at hl
    obtain ⟨f, hf, hfg, hm⟩ := forall₂_partner_left hl hg
    rw [hfg] at hm
    exact letters_of_matches hm (by rw [← hfg]; exact hNF d f hf)

/-! ## The rest of the denotation after the vacuum step -/

section VacRest

variable {Kt : OpenKit} {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

/-- **The hanging trees after the vacuum step** match as before. -/
theorem vac_fringes {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {fr : Dt → List (Bool × CTree)} (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length)
    (hF : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (fr d) ((r.stretches.lookup (e d).val).getD [])) :
    ∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.vacTrees i M).program (vacNm r nm i a₁ a₂))) (fr d)
        (((r.vacTrees i M).stretches.lookup (e d).val).getD []) := by
  intro d
  show List.Forall₂ _ (fr d) ((r.stretches.lookup (e d).val).getD [])
  refine forall₂_imp_mem_both (hF d) fun f _ g hg ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
  have hgr : g.2 ∈ r.rtrees := by
    cases hl : r.stretches.lookup (e d).val with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      obtain ⟨p, hp, hp'⟩ : ∃ p ∈ r.stretches, p.2 = l := by
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
        exact ⟨_, by rw [e]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by rw [hp']; exact List.mem_map_of_mem hg⟩)
  show CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.program ++ _) _)
  rw [RTree.toCTree_append r.program _ hB nm _ g.2 (hbelow _ hgr) (vac_fresh g.2 hgr)]
  exact h₂

end VacRest

mutual
theorem RTree.readoutLeaves_vacAt (k κQ pQ : ℕ) : ∀ t : RTree, (t.vacAt k κQ pQ).readoutLeaves = t.readoutLeaves
  | .equality cs => by
      simp only [RTree.vacAt, RTree.readoutLeaves]
      exact RForest.readoutLeaves_vacAt k κQ pQ cs
  | .crossing key p inv c => by
      simp only [RTree.vacAt]
      split
      · next h =>
        cases c <;> simp_all [RTree.cornerName?, RTree.readoutLeaves]
      · simp only [RTree.readoutLeaves, RTree.readoutLeaves_vacAt k κQ pQ c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
      simp only [RTree.vacAt]
      split <;> rfl

theorem RForest.readoutLeaves_vacAt (k κQ pQ : ℕ) : ∀ cs : RForest, (cs.vacAt k κQ pQ).readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.vacAt, RForest.readoutLeaves, RTree.readoutLeaves_vacAt k κQ pQ t,
        RForest.readoutLeaves_vacAt k κQ pQ rest]
end

mutual
theorem RTree.readout_keys_lt {b : ℕ} : ∀ t : RTree, t.NodesBelow b →
    ∀ o ∈ t.readoutLeaves, o.1 ∈ t.keys ∧ o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readout_keys_lt cs h o ho
  | .crossing key p _ c, h, o, ho => by
    have := RTree.readout_keys_lt c h.2 o ho
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | .readout key k p d, h, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact ⟨by simp [RTree.keys], h⟩
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readout_keys_lt {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b →
    ∀ o ∈ cs.readoutLeaves, o.1 ∈ cs.keys ∧ o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    simp only [RForest.keys, List.mem_append]
    rcases ho with ho | ho
    · have := RTree.readout_keys_lt t h.1 o ho
      exact ⟨.inl this.1, this.2⟩
    · have := RForest.readout_keys_lt rest h.2 o ho
      exact ⟨.inr this.1, this.2⟩
end

section VacRest2

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

/-- **The readout leaves after the vacuum step** read the strings of their nodes as before. -/
theorem vac_readoutWords (ltr : ℕ → Letter) (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length)
    (hR : ∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
      (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map ltr = r.program.word o.2.2.1) :
    ∀ t ∈ (r.vacTrees i M).rtrees, ∀ o ∈ t.readoutLeaves,
      (names (vacNm r nm i a₁ a₂) o.1 readSide 0 ((r.vacTrees i M).program.word o.2.2.1).length).map ltr =
        (r.vacTrees i M).program.word o.2.2.1 := by
  intro t ht o ho
  obtain ⟨t₀, ht₀, hro⟩ : ∃ t₀ ∈ r.rtrees, t.readoutLeaves = t₀.readoutLeaves := by
    unfold Record.rtrees Record.vacTrees at ht
    simp only [List.map_map] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
      simp only [Function.comp_apply]
      split
      · exact RTree.readoutLeaves_vacAt _ _ _ _
      · rfl
    · exact ⟨t, List.mem_append_right _ ht, rfl⟩
  rw [hro] at ho
  obtain ⟨hk, hlt⟩ := RTree.readout_keys_lt t₀ (hbelow t₀ ht₀) o ho
  have hw : (r.vacTrees i M).program.word o.2.2.1 = r.program.word o.2.2.1 :=
    WordProgram.word_append _ _ hlt
  rw [hw, names_congr nm _ o.1 readSide 0 _ (fun j => vac_fresh (i := i) (a₁ := a₁) (a₂ := a₂) t₀ ht₀ o.1 hk _ j)]
  exact hR t₀ ht₀ o ho

end VacRest2

section VacRest3

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

theorem legs_growAt (k : ℕ) (x : Word × List ℕ × List ℕ) (t : CTree) :
    (t.growAt k x).legs = (t.substAt k (stripOn x k)).legs := by
  rw [CTree.legs_eq_items, CTree.legs_eq_items, CTree.items_growAt]

theorem leaves_growAt (k : ℕ) (x : Word × List ℕ × List ℕ) (t : CTree) : (t.growAt k x).leaves = t.leaves := by
  rw [CTree.leaves_eq_items, CTree.items_growAt, ← CTree.leaves_eq_items, CTree.leaves_substAt]
  have : ∀ l : List ℕ, l.flatMap (fun j => if j = k then (stripOn x k).leaves else [j]) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        simp only [List.flatMap_cons, ih]
        split
        · next h => subst h; simp [stripOn, CTree.leaves]
        · rfl
  exact this _

/-- **The legs after the vacuum step**: the old legs and the two new legs `a₁`, `a₂`. -/
theorem vac_legs (hB : Backward r.program) (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length)
    (hrnd : (r.vertexTrees.map Prod.fst).Nodup) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees)
    (hwφ : w.1 = r.graph.vacPhi i)
    (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup)
    (hk : r.vacCorner i ∈ (r.wbTreeAt (r.graph.vacPhi i)).cornerNames)
    {legs₀ : List ℕ} (hL : legs₀.Perm ((r.ctrees nm).flatMap CTree.legs)) :
    (legs₀ ++ [a₁, a₂]).Perm (((r.vacTrees i M).ctrees (vacNm r nm i a₁ a₂)).flatMap CTree.legs) := by
  have htw : r.wbTreeAt (r.graph.vacPhi i) = w.2 := by rw [← hwφ]; exact Record.wbTreeAt_eq hrnd hw
  rw [Record.ctrees_eq, vac_ctrees (M := M) hB hbelow hcn hk hrnd]
  rw [htw] at hcn hk
  rw [Record.ctrees_eq] at hL
  unfold Record.strandTrees at hL
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hw
  have hnd := hrnd
  rw [e, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hne₁ : ∀ w' ∈ l₁, w'.1 ≠ r.graph.vacPhi i := fun w' h' he =>
    hnd.2.2 _ (List.mem_map_of_mem h') _ List.mem_cons_self (he.trans hwφ.symm)
  have hne₂ : ∀ w' ∈ l₂, w'.1 ≠ r.graph.vacPhi i := fun w' h' he =>
    (List.nodup_cons.mp hnd.2.1).1 ((he.trans hwφ.symm) ▸ List.mem_map_of_mem h')
  have hperm := CTree.legs_substAt_perm (r.vacCorner i) (stripOn ([M], [a₁], [a₂]) (r.vacCorner i))
    (w.2.toCTree r.program nm) (by rw [RTree.leaves_toCTree]; exact hk) (by rw [RTree.leaves_toCTree]; exact hcn)
  have hS : (stripOn ([M], [a₁], [a₂]) (r.vacCorner i)).legs = [a₁, a₂] := by simp [stripOn, CTree.legs]
  rw [hS] at hperm
  rw [e] at hL ⊢
  have c₁ : (l₁.map fun w => (r.graph.shore.getD w.1 false,
      if w.1 = r.graph.vacPhi i then (w.2.toCTree r.program nm).growAt (r.vacCorner i) ([M], [a₁], [a₂])
      else w.2.toCTree r.program nm)) = l₁.map fun w => (r.graph.shore.getD w.1 false, w.2.toCTree r.program nm) :=
    List.map_congr_left fun w' h' => by simp [hne₁ w' h']
  have c₂ : (l₂.map fun w => (r.graph.shore.getD w.1 false,
      if w.1 = r.graph.vacPhi i then (w.2.toCTree r.program nm).growAt (r.vacCorner i) ([M], [a₁], [a₂])
      else w.2.toCTree r.program nm)) = l₂.map fun w => (r.graph.shore.getD w.1 false, w.2.toCTree r.program nm) :=
    List.map_congr_left fun w' h' => by simp [hne₂ w' h']
  simp only [List.map_append, List.map_cons] at hL ⊢
  rw [c₁, c₂]
  simp only [hwφ, ↓reduceIte, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons] at hL ⊢
  rw [legs_growAt]
  refine (hL.append_right _).trans ?_
  rw [List.perm_iff_count] at hperm ⊢
  intro a
  have := hperm a
  simp only [List.count_append] at this ⊢
  omega

end VacRest3

section VacRest4

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

/-- **The leaves of the trees after the vacuum step** are the old ones. -/
theorem vac_leaves (hB : Backward r.program) (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length)
    (hrnd : (r.vertexTrees.map Prod.fst).Nodup) (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup)
    (hk : r.vacCorner i ∈ (r.wbTreeAt (r.graph.vacPhi i)).cornerNames) :
    ((r.vacTrees i M).ctrees (vacNm r nm i a₁ a₂)).flatMap CTree.leaves = (r.ctrees nm).flatMap CTree.leaves := by
  rw [Record.ctrees_eq, Record.ctrees_eq, vac_ctrees (M := M) hB hbelow hcn hk hrnd]
  unfold Record.strandTrees
  simp only [List.map_append, List.map_map, List.flatMap_append, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro w _
  simp only [Function.comp_apply]
  split
  · exact leaves_growAt _ _ _
  · rfl

/-- **The corners after the vacuum step**, with the vertex records `vacVerts` of the state: as before. -/
theorem vac_corners {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {v₀ : Dt}
    (hB : Backward r.program) (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length)
    (hrnd : (r.vertexTrees.map Prod.fst).Nodup) (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup)
    (hk : r.vacCorner i ∈ (r.wbTreeAt (r.graph.vacPhi i)).cornerNames)
    (hC : st.corners.Perm ((r.ctrees nm).flatMap CTree.leaves ++ st.verts.map fun v => st.cname v.root)) :
    st.corners.Perm (((r.vacTrees i M).ctrees (vacNm r nm i a₁ a₂)).flatMap CTree.leaves ++
      (vacVerts v₀ (r.vacCorner i) ([M], [a₁], [a₂]) st.verts).map fun v => st.cname v.root) := by
  rw [vac_leaves (M := M) hB hbelow hrnd hcn hk]
  have : (vacVerts v₀ (r.vacCorner i) ([M], [a₁], [a₂]) st.verts).map (fun v => st.cname v.root) =
      st.verts.map fun v => st.cname v.root := by
    unfold vacVerts
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply]
    split <;> rfl
  rw [this]
  exact hC

end VacRest4

end SymPlGH.Paper.Section14Record
