module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreDenotes
public import SymPlGH.Paper.Section14RecordMoveShadedTreesReadout
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts

/-!
# The readout leaves of the cleared tree read the strings of their nodes (proof of Theorem 14.10, `Clearing`)

The word of the tree of a readout leaf depends only on its listed readout and the strings it absorbed
(`readoutC_word_cv`). A readout leaf reads the string of its node when that word is the string of the node
(`ReadoutOk`); this holds as the program grows (`ReadoutOk.append`), and when a crossing is absorbed into the leaf
(`ReadoutOk.absorb`); so the clearing keeps it (`RTree.bare_readoutOk`). When the word of a tree is read on its legs,
a readout leaf with this property reads the string of its node on its legs (`RTree.names_of_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- The word of the tree of a readout leaf with the listed readout `k` and the absorbed strings `Xs`. -/
def rdWord (K : StrandKit) (k : ℕ) : List Word → Word
  | [] => K.decWord k
  | X :: Xs => WordNode.dualWord X ++ (rdWord K k Xs ++ X)

theorem readoutC_word_cv (K : StrandKit) (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), (readoutC nm key k Xs start len).word K = rdWord K k Xs
  | [], _, _ => rfl
  | X :: Xs, start, len => by
    simp only [readoutC, CTree.word, rdWord, readoutC_word_cv K nm key k Xs]

/-- **A readout leaf reads the string of its node**: the word of its tree is the string of its node. -/
def ReadoutOk (K : StrandKit) (ws : WordProgram) (o : ℕ × ℕ × ℕ × ℕ) : Prop :=
  rdWord K o.2.1 (peel ws o.2.2.1 o.2.2.2).1 = ws.word o.2.2.1

theorem readout_word (K : StrandKit) (ws : WordProgram) (nm : Naming) (o : ℕ × ℕ × ℕ × ℕ) :
    ((RTree.readout o.1 o.2.1 o.2.2.1 o.2.2.2).toCTree ws nm).word K = rdWord K o.2.1 (peel ws o.2.2.1 o.2.2.2).1 :=
  readoutC_word_cv K nm _ _ _ _ _

theorem ReadoutOk.append {K : StrandKit} {ws : WordProgram} (more : WordProgram) (hB : Backward ws)
    {o : ℕ × ℕ × ℕ × ℕ} (ho : o.2.2.1 < ws.length) (h : ReadoutOk K ws o) : ReadoutOk K (ws ++ more) o := by
  unfold ReadoutOk at h ⊢
  rw [peel_append ws more hB _ _ ho, WordProgram.word_append ws more ho]
  exact h

theorem ReadoutOk.absorb {K : StrandKit} {ws : WordProgram} (hB : Backward ws) {P z : ℕ} (hP : P < ws.length)
    (hz : z < ws.length) {key k d : ℕ} (h : ReadoutOk K ws (key, k, z, d)) (key' : ℕ) :
    ReadoutOk K (ws ++ absorbNodes ws P z false) (key', k, ws.length + 2, d + 1) := by
  unfold ReadoutOk at h ⊢
  simp only at h ⊢
  rw [peel_absorbNodes ws hB P z d false hP hz, word_absorbNodes ws P z false hP hz]
  simp only [rdWord, h, List.append_assoc]

mutual
/-- **The clearing keeps the readout leaves reading the strings of their nodes.** -/
theorem RTree.bare_readoutOk (K : StrandKit) : ∀ (t : RTree) (acc : Option ℕ) (s : BState), Backward s.1 →
    t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∀ o ∈ t.readoutLeaves, ReadoutOk K s.1 o) →
    ∀ c ∈ (t.bare acc s).1, ∀ o ∈ c.readoutLeaves, ReadoutOk K (t.bare acc s).2.1 o
  | .equality .nil, none, s, _, _, _, _ => by
    intro c hc o ho
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  | .equality .nil, some P, s, _, _, _, _ => by
    intro c hc o ho
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
  | .equality (.cons t rest), acc, s, hB, hn, hacc, hr => by
    have := RForest.bare_readoutOk K (.cons t rest) acc s hB hn hacc hr
    simpa only [RTree.bare_equality_cons] using this
  | .crossing _ p inv c, acc, s, hB, hn, hacc, hr => by
    obtain ⟨⟨more, hmore⟩, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hmore]; simp
    have hr₁ : ∀ o ∈ c.readoutLeaves, ReadoutOk K (pushNode s.1 acc p inv).2 o := by
      intro o ho
      rw [hmore]
      exact (hr o ho).append more hB ((RTree.readoutLeaves_spec_m2d c hn.2 o ho).2)
    have ih := RTree.bare_readoutOk K c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt) hr₁
    rw [RTree.bare_crossing]
    exact ih
  | .readout key k z d, none, s, _, _, _, hr => by
    intro c hc o ho
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    exact hr o ho
  | .readout key k z d, some P, s, hB, hn, hacc, hr => by
    intro c hc o ho
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    have e : (RTree.bare (some P) (.readout key k z d) s).2.1 = s.1 ++ absorbNodes s.1 P z false := rfl
    rw [e]
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact (hr (key, k, z, d) (by simp [RTree.readoutLeaves])).absorb hB hP hz s.2
  | .corner _, none, s, _, _, _, _ => by
    intro c hc o ho
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.readoutLeaves] at ho
  | .corner _, some P, s, _, _, _, _ => by
    intro c hc o ho
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc; simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho

theorem RForest.bare_readoutOk (K : StrandKit) : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∀ o ∈ cs.readoutLeaves, ReadoutOk K s.1 o) →
    ∀ c ∈ (cs.bare acc s).1, ∀ o ∈ c.readoutLeaves, ReadoutOk K (cs.bare acc s).2.1 o
  | .nil, _, _, _, _, _, _ => by intro c hc; simp [RForest.bare] at hc
  | .cons t rest, acc, s, hB, hn, hacc, hr => by
    obtain ⟨hB₁, ⟨m₁, hm₁⟩, hc₁⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    have hr₁ : ∀ o ∈ rest.readoutLeaves, ReadoutOk K (t.bare acc s).2.1 o := by
      intro o ho
      rw [hm₁]
      exact (hr o (by simp [RForest.readoutLeaves, ho])).append m₁ hB ((RForest.readoutLeaves_spec_m2d rest hn.2 o ho).2)
    have ih₁ := RTree.bare_readoutOk K t acc s hB hn.1 hacc (fun o ho => hr o (by simp [RForest.readoutLeaves, ho]))
    have ih₂ := RForest.bare_readoutOk K rest acc (t.bare acc s).2 hB₁
      (RForest.nodesBelow_mono hl₁ rest hn.2) (fun P hP => by have := hacc P hP; omega) hr₁
    obtain ⟨-, ⟨m₂, hm₂⟩, -⟩ := RForest.bare_ext rest acc (t.bare acc s).2 hB₁
      (RForest.nodesBelow_mono hl₁ rest hn.2) (fun P hP => by have := hacc P hP; omega)
    rw [RForest.bare_cons]
    intro c hc o ho
    rcases List.mem_append.mp hc with hc | hc
    · rw [hm₂]
      exact (ih₁ c hc o ho).append m₂ hB₁ ((RTree.readoutLeaves_spec_m2d c (hc₁ c hc).1 o ho).2)
    · exact ih₂ c hc o ho
end


mutual
/-- **A readout leaf of a tree whose word is read on its legs reads the word of its own tree on its legs.** -/
theorem RTree.names_of_letters (K : StrandKit) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ t : RTree, LegsOneEach K (t.toCTree ws nm) → (t.toCTree ws nm).word K = (t.toCTree ws nm).legs.map ltr →
      t.ReadoutsFit ws → ∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr =
        ((RTree.readout o.1 o.2.1 o.2.2.1 o.2.2.2).toCTree ws nm).word K
  | .equality cs, ha, hw, hf, o, ho => by
    simp only [RTree.toCTree, LegsOneEach, CTree.word, CTree.legs] at ha hw
    exact RForest.names_of_letters K ws nm ltr cs ha hw hf o ho
  | .crossing key p inv c, ha, hw, hf, o, ho => by
    simp only [RTree.toCTree, LegsOneEach, CTree.word, CTree.legs] at ha hw
    obtain ⟨h₁, h₂, h₃⟩ := ha
    have s₁ := map_split_sb ltr (by rw [h₁, dualWord_length]) hw
    have s₂ := map_split_sb ltr (LegsOneEach.length K _ h₃) s₁.2
    exact RTree.names_of_letters K ws nm ltr c h₃ s₂.1 hf o ho
  | .readout key k p d, _, hw, hf, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    rw [hw]
    simp only [RTree.toCTree]
    rw [readoutC_legs_sb nm key k _ 0 _ hf]
  | .corner _, _, _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.names_of_letters (K : StrandKit) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ cs : RForest, LegsOneEachF K (cs.toCForest ws nm) →
      (cs.toCForest ws nm).word K = (cs.toCForest ws nm).legs.map ltr →
      RTree.ReadoutsFit.RForest.ReadoutsFit ws cs → ∀ o ∈ cs.readoutLeaves,
        (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr =
          ((RTree.readout o.1 o.2.1 o.2.2.1 o.2.2.2).toCTree ws nm).word K
  | .nil, _, _, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, ha, hw, hf, o, ho => by
    simp only [RForest.toCForest, LegsOneEachF, CForest.word, CForest.legs] at ha hw
    have s := map_split_sb ltr (LegsOneEach.length K _ ha.1) hw
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.names_of_letters K ws nm ltr t ha.1 s.1 hf.1 o ho
    · exact RForest.names_of_letters K ws nm ltr rest ha.2 s.2 hf.2 o ho
end


variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem shore_leftInv_pow (st : OState Dt) : ∀ (n : ℕ) (y : Dt), st.C.shore ((st.S.left⁻¹ ^ n) y) = st.C.shore y
  | 0, y => rfl
  | n + 1, y => by
    rw [pow_succ', Equiv.Perm.mul_apply, ← shore_leftInv_pow st n y]
    have := st.C.shoreAtVertex (st.S.left⁻¹ ((st.S.left⁻¹ ^ n) y))
    have e : st.S.left (st.S.left⁻¹ ((st.S.left⁻¹ ^ n) y)) = (st.S.left⁻¹ ^ n) y := by simp
    rw [e] at this
    exact this.symm

theorem shore_of_mem_vert {letters : List ℕ} {decs : Bool → List ℕ} {Kt : OpenKit}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState Dt} (hu : UInv Kt letters decs PM st)
    {v : VRec Dt} (hv : v ∈ st.verts) {y : Dt} (hy : y ∈ v.root :: v.ds) : st.C.shore y = st.C.shore v.root := by
  rcases List.mem_cons.mp hy with rfl | hy
  · rfl
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have e := cycle_getElem? (uinv_vert_cycle hu hv) k hk
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
    rw [e, shore_leftInv_pow]

theorem forall₂_mem_left_mem {α β : Type} {R : α → β → Prop} : ∀ {A : List α} {B : List β}, List.Forall₂ R A B →
    ∀ a ∈ A, ∃ b ∈ B, R a b
  | [], [], .nil, _, ha => by simp at ha
  | _ :: _, b :: _, .cons h₁ h₂, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self, h₁⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_mem_left_mem h₂ a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem ofList_split (K : StrandKit) (ltr : ℕ → Letter) : ∀ (L : List CTree), (∀ c ∈ L, LegsOneEach K c) →
    (CTree.copy (CForest.ofList L)).word K = (CTree.copy (CForest.ofList L)).legs.map ltr →
    ∀ c ∈ L, c.word K = c.legs.map ltr
  | [], _, _, c, hc => by simp at hc
  | a :: L, hL, hw, c, hc => by
    simp only [CForest.ofList, CTree.word, CForest.word, CTree.legs, CForest.legs] at hw
    have s := map_split_sb ltr (LegsOneEach.length K _ (hL a List.mem_cons_self)) hw
    rcases List.mem_cons.mp hc with rfl | hc
    · exact s.1
    · exact ofList_split K ltr L (fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')) s.2 c hc

theorem ofList_wf (K : StrandKit) (letters : List ℕ) : ∀ (L : List CTree),
    (CTree.copy (CForest.ofList L)).WF K letters → ∀ c ∈ L, c.WF K letters
  | [], _, c, hc => by simp at hc
  | a :: L, h, c, hc => by
    simp only [CForest.ofList, CTree.WF, CForest.WF] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ofList_wf K letters L h.2 c hc

theorem mem_modify_cv {α : Type} (f : α → α) : ∀ (l : List α) (n : ℕ) (a : α), a ∈ l.modify n f →
    a ∈ l ∨ ∃ b ∈ l, a = f b
  | [], _, _, h => by simp at h
  | b :: l, 0, a, h => by
    simp only [List.modify_zero_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr ⟨b, List.mem_cons_self, rfl⟩
    · exact .inl (List.mem_cons_of_mem _ h)
  | b :: l, n + 1, a, h => by
    simp only [List.modify_succ_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases mem_modify_cv f l n a h with h | ⟨c, hc, rfl⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨c, List.mem_cons_of_mem _ hc, rfl⟩

theorem mem_appendStretch (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree))
    {s : ℕ × List (Bool × RTree)} (hs : s ∈ appendStretch ss i more) {t : Bool × RTree} (ht : t ∈ s.2) :
    (∃ s₀ ∈ ss, t ∈ s₀.2) ∨ t ∈ more := by
  unfold appendStretch at hs
  split_ifs at hs with h₁ h₂
  · rcases mem_modify_cv _ ss _ s hs with hs | ⟨b, hb, rfl⟩
    · exact .inl ⟨s, hs, ht⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact .inl ⟨b, hb, ht⟩
      · exact .inr ht
  · exact .inl ⟨s, hs, ht⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact .inl ⟨s, hs, ht⟩
    · simp at hs; subst hs; exact .inr ht


section Words

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

/-- **The readout leaves of the cleared record read the strings of their nodes** in the cleared state. -/
theorem VertexClearedAt.readoutWords_new {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hD : DenotesE Kt K r nm e S) (hu : UInv Kt letters decs PM S) (hu₃ : UInv Kt letters decs PM S₃)
    (hI : StageInv K letters r) :
    ∀ t ∈ (r.clearVertex (e x).val).rtrees, ∀ o ∈ t.readoutLeaves,
      (names g o.1 readSide 0 ((r.clearVertex (e x).val).program.word o.2.2.1).length).map S₃.ltr =
        (r.clearVertex (e x).val).program.word o.2.2.1 := by
  obtain ⟨-, ⟨hL, -, -, -, -, ⟨vs, hvp, hvF⟩, -, -⟩, -, hro₀, -, -⟩ := hD
  obtain ⟨hBw, more, hmore⟩ := clearData_program h.data hI.backward hI.treesBelow hI.fit
  obtain ⟨hvt, hst, -, hprog, -, -⟩ := Record.clearVertex_some h.data
  obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some h.data
  have hsh₃ : S₃.C.shore = S.C.shore := OState.shore_of_base h.base
  have hshx : S.C.shore x = S.C.shore u.root := shore_of_mem_vert hu h.hub h.mem
  set Kx := Kt.strand (S.C.shore x) with hKx
  -- the readout leaves of the old trees
  have hold : ∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
      (names g o.1 readSide 0 (ws.word o.2.2.1).length).map S₃.ltr = ws.word o.2.2.1 := by
    intro t ht o ho
    obtain ⟨hk, hp⟩ := RTree.readoutLeaves_spec_m2d t (hI.treesBelow t ht) o ho
    rw [hmore, WordProgram.word_append _ _ hp, h.ltr]
    rcases h.naming _ (keys_lt_freshKey ht hk) with hg | hg
    · have hng : names g o.1 = names nm o.1 := by
        funext side start len
        unfold names
        rw [hg]
      rw [hng]
      exact hro₀ t ht o ho
    · rw [names_ren_cv hg, List.map_map]
      rw [show S.ltr ∘ σ = S.ltr from funext h.ren_ltr]
      exact hro₀ t ht o ho
  -- the old tree of the vertex
  obtain ⟨i, hi', hvi⟩ := List.getElem_of_mem (hvp.mem_iff.mpr h.hub)
  have hidx := hub_index hL hu (fun v w hvw => hvw.1) hvp hvF h.hub h.mem hi' hvi
  subst hidx
  have hF := (List.forall₂_iff_get.mp hvF).2 _ hi' hi
  simp only [List.get_eq_getElem, hvi] at hF
  obtain ⟨-, hM⟩ := hF
  set T₀ := (r.vertexTrees[r.hubIndex (e x).val]'hi).2 with hT₀
  have hT₀m : T₀ ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  have htu := hu.tree_ok u h.hub
  have hrok₀ : ∀ o ∈ T₀.readoutLeaves, ReadoutOk Kx r.program o := by
    intro o ho
    have hLOE : LegsOneEach Kx (T₀.toCTree r.program nm) := by
      rw [hKx, hshx]
      exact hM.2.legsOneEach _ (LegsOneEach.of_WF _ letters _ (CTree.WF_clean _ letters u.tree htu.1))
    have hW : (T₀.toCTree r.program nm).word Kx = (T₀.toCTree r.program nm).legs.map S.ltr := by
      rw [hKx, hshx, ← hM.1.2.1, htu.2.1, hM.1.legs]
      rfl
    have hn := RTree.names_of_letters Kx r.program nm S.ltr T₀ hLOE hW (hI.fit T₀ hT₀m) o ho
    unfold ReadoutOk
    rw [← readout_word Kx r.program nm o, ← hn]
    exact hro₀ T₀ hT₀m o ho
  -- the re-rooted tree and its clearing
  set t₁ := rerootAt r.graph r.freshKey (e x).val (e u.root).val T₀ with ht₁
  have hn₁ : t₁.NodesBelow r.program.length := by
    rw [ht₁]
    unfold rerootAt
    split_ifs with hc
    · exact (RTree.rerootIn_facts r.program r.freshKey _ T₀ (.corner _)
        (fun κ hκ => keys_lt_freshKey hT₀m hκ)
        (hI.treesBelow _ hT₀m) (hI.fit _ hT₀m) (by simp [RTree.keys]) trivial trivial).2.1
    · exact hI.treesBelow _ hT₀m
  have hrok₁ : ∀ o ∈ t₁.readoutLeaves, ReadoutOk Kx r.program o := by
    intro o ho
    rw [ht₁] at ho
    unfold rerootAt at ho
    split_ifs at ho with hc
    · rcases RTree.readoutLeaves_rerootIn_sub _ _ _ _ o ho with ho | ho
      · exact hrok₀ o ho
      · simp [RTree.readoutLeaves] at ho
    · exact hrok₀ o ho
  have hrokc : ∀ rc ∈ chR, ∀ o ∈ rc.readoutLeaves, ReadoutOk Kx ws o := by
    rw [hch, hws]
    exact RTree.bare_readoutOk Kx t₁ none (r.program, r.freshKey + r.freshKey) hI.backward hn₁ (by simp) hrok₁
  -- the chains read in the cleared state
  have hnew : ∀ rc ∈ chR, ∀ o ∈ rc.readoutLeaves,
      (names g o.1 readSide 0 (ws.word o.2.2.1).length).map S₃.ltr = ws.word o.2.2.1 := by
    intro rc hrc o ho
    obtain ⟨c, hc, hrel⟩ := forall₂_mem_left_mem h.chains rc hrc
    obtain ⟨-, hfit, hAg, hMg⟩ := hrel
    have hcok : c.WF Kx letters ∧ c.word Kx = c.legs.map S₃.ltr := by
      have hsplit : chS = chS.take (graftCount chR) ++ chS.drop (graftCount chR) := (List.take_append_drop _ _).symm
      rw [hsplit] at hc
      rcases List.mem_append.mp hc with hc | hc
      · have hf : (S.C.shore x, c) ∈ S₃.fringes (S.S.right x) := by
          rw [h.fringes, Function.update_self]
          exact List.mem_append_right _ (List.mem_map_of_mem hc)
        obtain ⟨-, hwf, hw, -⟩ := hu₃.fringe_ok _ _ hf
        exact ⟨hwf, hw⟩
      · obtain ⟨L, -, hp3⟩ := h.verts
        have hv₃ := hp3.mem_iff.mpr List.mem_cons_self
        obtain ⟨hwf, hw, -⟩ := hu₃.tree_ok _ hv₃
        simp only [hsh₃] at hwf hw
        have hwf' := ofList_wf Kx letters _ hwf
        exact ⟨hwf' c hc, ofList_split Kx S₃.ltr _ (fun c' hc' => LegsOneEach.of_WF _ letters _ (hwf' c' hc'))
          hw c hc⟩
    have hLOE : LegsOneEach Kx (rc.toCTree ws g) :=
      hMg.legsOneEach _ (LegsOneEach.of_WF _ letters _ (CTree.WF_clean _ letters c hcok.1))
    have hW : (rc.toCTree ws g).word Kx = (rc.toCTree ws g).legs.map S₃.ltr := by
      rw [← hAg.2.1, hcok.2, hAg.legs]
    have hn := RTree.names_of_letters Kx ws g S₃.ltr rc hLOE hW hfit o ho
    rw [hn, readout_word]
    exact hrokc rc hrc o ho
  -- the trees of the cleared record
  intro t ht o ho
  rw [hprog]
  simp only [Record.rtrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, t', ht', rfl⟩
  · rw [hvt] at hw
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact hold w.2 (List.mem_append_left _ (List.mem_map_of_mem hw)) o ho
    · simp only [RTree.readoutLeaves_collapse_m2d, List.mem_flatMap] at ho
      obtain ⟨rc, hrc, ho⟩ := ho
      exact hnew rc ((List.dropWhile_suffix _).subset hrc) o ho
  · rw [hst] at hs
    rcases mem_appendStretch _ _ _ hs ht' with ⟨s₀, hs₀, ht₀⟩ | hm
    · exact hold t'.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem ht₀⟩)) o ho
    · obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hm
      exact hnew rc ((List.takeWhile_prefix _).subset hrc) o ho

/-- **The cleared record describes the cleared state** (proof of Theorem 14.10, `Clearing`): when the record `r`
describes the unmarked state `S` and `S₃` is the state cleared at the vertex of the black corner `x` as the record
reads it, the record cleared at `x` describes `S₃` with the naming `g` of the clearing. -/
theorem VertexClearedAt.denotesE {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hD : DenotesE Kt K r nm e S) (hu : UInv Kt letters decs PM S) (hu₃ : UInv Kt letters decs PM S₃)
    (hI : StageInv K letters r) (hK : K.DetachedLocal)
    (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    DenotesE Kt K (r.clearVertex (e x).val) g (clearEnum r (e x).val e) S₃ :=
  h.denotesE_of hD hu hu₃ hI hK hitm (h.readoutWords_new hD hu hu₃ hI)

end Words

end SymPlGH.Paper.Section14Record
