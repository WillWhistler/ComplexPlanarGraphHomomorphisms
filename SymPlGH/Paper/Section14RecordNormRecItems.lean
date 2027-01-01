module

public import SymPlGH.Paper.Section14RecordNormRecEntries

/-!
# Items, letters and regrouping (proof of Lemma 14.23, `Trees`)

* The letters of the legs of an item of the trees are the string it reads (`Record.itemWord`), when the legs of the
  trees read their letters (`items_letters`).
* The trees of the diagram of a record that describes a state read the letters of the state on their legs
  (`letters_of_denotes`), through the lengths of their strips and decoders (`CTree.LenOK`), which they take from the
  well-formed trees of the state.
* A coarsening of the items of a reading regroups the lists of items of the content at them (`ICoarse.regroup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The orientation of a crossing -/

mutual
theorem RTree.key_mem_of_ritems_norm : ∀ (t : RTree), ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, h => RForest.key_mem_of_ritems_norm cs it h
  | .crossing key p _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.key_mem_of_ritems_norm c it h]
    · simp [RTree.keys]
  | .readout key _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.key_mem_of_ritems_norm : ∀ (cs : RForest), ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.key_mem_of_ritems_norm t it h]
    · simp [RForest.keys, RForest.key_mem_of_ritems_norm rest it h]
end

theorem flatMap_nodup_disjoint {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) {x : β} (hx : x ∈ f l[i]) : x ∉ f l[j] := by
  have hp := (List.nodup_flatMap.mp h).2
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact fun hx' => hp i j hi hj h' hx hx'
  · exact fun hx' => hp j i hj hi h' hx' hx

mutual
theorem RTree.invOf_none {key : ℕ} : ∀ t : RTree, key ∉ t.keys → RTree.invOf key t = none
  | .equality cs, h => RForest.invOf_none cs h
  | .crossing k _ inv c, h => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    simp only [RTree.invOf, Ne.symm h.1, if_false, RTree.invOf_none c h.2]
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.invOf_none {key : ℕ} : ∀ cs : RForest, key ∉ cs.keys → RForest.invOf key cs = none
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    simp only [RForest.invOf, RTree.invOf_none t h.1, RForest.invOf_none rest h.2, Option.orElse]
end

/-- The string of an item, for a given orientation of its crossing. -/
def wordOf (ws : WordProgram) (inv : Bool) (it : RItem) : Word :=
  match it.side with
  | some false => WordNode.dualWord (crossWord ws it.node inv)
  | some true => crossWord ws it.node inv
  | none => ws.word it.node

theorem Record.itemWord_eq (r : Record) (it : RItem) :
    r.itemWord it = wordOf r.program ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false) it := by
  unfold Record.itemWord wordOf
  rfl

variable (ltr : ℕ → Letter)

mutual
/-- **The legs of an item of a tree read its string.** -/
theorem RTree.ritems_letters {ws : WordProgram} {nm : Naming} : ∀ t : RTree, t.keys.Nodup → t.Letters ltr ws nm →
    ∀ it ∈ t.ritems, (it.legs ws nm).map ltr = wordOf ws ((RTree.invOf it.key t).getD false) it
  | .equality cs, hnd, h => RForest.ritems_letters cs hnd h
  | .crossing key p inv c, hnd, h => by
    simp only [RTree.keys, List.nodup_cons] at hnd
    intro it hit
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · simp only [RItem.legs, RItem.sideCode, RTree.invOf, if_true, Option.getD_some, wordOf]
      rw [← length_crossWord ws p inv]; exact h.1
    · have hk : it.key ∈ c.keys := RTree.key_mem_of_ritems_norm c it hit
      have hne : key ≠ it.key := fun e => hnd.1 (e ▸ hk)
      simp only [RTree.invOf, hne, if_false]
      exact RTree.ritems_letters c hnd.2 h.2.2 it hit
    · simp only [RItem.legs, RItem.sideCode, RTree.invOf, if_true, Option.getD_some, wordOf]
      rw [← length_crossWord ws p inv]; exact h.2.1
  | .readout key _ p _, _, h => by
    intro it hit
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit
    exact h
  | .corner _, _, _ => by intro it hit; simp [RTree.ritems] at hit

theorem RForest.ritems_letters {ws : WordProgram} {nm : Naming} : ∀ cs : RForest, cs.keys.Nodup →
    cs.Letters ltr ws nm →
    ∀ it ∈ cs.ritems, (it.legs ws nm).map ltr = wordOf ws ((RForest.invOf it.key cs).getD false) it
  | .nil, _, _ => by intro it hit; simp [RForest.ritems] at hit
  | .cons t rest, hnd, h => by
    simp only [RForest.keys, List.nodup_append] at hnd
    intro it hit
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · have hk := RTree.key_mem_of_ritems_norm t it hit
      have hr : RForest.invOf it.key rest = none :=
        RForest.invOf_none rest fun h' => hnd.2.2 _ hk _ h' rfl
      rw [RTree.ritems_letters t hnd.1 h.1 it hit]
      congr 2
      simp only [RForest.invOf, hr]
      cases RTree.invOf it.key t <;> rfl
    · have hk := RForest.key_mem_of_ritems_norm rest it hit
      have ht : RTree.invOf it.key t = none := RTree.invOf_none t fun h' => hnd.2.2 _ h' _ hk rfl
      rw [RForest.ritems_letters rest hnd.2.1 h.2 it hit]
      simp only [RForest.invOf, ht, Option.orElse]
end

theorem reduceOption_headD_of_unique {α : Type} (d : α) :
    ∀ (l : List (Option α)) (i : ℕ) (hi : i < l.length), (∀ j (hj : j < l.length), j ≠ i → l[j] = none) →
      l.reduceOption.headD d = l[i].getD d
  | [], _, hi, _ => absurd hi (by simp)
  | x :: l, 0, _, h => by
    have hl : l.reduceOption = [] := by
      rw [List.reduceOption_eq_nil_iff]
      refine ⟨l.length, List.eq_replicate_iff.mpr ⟨rfl, fun y hy => ?_⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact h (j + 1) (by simp; omega) (by omega)
    cases x <;> simp [List.reduceOption_cons_of_none, List.reduceOption_cons_of_some, hl]
  | x :: l, i + 1, hi, h => by
    have hx : x = none := h 0 (by simp) (by omega)
    subst hx
    rw [List.reduceOption_cons_of_none]
    exact reduceOption_headD_of_unique d l i (by simpa using hi) fun j hj hne => h (j + 1) (by simp; omega)
      (by omega)

/-- **The legs of an item of the trees of a record read the string of the item.** -/
theorem items_letters {r : Record} {nm : Naming} (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hl : ∀ t ∈ r.rtrees, t.Letters ltr r.program nm) :
    ∀ it ∈ r.rtrees.flatMap RTree.ritems, (it.legs r.program nm).map ltr = r.itemWord it := by
  intro it hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hndt : (r.rtrees[i]).keys.Nodup := (List.nodup_flatMap.mp hnd).1 _ ht
  have hk := RTree.key_mem_of_ritems_norm _ it hit
  rw [RTree.ritems_letters ltr _ hndt (hl _ ht) it hit, Record.itemWord_eq]
  congr 1
  rw [reduceOption_headD_of_unique false _ i (by simpa using hi)]
  · simp
  · intro j hj hne
    simp only [List.getElem_map]
    exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hk)

/-! ## The lengths of the strips and decoders -/

mutual
/-- **Every strip has one leg for each letter on each side, and every decoder one leg for each letter.** -/
def CTree.LenOK (K : StrandKit) : CTree → Prop
  | .copy cs => CForest.LenOK K cs
  | .strip W a b c => a.length = W.length ∧ b.length = W.length ∧ CTree.LenOK K c
  | .decoder d a => a.length = (K.decWord d).length
  | .leaf _ => True

/-- The lengths of the strips and decoders of a forest. -/
def CForest.LenOK (K : StrandKit) : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.LenOK K t ∧ CForest.LenOK K rest
end

section Len

variable {K : StrandKit} {letters : List ℕ}

theorem sidesOK_lengths : ∀ ps : StripStack, SidesOK ps →
    (stackA ps).length = (stackWord ps).length ∧ (stackB ps).length = (stackWord ps).length
  | [], _ => ⟨rfl, rfl⟩
  | (W, a, b) :: ps, h => by
    have ih := sidesOK_lengths ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h₁, h₂⟩ := h (W, a, b) List.mem_cons_self
    simp only at h₁ h₂
    simp only [stackA, stackB, stackWord, List.length_append] at ih ⊢
    exact ⟨by omega, by omega⟩

theorem wf_stackOn : ∀ (ps : StripStack) (C : CTree), (stackOn ps C).WF K letters → C.WF K letters
  | [], _, h => h
  | (W, a, b) :: ps, C, h => wf_stackOn ps C h.2.2.2

theorem wf_forestApp : ∀ a b : CForest, a.WF K letters → b.WF K letters → (forestApp a b).WF K letters
  | .nil, _, _, hb => hb
  | .cons t rest, b, ha, hb => ⟨ha.1, wf_forestApp rest b ha.2 hb⟩

mutual
theorem CTree.Merged.lenOK : ∀ {x Y : CTree}, CTree.Merged x Y → Y.WF K letters → CTree.LenOK K x
  | _, _, .leaf _, _ => trivial
  | _, _, .decoder _ _, h => h
  | _, _, .strip ps c C _ hs hm, h => by
    obtain ⟨h₁, h₂⟩ := sidesOK_lengths ps hs
    exact ⟨h₁, h₂, CTree.Merged.lenOK hm (wf_stackOn ps C h)⟩
  | _, _, .copy _ _ hF, h => CForest.MergedF.lenOK hF h

theorem CForest.MergedF.lenOK : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CS.WF K letters → CForest.LenOK K cs
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ _ hm hr, h => ⟨CTree.Merged.lenOK hm h.1, CForest.MergedF.lenOK hr h.2⟩
  | _, _, .splice _ inner rest _ hr, h => CForest.MergedF.lenOK hr (wf_forestApp inner rest h.1 h.2)
end

mutual
theorem CTree.legs_length_of_lenOK : ∀ X : CTree, CTree.LenOK K X → X.legs.length = (X.word K).length
  | .copy cs, h => CForest.legs_length_of_lenOK cs h
  | .strip W a b c, h => by
    have := CTree.legs_length_of_lenOK c h.2.2
    simp only [CTree.legs, CTree.word, List.length_append, h.1, h.2.1, this]
    simp [WordNode.dualWord]
  | .decoder _ _, h => h
  | .leaf _, _ => rfl

theorem CForest.legs_length_of_lenOK : ∀ cs : CForest, CForest.LenOK K cs → cs.legs.length = (cs.word K).length
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, CForest.word, List.length_append, CTree.legs_length_of_lenOK t h.1,
      CForest.legs_length_of_lenOK rest h.2]
end

end Len

theorem map_of_zip {l : List ℕ} {w : Word} (h : ∀ a ∈ l.zip w, ltr a.1 = a.2) (hl : l.length = w.length) :
    l.map ltr = w := by
  induction l generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons n l ih =>
    cases w with
    | nil => simp at hl
    | cons x w =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
      simp only [List.map_cons, h.1, ih h.2 (by simpa using hl)]

theorem append_split_eq {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) (hl : a.length = c.length) :
    a = c ∧ b = d :=
  List.append_inj h hl

mutual
/-- **The legs of a tree read their letters** when the tree of the diagram does, with the lengths of its strips and
decoders, and the readout leaves read their strings. -/
theorem RTree.letters_of_ctree (K : StrandKit) (ws : WordProgram) (nm : Naming) : ∀ t : RTree,
    CTree.LenOK K (t.toCTree ws nm) → (t.toCTree ws nm).legs.map ltr = (t.toCTree ws nm).word K →
    (∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
    t.Letters ltr ws nm
  | .equality cs, hl, hm, hr => RForest.letters_of_ctree K ws nm cs hl hm hr
  | .crossing key p inv c, hl, hm, hr => by
    simp only [RTree.toCTree, CTree.legs, CTree.word, List.map_append] at hl hm
    obtain ⟨l₁, l₂, l₃⟩ := hl
    have hc := CTree.legs_length_of_lenOK _ l₃
    obtain ⟨e₁, e₂⟩ := append_split_eq hm (by simp [l₁, WordNode.dualWord])
    obtain ⟨e₃, e₄⟩ := append_split_eq e₂ (by simp [hc])
    exact ⟨e₁, e₄, RTree.letters_of_ctree K ws nm c l₃ e₃ hr⟩
  | .readout key k p d, _, _, hr => hr (key, k, p, d) (by simp [RTree.readoutLeaves])
  | .corner _, _, _, _ => trivial

theorem RForest.letters_of_ctree (K : StrandKit) (ws : WordProgram) (nm : Naming) : ∀ cs : RForest,
    CForest.LenOK K (cs.toCForest ws nm) → (cs.toCForest ws nm).legs.map ltr = (cs.toCForest ws nm).word K →
    (∀ o ∈ cs.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
    cs.Letters ltr ws nm
  | .nil, _, _, _ => trivial
  | .cons t rest, hl, hm, hr => by
    simp only [RForest.toCForest, CForest.legs, CForest.word, List.map_append] at hl hm
    have ht := CTree.legs_length_of_lenOK _ hl.1
    obtain ⟨e₁, e₂⟩ := append_split_eq hm (by simp [ht])
    exact ⟨RTree.letters_of_ctree K ws nm t hl.1 e₁ fun o ho => hr o (by simp [RForest.readoutLeaves, ho]),
      RForest.letters_of_ctree K ws nm rest hl.2 e₂ fun o ho => hr o (by simp [RForest.readoutLeaves, ho])⟩
end

/-! ## Regrouping the items of a content -/

/-- **A coarsening of the items of a reading regroups the lists of items at them**, for a length additive on
lists. -/
theorem ICoarse.regroup {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {β : Type}
    (len : List β → ℕ) (hadd : ∀ a b, len (a ++ b) = len a + len b) (hnil : len [] = 0) :
    ∀ (bs : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ))) (G G' : List RItem), G.map Sum.inl = (bs.map Prod.fst).flatten →
      G'.map Sum.inl = bs.map Prod.snd → (∀ b ∈ bs, NBlock steps ws nm ws' nm' b.1 b.2) →
      ∀ ls : List (List β), List.Forall₂ (fun (it : RItem) l => len l = (ws.word it.node).length) G ls →
      ∃ ls' : List (List β), ls'.flatten = ls.flatten ∧
        List.Forall₂ (fun (it : RItem) l => len l = (ws'.word it.node).length) G' ls'
  | [], G, G', h₁, h₂, _, ls, hF => by
    simp only [List.map_nil, List.flatten_nil, List.map_eq_nil_iff] at h₁ h₂
    subst h₁ h₂
    obtain rfl := List.forall₂_nil_left_iff.mp hF
    exact ⟨[], rfl, .nil⟩
  | b :: bs, G, G', h₁, h₂, hb, ls, hF => by
    have hb₀ := hb b List.mem_cons_self
    obtain ⟨x, G'', rfl, hx, hG''⟩ : ∃ x G'', G' = x :: G'' ∧ b.2 = .inl x ∧
        G''.map Sum.inl = bs.map Prod.snd := by
      cases G' with
      | nil => simp at h₂
      | cons x G'' =>
        simp only [List.map_cons, List.cons.injEq] at h₂
        exact ⟨x, G'', rfl, h₂.1.symm, h₂.2⟩
    rcases hb₀.shape with ⟨c, -, hc⟩ | ⟨-, hall⟩
    · rw [hx] at hc; cases hc
    · have e := eq_map_inl_of_all hall
      set B := b.1.filterMap Sum.getLeft?
      simp only [List.map_cons, List.flatten_cons] at h₁
      rw [e] at h₁
      obtain ⟨G₁, G₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp h₁
      have hB : G₁ = B := List.map_injective_iff.mpr Sum.inl_injective e₁
      subst hB
      obtain ⟨ls₁, ls₂, rfl, hF₁, hF₂⟩ := forall₂_split _ _ hF
      obtain ⟨ls', hfl, hF'⟩ := ICoarse.regroup len hadd hnil bs G₂ G'' e₂ hG''
        (fun b' h => hb b' (List.mem_cons_of_mem _ h)) ls₂ hF₂
      refine ⟨ls₁.flatten :: ls', by simp [hfl], .cons ?_ hF'⟩
      -- the length of the block
      have hsum : ∀ (Ls : List (List β)) (Is : List RItem),
          List.Forall₂ (fun (it : RItem) l => len l = (ws.word it.node).length) Is Ls →
          len Ls.flatten = (Is.flatMap (RItem.legs ws nm)).length := by
        intro Ls Is h
        induction h with
        | nil => simpa using hnil
        | cons hab _ ih =>
          simp only [List.flatten_cons, hadd, List.flatMap_cons, List.length_append, ih, hab, RItem.legs,
            length_names]
      rw [hsum _ _ hF₁]
      have hl := congrArg List.length hb₀.legs
      rw [hx, e] at hl
      simp only [cexp, List.length_map, RItem.legs, length_names] at hl
      rw [← hl]
      simp [List.flatMap_map, cexp, List.length_flatMap, RItem.legs, length_names]

end SymPlGH.Paper.Section14Record
