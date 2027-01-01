module

public import SymPlGH.Paper.Section14RecordMoveShadedStubWords
public import SymPlGH.Paper.Section14RecordNormRecStubs
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDBlock
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDelim

/-!
# What the deletion of the normal form keeps (proof of Lemma 14.23, `Trees`)

The normal form of a tree deletes blocks from its contour and coarsens the rest (`RTree.norm_scoarse`); the items it
keeps are those whose keys are not keys of crossings over subtrees without leaves (`RTree.norm_scoarse_kept`). So the
contour with the deletion blocks taken out is the contour with the sides of the removed crossings filtered out.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem RTree.mem_deadCross_keys {t : RTree} {κ : ℕ} (h : κ ∈ t.deadCross.map Prod.fst) : κ ∈ t.keys :=
  (RTree.deadCross_subperm t).subset h

theorem RForest.mem_deadCross_keys {cs : RForest} {κ : ℕ} (h : κ ∈ cs.deadCross.map Prod.fst) : κ ∈ cs.keys :=
  (RForest.deadCross_subperm cs).subset h

mutual
/-- **The normal form of a tree deletes blocks from its contour, coarsens the rest, and keeps no side of a removed
crossing.** -/
theorem RTree.norm_scoarse_kept (Kt : OpenKit) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → t.keys.Nodup → ∀ nm : Naming,
    ∃ L₀, Del (t.norm s).2.2 t.citems L₀ ∧
      Coarse (t.norm s).2.2 s.1 nm (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm) L₀ (t.norm s).1.citems ∧
      ∀ it, Sum.inl it ∈ L₀ → it.key ∉ t.deadCross.map Prod.fst
  | .corner c, s, _, _, _, _, _, nm => ⟨_, Del.refl _, Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩,
      fun it _ => by simp [RTree.deadCross]⟩
  | .readout key k p d, s, _, _, _, _, _, nm => ⟨_, Del.refl _, Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩,
      fun it _ => by simp [RTree.deadCross]⟩
  | .equality cs, s, hB, hb, hk, hf, hnd, nm => by
    obtain ⟨L₀, hD, hC, hK⟩ := RForest.norm_scoarse_kept Kt cs s hB hb hk hf hnd nm
    refine ⟨L₀, ?_, ?_, ?_⟩
    · simpa only [RTree.norm, RTree.citems] using hD
    · simp only [RTree.norm, RTree.citems_collapse]
      exact hC
    · simpa only [RTree.deadCross] using hK
  | .crossing key p inv c, s, hB, hb, hk, hf, hnd, nm => by
    by_cases hl : c.leaves = 0
    · have hl' : (RTree.crossing key p inv c).leaves = 0 := by simpa [RTree.leaves] using hl
      refine ⟨[], by simpa using Del.drop _ (RTree.dblock_leafless _ s hl') Del.nil, ?_, fun it h => by simp at h⟩
      rw [(RTree.norm_leafless _ s hl').1]
      exact Coarse.nil
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit,
      List.nodup_cons] at hb hk hf hnd
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
    obtain ⟨knd, kmem, -⟩ := RTree.norm_keys c s hnd.2 hk.2
    obtain ⟨L₀, hD, ih, hK⟩ := RTree.norm_scoarse_kept Kt c s hB hb.2 hk.2 hf hnd.2 nm
    have hfree : ∀ x ∈ (c.norm s).2.2, key ∉ x.reads := fun x hx hm => by
      rcases RTree.norm_reads c s hnd.2 hk.2 x hx key hm with h | h
      · exact hnd.1 h
      · omega
    have side : ∀ (sd : Option Bool), Coarse (c.norm s).2.2 s.1 nm (c.norm s).2.1.1
        (normNaming (c.norm s).2.2 nm) [.inl ⟨key, sd, p⟩] [.inl ⟨key, sd, p⟩] := fun sd =>
      Coarse.id fun y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact ⟨liftSteps_free hfree, (cexp_keep hok.grow hb.1 fun side i => by
          rw [hok.naming nm key (.inl hk.1)]).symm⟩
    have wrap := Coarse.append (side (some false)) (Coarse.append ih (side (some true)))
    have hkc : key ∉ (c.norm s).1.keys := fun h => by
      rcases kmem key h with h' | h'
      · exact hnd.1 h'
      · omega
    have hne : (c.norm s).1 ≠ .equality .nil := fun e => hl ((RTree.norm_eq_nil_iff c s).mp e)
    have co := RTree.crossOn_coarse key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      (lt_of_lt_of_le hb.1 hok.length_le) (lt_of_lt_of_le hk.1 hok.keys) hkc hb' hk' knd hne
      (normNaming (c.norm s).2.2 nm)
    refine ⟨.inl ⟨key, some false, p⟩ :: (L₀ ++ [.inl ⟨key, some true, p⟩]), ?_, ?_, ?_⟩
    · simp only [RTree.norm, RTree.citems]
      exact (Del.keep _ (Del.append hD (Del.refl _))).mono fun B _ h => h.append_right
    · have := Coarse.trans wrap co
      simp only [RTree.norm, normNaming_append, RTree.citems]
      simpa [RTree.citems] using this
    · have hkd : key ∉ c.deadCross.map Prod.fst := fun h => hnd.1 (RTree.mem_deadCross_keys h)
      intro it hit
      simp only [RTree.deadCross, if_neg hl, List.append_nil]
      rcases List.mem_cons.mp hit with h | hit
      · cases h; exact hkd
      rcases List.mem_append.mp hit with hit | hit
      · exact hK it hit
      · rcases List.mem_singleton.mp hit with h; cases h; exact hkd

/-- **The normal form of a forest deletes blocks from its contour, coarsens the rest, and keeps no side of a removed
crossing.** -/
theorem RForest.norm_scoarse_kept (Kt : OpenKit) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    cs.keys.Nodup → ∀ nm : Naming,
    ∃ L₀, Del (cs.norm s).2.2 cs.citems L₀ ∧
      Coarse (cs.norm s).2.2 s.1 nm (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm) L₀
        ((cs.norm s).1.flatMap RTree.citems) ∧
      ∀ it, Sum.inl it ∈ L₀ → it.key ∉ cs.deadCross.map Prod.fst
  | .nil, s, _, _, _, _, _, nm => ⟨[], .nil, Coarse.nil, fun it h => by simp at h⟩
  | .cons t rest, s, hB, hb, hk, hf, hnd, nm => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append, List.nodup_append] at hb hk hnd
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    have hk₁ : ∀ κ ∈ t.keys, κ < s.2 := fun κ h => hk κ (.inl h)
    obtain ⟨hok, hb', hk', -, -⟩ := RTree.norm_spec Kt false t s hB hb.1 hk₁ hf₁
    obtain ⟨-, kmem, -⟩ := RTree.norm_keys t s hnd.1 hk₁
    have hb₂ := RForest.nodesBelow_le hok.length_le rest hb.2
    have hk₂ : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys
    have hf₂' := hok.fitF hB hb.2 hf₂
    obtain ⟨hok₂, -⟩ := RForest.norm_spec Kt false rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂'
    obtain ⟨Lt, Dt, iht, Kt₁⟩ := RTree.norm_scoarse_kept Kt t s hB hb.1 hk₁ hf₁ hnd.1 nm
    obtain ⟨Lr, Dr, ihr, Kr⟩ := RForest.norm_scoarse_kept Kt rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂' hnd.2.1
      (normNaming (t.norm s).2.2 nm)
    have freeR : ∀ x ∈ (t.norm s).2.2, ∀ it, Sum.inl it ∈ rest.citems → it.key ∉ x.reads := by
      intro x hx it hit hm
      obtain ⟨hkey, -⟩ := RForest.citems_facts rest hb.2 it hit
      have hlt := hk it.key (.inr hkey)
      rcases RTree.norm_reads t s hnd.1 hk₁ x hx it.key hm with h | h
      · exact hnd.2.2 _ h _ hkey rfl
      · omega
    have A := Coarse.trans iht (Coarse.id (steps := (rest.norm (t.norm s).2.1).2.2)
      (ws := (t.norm s).2.1.1) (nm := normNaming (t.norm s).2.2 nm) (ws' := (rest.norm (t.norm s).2.1).2.1.1)
      (nm' := normNaming (rest.norm (t.norm s).2.1).2.2 (normNaming (t.norm s).2.2 nm))
      (L := (t.norm s).1.citems) fun y hy => by
        cases y with
        | inr c => exact ⟨rfl, rfl⟩
        | inl it =>
          obtain ⟨hkey, hnode⟩ := RTree.citems_facts _ hb' it hy
          have hlt := hk' _ hkey
          refine ⟨liftSteps_free fun x hx hm => ?_, (cexp_keep hok₂.grow hnode fun side i => by
            rw [hok₂.naming _ it.key (.inl hlt)]).symm⟩
          rcases RForest.norm_reads rest (t.norm s).2.1 hnd.2.1 hk₂ x hx it.key hm with h | h
          · rcases kmem it.key hkey with h' | h'
            · exact hnd.2.2 _ h' _ h rfl
            · have := hk it.key (.inr h); omega
          · omega)
    have B := Coarse.trans (Coarse.id (steps := (t.norm s).2.2) (ws := s.1) (nm := nm) (ws' := (t.norm s).2.1.1)
      (nm' := normNaming (t.norm s).2.2 nm) (L := Lr) fun y hy => by
        cases y with
        | inr c => exact ⟨rfl, rfl⟩
        | inl it =>
          have hit : Sum.inl it ∈ rest.citems := Dr.sublist.subset hy
          obtain ⟨hkey, hnode⟩ := RForest.citems_facts rest hb.2 it hit
          have hlt := hk it.key (.inr hkey)
          exact ⟨liftSteps_free fun x hx => freeR x hx it hit, (cexp_keep hok.grow hnode fun side i => by
            rw [hok.naming nm it.key (.inl hlt)]).symm⟩) ihr
    refine ⟨Lt ++ Lr, ?_, ?_, ?_⟩
    · simp only [RForest.norm, RForest.citems]
      refine Del.append (Dt.mono fun B _ h => h.append_right) (Dr.mono fun B hs h => h.append_left ?_)
      exact fun x hx it hit => freeR x hx it (hs _ hit)
    · have := Coarse.append A B
      simp only [RForest.norm, List.flatMap_append, RTree.citems_spliceOne, normNaming_append]
      exact this
    · intro it hit
      simp only [RForest.deadCross, List.map_append, List.mem_append, not_or]
      rcases List.mem_append.mp hit with h | h
      · have hkey := (RTree.citems_facts t hb.1 it (Dt.sublist.subset h)).1
        exact ⟨Kt₁ it h, fun hm => hnd.2.2 _ hkey _ (RForest.mem_deadCross_keys hm) rfl⟩
      · have hkey := (RForest.citems_facts rest hb.2 it (Dr.sublist.subset h)).1
        exact ⟨fun hm => hnd.2.2 _ (RTree.mem_deadCross_keys hm) _ hkey rfl, Kr it h⟩
end

/-! ## Runs between corners -/

theorem prefix_of_no_corner {c : ℕ} : ∀ {P R A B : List (RItem ⊕ ℕ)}, (∀ y ∈ P, ∃ it, y = .inl it) →
    P ++ R = A ++ .inr c :: B → ∃ A₁, A = P ++ A₁ ∧ R = A₁ ++ .inr c :: B
  | [], R, A, B, _, h => ⟨A, rfl, by simpa using h⟩
  | p :: P, R, [], B, hP, h => by
    obtain ⟨it, rfl⟩ := hP p List.mem_cons_self
    simp at h
  | p :: P, R, a :: A, B, hP, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨A₁, rfl, e⟩ := prefix_of_no_corner (fun y hy => hP y (List.mem_cons_of_mem _ hy)) h
    exact ⟨A₁, rfl, e⟩

section Split

variable {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming}

/-- **A deletion splits at a corner.** -/
theorem Del.split_corner {c : ℕ} : ∀ {L L₀ : List (RItem ⊕ ℕ)}, Del steps L L₀ → ∀ {A B : List (RItem ⊕ ℕ)},
    L = A ++ .inr c :: B → ∃ A₀ B₀, L₀ = A₀ ++ .inr c :: B₀ ∧ Del steps A A₀ ∧ Del steps B B₀
  | _, _, .nil, A, B, h => by simp at h
  | _, _, .keep y hD, [], B, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], _, rfl, .nil, hD⟩
  | _, _, .keep y hD, a :: A, B, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨A₀, B₀, e, h₁, h₂⟩ := Del.split_corner hD h
    exact ⟨y :: A₀, B₀, by rw [e]; rfl, .keep y h₁, h₂⟩
  | _, _, .drop B' hB hD, A, B, h => by
    obtain ⟨A₁, rfl, e⟩ := prefix_of_no_corner (fun y hy => by
      obtain ⟨it, h, -⟩ := DBlock.items hB y hy; exact ⟨it, h⟩) h
    obtain ⟨A₀, B₀, e', h₁, h₂⟩ := Del.split_corner hD e
    exact ⟨A₀, B₀, e', .drop B' hB h₁, h₂⟩

/-- **A coarsening splits at a corner.** -/
theorem Coarse.split_corner {c : ℕ} : ∀ (bs : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ))),
    (∀ b ∈ bs, NBlock steps ws nm ws' nm' b.1 b.2) → ∀ {A B : List (RItem ⊕ ℕ)},
    (bs.map Prod.fst).flatten = A ++ .inr c :: B →
    ∃ A' B', bs.map Prod.snd = A' ++ .inr c :: B' ∧ Coarse steps ws nm ws' nm' A A' ∧
      Coarse steps ws nm ws' nm' B B'
  | [], _, A, B, h => by simp at h
  | b :: bs, hb, A, B, h => by
    have hb₀ := hb b List.mem_cons_self
    have hbs : ∀ b' ∈ bs, NBlock steps ws nm ws' nm' b'.1 b'.2 := fun b' h => hb b' (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.flatten_cons] at h ⊢
    rcases hb₀.shape with ⟨c', h₁, h₂⟩ | ⟨⟨it, h₂⟩, hall⟩
    · rw [h₁] at h
      cases A with
      | nil =>
        simp only [List.singleton_append, List.nil_append, List.cons.injEq, Sum.inr.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], bs.map Prod.snd, by rw [h₂]; rfl, Coarse.nil, ⟨bs, rfl, rfl, hbs⟩⟩
      | cons a A =>
        simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨A', B', e, h₁', h₂'⟩ := Coarse.split_corner bs hbs h
        refine ⟨b.2 :: A', B', by rw [e]; rfl, ?_, h₂'⟩
        have := Coarse.cons (h₁ ▸ hb₀) h₁'
        simpa using this
    · obtain ⟨A₁, rfl, e⟩ := prefix_of_no_corner hall h
      obtain ⟨A', B', e', h₁', h₂'⟩ := Coarse.split_corner bs hbs e
      exact ⟨b.2 :: A', B', by rw [e']; rfl, Coarse.cons hb₀ h₁', h₂'⟩

theorem Coarse.split_corner' {c : ℕ} {A B L' : List (RItem ⊕ ℕ)}
    (h : Coarse steps ws nm ws' nm' (A ++ .inr c :: B) L') :
    ∃ A' B', L' = A' ++ .inr c :: B' ∧ Coarse steps ws nm ws' nm' A A' ∧ Coarse steps ws nm ws' nm' B B' := by
  obtain ⟨bs, hL, rfl, hb⟩ := h
  exact Coarse.split_corner bs hb hL.symm

/-- **A deletion of a run between two ends** deletes from the run. -/
theorem Del.delim {c₁ c₂ : Option ℕ} {CA M CB L₀ : List (RItem ⊕ ℕ)} (h : Del steps (CA ++ M ++ CB) L₀)
    (h₁ : LeftEnd c₁ CA) (h₂ : RightEnd c₂ CB) :
    ∃ X M₀ Y, L₀ = X ++ M₀ ++ Y ∧ LeftEnd c₁ X ∧ RightEnd c₂ Y ∧ Del steps M M₀ := by
  -- the left end
  obtain ⟨X, R₀, eL, hX, hR⟩ : ∃ X R₀, L₀ = X ++ R₀ ∧ LeftEnd c₁ X ∧ Del steps (M ++ CB) R₀ := by
    cases c₁ with
    | none =>
      have e : CA = [] := h₁
      subst e
      exact ⟨[], L₀, rfl, rfl, by simpa using h⟩
    | some c =>
      obtain ⟨CA₀, rfl⟩ := h₁
      obtain ⟨A₀, B₀, e, -, hB⟩ := Del.split_corner (c := c) h (A := CA₀) (B := M ++ CB) (by simp)
      exact ⟨A₀ ++ [.inr c], B₀, by rw [e]; simp, ⟨A₀, rfl⟩, hB⟩
  cases c₂ with
  | none =>
    have e : CB = [] := h₂
    subst e
    exact ⟨X, R₀, [], by rw [eL]; simp, hX, rfl, by simpa using hR⟩
  | some c =>
    obtain ⟨CB₀, rfl⟩ := h₂
    obtain ⟨A₀, B₀, e, hA, -⟩ := Del.split_corner hR (A := M) (B := CB₀) rfl
    exact ⟨X, A₀, .inr c :: B₀, by rw [eL, e]; simp, hX, ⟨B₀, rfl⟩, hA⟩

/-- **A coarsening of a run between two ends** coarsens the run. -/
theorem Coarse.delim {c₁ c₂ : Option ℕ} {CA M CB L' : List (RItem ⊕ ℕ)}
    (h : Coarse steps ws nm ws' nm' (CA ++ M ++ CB) L') (h₁ : LeftEnd c₁ CA) (h₂ : RightEnd c₂ CB) :
    ∃ X M' Y, L' = X ++ M' ++ Y ∧ LeftEnd c₁ X ∧ RightEnd c₂ Y ∧ Coarse steps ws nm ws' nm' M M' := by
  obtain ⟨X, R', eL, hX, hR⟩ : ∃ X R', L' = X ++ R' ∧ LeftEnd c₁ X ∧ Coarse steps ws nm ws' nm' (M ++ CB) R' := by
    cases c₁ with
    | none =>
      have e : CA = [] := h₁
      subst e
      exact ⟨[], L', rfl, rfl, by simpa using h⟩
    | some c =>
      obtain ⟨CA₀, rfl⟩ := h₁
      obtain ⟨A', B', e, -, hB⟩ := Coarse.split_corner' (A := CA₀) (B := M ++ CB) (by simpa using h)
      exact ⟨A' ++ [.inr c], B', by rw [e]; simp, ⟨A', rfl⟩, hB⟩
  cases c₂ with
  | none =>
    have e : CB = [] := h₂
    subst e
    exact ⟨X, R', [], by rw [eL]; simp, hX, rfl, by simpa using hR⟩
  | some c =>
    obtain ⟨CB₀, rfl⟩ := h₂
    obtain ⟨A', B', e, hA, -⟩ := Coarse.split_corner' (A := M) (B := CB₀) hR
    exact ⟨X, A', .inr c :: B', by rw [eL, e]; simp, hX, ⟨B', rfl⟩, hA⟩

theorem Del.map_inl {G : List RItem} {M : List (RItem ⊕ ℕ)} (h : Del steps (G.map Sum.inl) M) :
    M = (M.filterMap Sum.getLeft?).map Sum.inl :=
  eq_map_inl_of_all fun y hy => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp (h.sublist.subset hy)
    exact ⟨it, rfl⟩

theorem Coarse.map_inl {M M' : List (RItem ⊕ ℕ)} (hM : ∀ y ∈ M, ∃ it, y = .inl it)
    (h : Coarse steps ws nm ws' nm' M M') : ∀ y ∈ M', ∃ it, y = .inl it := by
  obtain ⟨bs, rfl, rfl, hb⟩ := h
  intro y hy
  obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hy
  rcases (hb b hb').shape with ⟨c, h₁, -⟩ | ⟨h₂, -⟩
  · exact absurd (hM (.inr c) (List.mem_flatten.mpr ⟨b.1, List.mem_map_of_mem hb', by simp [h₁]⟩)) (by simp)
  · exact h₂

/-- **A deletion keeps what a test keeps**, when the test keeps every entry kept and no entry of a deletion block. -/
theorem Del.eq_filter {P : RItem ⊕ ℕ → Bool} : ∀ {L L₀ : List (RItem ⊕ ℕ)}, Del steps L L₀ →
    (∀ y ∈ L₀, P y = true) → (∀ B, DBlock steps B → ∀ y ∈ B, P y = false) → L₀ = L.filter P
  | _, _, .nil, _, _ => rfl
  | _, _, .keep y h, hk, hd => by
    rw [List.filter_cons_of_pos (hk y List.mem_cons_self),
      Del.eq_filter h (fun z hz => hk z (List.mem_cons_of_mem _ hz)) hd]
  | _, _, .drop B hB h, hk, hd => by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun y hy => by simp [hd B hB y hy]), List.nil_append]
    exact Del.eq_filter h hk hd

theorem liftSteps_map_inl (l : List RItem) :
    (l.map Sum.inl).flatMap (liftSteps steps) = ((l.flatMap fun it => NormStep.applyAll steps [it]).map Sum.inl) := by
  simp [List.flatMap_map, liftSteps, List.map_flatMap]

end Split

/-- **The normal form of a tree on a run of its contour** (proof of Lemma 14.23, `Trees`): on a run between two
corners, the items without the sides of the removed crossings are coarsened into what the steps make of the run. -/
theorem RTree.norm_run_kept (Kt : OpenKit) (t : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2) (hf : t.ReadoutsFit s.1) (hnd : t.keys.Nodup)
    (nm : Naming) {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G t.citems) :
    ICoarse (t.norm s).2.2 s.1 nm (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm)
      (G.filter fun it => decide (it.key ∉ t.deadCross.map Prod.fst)) (NormStep.applyAll (t.norm s).2.2 G) ∧
      ∀ it ∈ NormStep.applyAll (t.norm s).2.2 G, Sum.inl it ∈ (t.norm s).1.citems := by
  obtain ⟨L₀, hD, hC, hK⟩ := RTree.norm_scoarse_kept Kt t s hB hb hk hf hnd nm
  obtain ⟨CA, CB, eL, h₁, h₂⟩ := hG
  rw [eL] at hD
  obtain ⟨X, M₀, Y, eL₀, hX, hY, hM⟩ := Del.delim hD h₁ h₂
  rw [eL₀] at hC
  obtain ⟨X', M', Y', eL', -, -, hC'⟩ := Coarse.delim hC hX hY
  set G₀ := M₀.filterMap Sum.getLeft? with hG₀
  have eM := hM.map_inl
  rw [← hG₀] at eM
  have hM' := Coarse.map_inl (by rw [eM]; intro y hy; obtain ⟨it, -, rfl⟩ := List.mem_map.mp hy; exact ⟨it, rfl⟩) hC'
  set G' := M'.filterMap Sum.getLeft? with hG'
  have eM' : M' = G'.map Sum.inl := eq_map_inl_of_all hM'
  have hIC : ICoarse (t.norm s).2.2 s.1 nm (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm) G₀ G' := by
    unfold ICoarse; rw [← eM, ← eM']; exact hC'
  -- the items kept are those without removed keys
  have hfil : G.filter (fun it => decide (it.key ∉ t.deadCross.map Prod.fst)) = G₀ := by
    set P : RItem ⊕ ℕ → Bool := fun y => match y with
      | .inl it => decide (it.key ∉ t.deadCross.map Prod.fst)
      | .inr _ => true with hP
    have hEq := Del.eq_filter (P := P) hM (fun y hy => by
        rw [eM] at hy
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
        have : Sum.inl it ∈ L₀ := by rw [eL₀]; simp only [List.mem_append]; exact .inl (.inr (by rw [eM]; exact List.mem_map_of_mem hit))
        simpa [hP] using hK it this)
      (fun B hB y hy => by
        obtain ⟨it, rfl, -, p, inv, hst⟩ := DBlock.items hB y hy
        have : (it.key, p, inv) ∈ NormStep.stubs (t.norm s).2.2 := List.mem_filterMap.mpr ⟨_, hst, rfl⟩
        rw [RTree.stubs_norm] at this
        simp only [hP, decide_eq_false_iff_not, not_not]
        exact List.mem_map.mpr ⟨_, this, rfl⟩)
    rw [eM, List.filter_map] at hEq
    have e2 : (P ∘ Sum.inl : RItem → Bool) = fun it => decide (it.key ∉ t.deadCross.map Prod.fst) := rfl
    rw [e2] at hEq
    exact (List.map_injective_iff.mpr Sum.inl_injective hEq).symm
  -- what the steps make of the run
  have happ : NormStep.applyAll (t.norm s).2.2 G = G' := by
    rw [← hIC.eq.1, NormStep.applyAll_eq_flatMap, NormStep.applyAll_eq_flatMap]
    have := hM.flatMap_lift
    rw [eM, liftSteps_map_inl, liftSteps_map_inl] at this
    exact List.map_injective_iff.mpr Sum.inl_injective this
  rw [hfil, happ]
  refine ⟨hIC, fun it hit => ?_⟩
  have : Sum.inl it ∈ M' := by rw [eM']; exact List.mem_map_of_mem hit
  rw [eL']
  exact List.mem_append_left _ (List.mem_append_right _ this)

mutual
/-- **The normal form keeps no key of a removed crossing**: its keys are live keys of the tree, or fresh. -/
theorem RTree.norm_keys_live : ∀ (t : RTree) (s : WordProgram × ℕ), t.keys.Nodup →
    ∀ κ ∈ (t.norm s).1.keys, κ ∉ t.deadCross.map Prod.fst ∨ s.2 ≤ κ
  | .equality cs, s, hnd, κ, hκ => by
    simp only [RTree.norm, RTree.collapse_keys, RTree.keys, RTree.deadCross] at hnd hκ ⊢
    exact RForest.norm_keys_live cs s hnd κ hκ
  | .crossing key p inv c, s, hnd, κ, hκ => by
    by_cases hl : c.leaves = 0
    · have hl' : (RTree.crossing key p inv c).leaves = 0 := by simpa [RTree.leaves] using hl
      rw [(RTree.norm_leafless _ s hl').1] at hκ
      simp [RTree.keys, RForest.keys] at hκ
    simp only [RTree.keys, List.nodup_cons] at hnd
    simp only [RTree.deadCross, if_neg hl, List.append_nil]
    simp only [RTree.norm] at hκ
    obtain ⟨o₂, -⟩ := RTree.crossOn_keys_sub key p inv (c.norm s).1 (c.norm s).2.1
    obtain ⟨-, c₃⟩ := RTree.norm_keys_sub c s
    rcases o₂ κ hκ with h | h | h
    · exact .inl fun hm => hnd.1 (h ▸ RTree.mem_deadCross_keys hm)
    · exact RTree.norm_keys_live c s hnd.2 κ h
    · exact .inr (by omega)
  | .readout _ _ _ _, _, _, κ, _ => .inl (by simp [RTree.deadCross])
  | .corner _, _, _, κ, hκ => by simp [RTree.norm, RTree.keys] at hκ

theorem RForest.norm_keys_live : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.keys.Nodup →
    ∀ κ ∈ (cs.norm s).1.flatMap RTree.keys, κ ∉ cs.deadCross.map Prod.fst ∨ s.2 ≤ κ
  | .nil, s, _, κ, hκ => by simp [RForest.norm] at hκ
  | .cons t rest, s, hnd, κ, hκ => by
    simp only [RForest.keys, List.nodup_append] at hnd
    simp only [RForest.norm, List.flatMap_append, RTree.spliceOne_keys, List.mem_append] at hκ
    simp only [RForest.deadCross, List.map_append, List.mem_append, not_or]
    obtain ⟨t₂, t₃⟩ := RTree.norm_keys_sub t s
    obtain ⟨r₂, -⟩ := RForest.norm_keys_sub rest (t.norm s).2.1
    rcases hκ with h | h
    · rcases RTree.norm_keys_live t s hnd.1 κ h with h' | h'
      · rcases t₂ κ h with h'' | h''
        · exact .inl ⟨h', fun hm => hnd.2.2 _ h'' _ (RForest.mem_deadCross_keys hm) rfl⟩
        · exact .inr h''.1
      · exact .inr h'
    · rcases RForest.norm_keys_live rest (t.norm s).2.1 hnd.2.1 κ h with h' | h'
      · rcases r₂ κ h with h'' | h''
        · exact .inl ⟨fun hm => hnd.2.2 _ (RTree.mem_deadCross_keys hm) _ h'' rfl, h'⟩
        · exact .inr (by omega)
      · exact .inr (by omega)
end

end SymPlGH.Paper.Section14Record
