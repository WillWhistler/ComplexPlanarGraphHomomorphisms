module

public import SymPlGH.Paper.Section14RecordNormRecBlocks

/-!
# The normal form of a tree coarsens its contour (proof of Lemma 14.23, `Trees`)

On a tree with no crossing on a leg that ends nowhere (`RTree.StubFree`), the normal form cuts the contour into
blocks: the near sides of two merged crossings become the near side of the merged crossing, their far sides its far
side, the near side of an absorbed crossing with the readout leaf and its far side become the new readout leaf, and
everything else stays (`RTree.norm_coarse`). The steps read keys of the tree or fresh keys (`RTree.norm_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
/-- **No crossing on a leg that ends nowhere**: every crossing has a leaf below it. -/
def RTree.StubFree : RTree → Prop
  | .equality cs => cs.StubFree
  | .crossing _ _ _ c => 0 < c.leaves ∧ c.StubFree
  | .readout _ _ _ _ => True
  | .corner _ => True

/-- No crossing of a forest on a leg that ends nowhere. -/
def RForest.StubFree : RForest → Prop
  | .nil => True
  | .cons t rest => t.StubFree ∧ rest.StubFree
end

/-! ## The keys that the steps read -/

theorem RTree.crossOn_reads (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    ∀ x ∈ (RTree.crossOn key p inv c s).2.2, ∀ κ ∈ x.reads, κ = key ∨ κ ∈ c.keys := by
  match c with
  | .equality .nil => simp [RTree.crossOn, NormStep.reads]
  | .crossing k₂ p₂ inv₂ c₂ => simp [RTree.crossOn, NormStep.reads, RTree.keys]
  | .readout kr k z d => simp [RTree.crossOn, NormStep.reads, RTree.keys]
  | .equality (.cons t rest) => simp [RTree.crossOn]
  | .corner c => simp [RTree.crossOn]

mutual
/-- **The steps of the normal form read keys of the tree or fresh keys.** -/
theorem RTree.norm_reads : ∀ (t : RTree) (s : WordProgram × ℕ), t.keys.Nodup → (∀ κ ∈ t.keys, κ < s.2) →
    ∀ x ∈ (t.norm s).2.2, ∀ κ ∈ x.reads, κ ∈ t.keys ∨ s.2 ≤ κ
  | .equality cs, s, hnd, hlt => by
    simp only [RTree.keys] at hnd hlt
    simpa [RTree.norm, RTree.keys] using RForest.norm_reads cs s hnd hlt
  | .crossing key p inv c, s, hnd, hlt => by
    simp only [RTree.keys, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hlt
    intro x hx κ hκ
    simp only [RTree.norm, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases RTree.norm_reads c s hnd.2 hlt.2 x hx κ hκ with h | h
      · exact Or.inl (by simp [RTree.keys, h])
      · exact Or.inr h
    · rcases RTree.crossOn_reads key p inv (c.norm s).1 (c.norm s).2.1 x hx κ hκ with h | h
      · exact Or.inl (by simp [RTree.keys, h])
      · rcases (RTree.norm_keys c s hnd.2 hlt.2).2.1 κ h with h' | h'
        · exact Or.inl (by simp [RTree.keys, h'])
        · exact Or.inr h'.1
  | .readout _ _ _ _, s, _, _ => by simp [RTree.norm]
  | .corner _, s, _, _ => by simp [RTree.norm]

/-- The steps of the normal form of a forest read keys of the forest or fresh keys. -/
theorem RForest.norm_reads : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.keys.Nodup → (∀ κ ∈ cs.keys, κ < s.2) →
    ∀ x ∈ (cs.norm s).2.2, ∀ κ ∈ x.reads, κ ∈ cs.keys ∨ s.2 ≤ κ
  | .nil, s, _, _ => by simp [RForest.norm]
  | .cons t rest, s, hnd, hlt => by
    simp only [RForest.keys, List.nodup_append, List.mem_append] at hnd hlt
    intro x hx κ hκ
    simp only [RForest.norm, List.mem_append] at hx
    have ht := RTree.norm_keys t s hnd.1 fun κ h => hlt κ (Or.inl h)
    rcases hx with hx | hx
    · rcases RTree.norm_reads t s hnd.1 (fun κ h => hlt κ (Or.inl h)) x hx κ hκ with h | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr h
    · have hlt' : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => by have := hlt κ (Or.inr h); omega
      rcases RForest.norm_reads rest (t.norm s).2.1 hnd.2.1 hlt' x hx κ hκ with h | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr (by omega)
end

/-! ## A crossing over a tree in normal form -/

theorem cexp_mergeNaming {ws ws' : WordProgram} (hw : ∃ more, ws' = ws ++ more) (nm : Naming)
    {key k₁ k₂ n₁ n₂ : ℕ} {it : RItem} (hn : it.node < ws.length) (hk : it.key ≠ key) :
    cexp ws' (mergeNaming nm key k₁ k₂ n₁ n₂) (.inl it) = cexp ws nm (.inl it) :=
  cexp_keep hw hn fun side i => by rw [mergeNaming_ne nm k₁ k₂ n₁ n₂ hk]

theorem cexp_absorbNaming {ws ws' : WordProgram} (hw : ∃ more, ws' = ws ++ more) (nm : Naming)
    {key kc kr n m : ℕ} {it : RItem} (hn : it.node < ws.length) (hk : it.key ≠ key) :
    cexp ws' (absorbNaming nm key kc kr n m) (.inl it) = cexp ws nm (.inl it) :=
  cexp_keep hw hn fun side i => by rw [absorbNaming_ne nm kc kr n m hk]

/-- **A crossing over a tree in normal form coarsens the contour** (one merge or one absorption, or nothing). -/
theorem RTree.crossOn_coarse (key p : ℕ) (inv : Bool) (c' : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hp : p < s.1.length) (hkey : key < s.2) (hkc : key ∉ c'.keys) (hb : c'.NodesBelow s.1.length)
    (hk : ∀ κ ∈ c'.keys, κ < s.2) (hnd : c'.keys.Nodup) (hne : c' ≠ .equality .nil) (nm : Naming) :
    Coarse (RTree.crossOn key p inv c' s).2.2 s.1 nm (RTree.crossOn key p inv c' s).2.1.1
      (normNaming (RTree.crossOn key p inv c' s).2.2 nm) (RTree.crossing key p inv c').citems
      (RTree.crossOn key p inv c' s).1.citems := by
  have hlegs := RTree.crossOn_legs key p inv c' s hB hp hkey hb hk nm
  have idc : ∀ (L : List (RItem ⊕ ℕ)), Coarse [] s.1 nm s.1 nm L L := fun L =>
    Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩
  match c', hne, hlegs with
  | .equality .nil, hne, _ => exact absurd rfl hne
  | .equality (.cons t rest), _, _ => exact idc _
  | .corner c, _, _ => exact idc _
  | .crossing k₂ p₂ inv₂ c₂, _, hlegs =>
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, List.nodup_cons, not_or] at hb hk hnd hkc
    simp only [RTree.crossOn, List.mem_singleton, forall_eq] at hlegs ⊢
    obtain ⟨-, -, -, -, hP, hnear, hfar⟩ := hlegs
    obtain ⟨hgrow, -, -, -, -⟩ := mergeNodes_spec hB inv inv₂ hp hb.1
    simp only [normNaming_single, NormStep.naming] at hP hnear hfar ⊢
    set ws₂ := (mergeNodes s.1 p inv p₂ inv₂).2.2
    set P := (mergeNodes s.1 p inv p₂ inv₂).1
    set n₁ := (crossWord s.1 p inv).length
    set n₂ := (crossWord s.1 p₂ inv₂).length
    set nm₂ := mergeNaming nm s.2 key k₂ n₁ n₂
    have hkey' : key ≠ s.2 := Nat.ne_of_lt hkey
    have hk₂' : k₂ ≠ s.2 := Nat.ne_of_lt hk.1
    have hk12 : k₂ ≠ key := fun e => hkc.1 e.symm
    rw [names_mergeNaming_ne nm hkey', names_mergeNaming_ne nm hk₂'] at hnear hfar
    have l₁ : (s.1.word p).length = n₁ := (length_crossWord s.1 p inv).symm
    have l₂ : (s.1.word p₂).length = n₂ := (length_crossWord s.1 p₂ inv₂).symm
    have b₁ : NBlock [NormStep.merge s.2 key k₂ n₁ n₂ P] s.1 nm ws₂ nm₂
        [.inl ⟨key, some false, p⟩, .inl ⟨k₂, some false, p₂⟩] (.inl ⟨s.2, some false, P⟩) := by
      refine ⟨?_, ?_, .inr ⟨⟨_, rfl⟩, by simp⟩⟩
      · simp [liftSteps, NormStep.applyAll, NormStep.applyItems, hk12]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cexp, RItem.legs, RItem.sideCode, hP,
          l₁, l₂, Nat.add_comm n₂ n₁, hnear, List.map_append]
    have b₂ : NBlock [NormStep.merge s.2 key k₂ n₁ n₂ P] s.1 nm ws₂ nm₂
        [.inl ⟨k₂, some true, p₂⟩, .inl ⟨key, some true, p⟩] (.inl ⟨s.2, some true, P⟩) := by
      refine ⟨?_, ?_, .inr ⟨⟨_, rfl⟩, by simp⟩⟩
      · simp [liftSteps, NormStep.applyAll, NormStep.applyItems, hk12]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cexp, RItem.legs, RItem.sideCode, hP,
          l₁, l₂, hfar, List.map_append]
    have mid : Coarse [NormStep.merge s.2 key k₂ n₁ n₂ P] s.1 nm ws₂ nm₂ c₂.citems c₂.citems := by
      refine Coarse.id fun y hy => ?_
      cases y with
      | inr c => exact ⟨rfl, rfl⟩
      | inl it =>
        obtain ⟨hkey₂, hnode⟩ := RTree.citems_facts c₂ hb.2 it hy
        refine ⟨liftSteps_free fun x hx => ?_, (cexp_mergeNaming hgrow nm hnode ?_).symm⟩
        · simp only [List.mem_singleton] at hx
          subst hx
          simp only [NormStep.reads, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun e => hkc.2 (e ▸ hkey₂), fun e => hnd.1 (e ▸ hkey₂)⟩
        · have := hk.2 _ hkey₂; omega
    have := Coarse.cons b₁ (Coarse.append mid (Coarse.single b₂))
    simpa [RTree.citems] using this
  | .readout kr k z d, _, hlegs =>
    simp only [RTree.NodesBelow, RTree.keys, List.mem_singleton, forall_eq] at hb hk hkc
    simp only [RTree.crossOn, List.mem_singleton, forall_eq] at hlegs ⊢
    obtain ⟨-, -, -, -, hP, hread⟩ := hlegs
    simp only [normNaming_single, NormStep.naming] at hP hread ⊢
    have hkey' : key ≠ s.2 := Nat.ne_of_lt hkey
    have hkr' : kr ≠ s.2 := Nat.ne_of_lt hk
    have hkr : kr ≠ key := fun e => hkc e.symm
    rw [names_absorbNaming_ne nm hkey', names_absorbNaming_ne nm hkr', names_absorbNaming_ne nm hkey'] at hread
    have l₁ : (s.1.word p).length = (crossWord s.1 p inv).length := (length_crossWord s.1 p inv).symm
    refine Coarse.single ⟨?_, ?_, .inr ⟨⟨_, rfl⟩, by simp [RTree.citems]⟩⟩
    · simp [RTree.citems, liftSteps, NormStep.applyAll, NormStep.applyItems, hkr]
    · simp only [RTree.citems, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, cexp,
        RItem.legs, RItem.sideCode, hP, l₁, hread, List.map_append, List.append_assoc, List.cons_append,
        List.nil_append]

/-! ## The normal form -/

mutual
/-- **The normal form of a tree coarsens its contour** (proof of Lemma 14.23, `Trees`): on a tree with distinct keys
below the next fresh key and no crossing on a leg that ends nowhere, at every naming. -/
theorem RTree.norm_coarse (Kt : OpenKit) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → t.keys.Nodup → t.StubFree →
    ∀ nm : Naming,
    Coarse (t.norm s).2.2 s.1 nm (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm) t.citems (t.norm s).1.citems
  | .corner c, s, _, _, _, _, _, _, nm => Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩
  | .readout key k p d, s, _, _, _, _, _, _, nm => Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩
  | .equality cs, s, hB, hb, hk, hf, hnd, hs, nm => by
    have := RForest.norm_coarse Kt cs s hB hb hk hf hnd hs nm
    simp only [RTree.norm, RTree.citems, RTree.citems_collapse]
    exact this
  | .crossing key p inv c, s, hB, hb, hk, hf, hnd, hs, nm => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit,
      List.nodup_cons] at hb hk hf hnd
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
    obtain ⟨knd, kmem, -⟩ := RTree.norm_keys c s hnd.2 hk.2
    have ih := RTree.norm_coarse Kt c s hB hb.2 hk.2 hf hnd.2 hs.2 nm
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
    have hne : (c.norm s).1 ≠ .equality .nil := fun e =>
      Nat.ne_of_gt hs.1 ((RTree.norm_eq_nil_iff c s).mp e)
    have co := RTree.crossOn_coarse key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      (lt_of_lt_of_le hb.1 hok.length_le) (lt_of_lt_of_le hk.1 hok.keys) hkc hb' hk' knd hne
      (normNaming (c.norm s).2.2 nm)
    have := Coarse.trans wrap co
    simp only [RTree.norm, normNaming_append, RTree.citems]
    simpa [RTree.citems] using this

/-- **The normal form of a forest coarsens its contour.** -/
theorem RForest.norm_coarse (Kt : OpenKit) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    cs.keys.Nodup → cs.StubFree → ∀ nm : Naming,
    Coarse (cs.norm s).2.2 s.1 nm (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm) cs.citems
      ((cs.norm s).1.flatMap RTree.citems)
  | .nil, s, _, _, _, _, _, _, nm => Coarse.nil
  | .cons t rest, s, hB, hb, hk, hf, hnd, hs, nm => by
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
    have iht := RTree.norm_coarse Kt t s hB hb.1 hk₁ hf₁ hnd.1 hs.1 nm
    have ihr := RForest.norm_coarse Kt rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂' hnd.2.1 hs.2
      (normNaming (t.norm s).2.2 nm)
    -- the steps of the rest leave the normal form of `t` alone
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
    -- the steps of `t` leave the rest alone
    have B := Coarse.trans (Coarse.id (steps := (t.norm s).2.2) (ws := s.1) (nm := nm) (ws' := (t.norm s).2.1.1)
      (nm' := normNaming (t.norm s).2.2 nm) (L := rest.citems) fun y hy => by
        cases y with
        | inr c => exact ⟨rfl, rfl⟩
        | inl it =>
          obtain ⟨hkey, hnode⟩ := RForest.citems_facts rest hb.2 it hy
          have hlt := hk it.key (.inr hkey)
          refine ⟨liftSteps_free fun x hx hm => ?_, (cexp_keep hok.grow hnode fun side i => by
            rw [hok.naming nm it.key (.inl hlt)]).symm⟩
          rcases RTree.norm_reads t s hnd.1 hk₁ x hx it.key hm with h | h
          · exact hnd.2.2 _ h _ hkey rfl
          · omega) ihr
    have := Coarse.append A B
    simp only [RForest.norm, RForest.citems, List.flatMap_append, RTree.citems_spliceOne, normNaming_append]
    exact this
end

end SymPlGH.Paper.Section14Record
