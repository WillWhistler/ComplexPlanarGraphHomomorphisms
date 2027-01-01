module

public import SymPlGH.Paper.Section14RecordNormRecTrees

/-!
# The normal form of a tree with legs that end nowhere (proof of Lemma 14.23, `Trees`)

A crossing on a leg that ends nowhere is removed by the normal form, and with it the whole subtree without leaves
below it. Its contour is a deletion block (`DBlock`): the contour of a subtree without leaves, every crossing of which
is removed, of which the steps make nothing. The normal form of any tree deletes such blocks from its contour
(`Del`) and coarsens what is left (`RTree.norm_scoarse`, `RTree.crossOn_scoarse`): the surviving items are made into
the items of the normal form block by block, with their legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Deletion blocks -/

/-- **A deletion block**: the contour of a subtree `t₀` without leaves, every crossing of which is removed by a step,
of which the steps make nothing. -/
def DBlock (steps : List NormStep) (B : List (RItem ⊕ ℕ)) : Prop :=
  ∃ t₀ : RTree, B = t₀.citems ∧ t₀.leaves = 0 ∧ B.flatMap (liftSteps steps) = [] ∧
    ∀ κ ∈ t₀.crossingKeys, ∃ p inv, NormStep.stub κ p inv ∈ steps

/-- **Deletion of blocks from a contour**: every entry is kept, or lies in a deletion block. -/
inductive Del (steps : List NormStep) : List (RItem ⊕ ℕ) → List (RItem ⊕ ℕ) → Prop
  | nil : Del steps [] []
  | keep (y : RItem ⊕ ℕ) {L L₀ : List (RItem ⊕ ℕ)} : Del steps L L₀ → Del steps (y :: L) (y :: L₀)
  | drop (B : List (RItem ⊕ ℕ)) {L L₀ : List (RItem ⊕ ℕ)} : DBlock steps B → Del steps L L₀ →
      Del steps (B ++ L) L₀

namespace Del

variable {steps : List NormStep}

theorem refl : ∀ L : List (RItem ⊕ ℕ), Del steps L L
  | [] => .nil
  | y :: L => .keep y (refl L)

theorem append {L₁ L₁' L₂ L₂' : List (RItem ⊕ ℕ)} (h₁ : Del steps L₁ L₁') (h₂ : Del steps L₂ L₂') :
    Del steps (L₁ ++ L₂) (L₁' ++ L₂') := by
  induction h₁ with
  | nil => exact h₂
  | keep y _ ih => exact .keep y ih
  | drop B hB _ ih => rw [List.append_assoc]; exact .drop B hB ih

/-- The entries kept are entries of the contour. -/
theorem sublist {L L₀ : List (RItem ⊕ ℕ)} (h : Del steps L L₀) : L₀.Sublist L := by
  induction h with
  | nil => exact .slnil
  | keep y _ ih => exact ih.cons₂ y
  | drop B _ _ ih => exact ih.trans (List.sublist_append_right B _)

/-- A deletion for some steps is a deletion for others, block by block. -/
theorem mono {steps' : List NormStep} {L L₀ : List (RItem ⊕ ℕ)} (h : Del steps L L₀)
    (hB : ∀ B, (∀ y ∈ B, y ∈ L) → DBlock steps B → DBlock steps' B) : Del steps' L L₀ := by
  induction h with
  | nil => exact .nil
  | keep y _ ih => exact .keep y (ih fun B hs h => hB B (fun z hz => List.mem_cons_of_mem _ (hs z hz)) h)
  | drop B h₁ _ ih =>
    exact .drop B (hB B (fun z hz => List.mem_append_left _ hz) h₁)
      (ih fun B' hs h => hB B' (fun z hz => List.mem_append_right _ (hs z hz)) h)

/-- **The steps make of a contour what they make of the entries kept.** -/
theorem flatMap_lift {L L₀ : List (RItem ⊕ ℕ)} (h : Del steps L L₀) :
    L.flatMap (liftSteps steps) = L₀.flatMap (liftSteps steps) := by
  induction h with
  | nil => rfl
  | keep y _ ih => simp [ih]
  | drop B hB _ ih =>
    obtain ⟨-, -, -, h₀, -⟩ := hB
    rw [List.flatMap_append, h₀, ih, List.nil_append]

end Del

theorem flatMap_lift_id {s : List NormStep} : ∀ {L : List (RItem ⊕ ℕ)}, (∀ y ∈ L, liftSteps s y = [y]) →
    L.flatMap (liftSteps s) = L
  | [], _ => rfl
  | y :: L, h => by
    rw [List.flatMap_cons, h y List.mem_cons_self, flatMap_lift_id fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

theorem DBlock.append_right {s₁ s₂ : List NormStep} {B : List (RItem ⊕ ℕ)} (h : DBlock s₁ B) :
    DBlock (s₁ ++ s₂) B := by
  obtain ⟨t₀, hB, hl, h₀, hk⟩ := h
  refine ⟨t₀, hB, hl, ?_, fun κ hκ => ?_⟩
  · rw [show B.flatMap (liftSteps (s₁ ++ s₂)) = (B.flatMap (liftSteps s₁)).flatMap (liftSteps s₂) by
      rw [List.flatMap_assoc]; congr 1; funext y; exact liftSteps_append s₁ s₂ y, h₀]
    rfl
  · obtain ⟨p, inv, h⟩ := hk κ hκ
    exact ⟨p, inv, List.mem_append_left _ h⟩

theorem DBlock.append_left {s₁ s₂ : List NormStep} {B : List (RItem ⊕ ℕ)} (h : DBlock s₂ B)
    (hfree : ∀ x ∈ s₁, ∀ it, Sum.inl it ∈ B → it.key ∉ x.reads) : DBlock (s₁ ++ s₂) B := by
  obtain ⟨t₀, hB, hl, h₀, hk⟩ := h
  refine ⟨t₀, hB, hl, ?_, fun κ hκ => ?_⟩
  · rw [show B.flatMap (liftSteps (s₁ ++ s₂)) = (B.flatMap (liftSteps s₁)).flatMap (liftSteps s₂) by
      rw [List.flatMap_assoc]; congr 1; funext y; exact liftSteps_append s₁ s₂ y]
    have : B.flatMap (liftSteps s₁) = B := flatMap_lift_id fun y hy => by
      cases y with
      | inl it => exact liftSteps_free fun x hx => hfree x hx it hy
      | inr c => rfl
    rw [this, h₀]
  · obtain ⟨p, inv, h⟩ := hk κ hκ
    exact ⟨p, inv, List.mem_append_right _ h⟩

/-! ## Trees without leaves -/

mutual
/-- **The items of a tree without leaves are sides of its crossings.** -/
theorem RTree.citems_leafless : ∀ t : RTree, t.leaves = 0 →
    ∀ y ∈ t.citems, ∃ it, y = .inl it ∧ it.side.isSome ∧ it.key ∈ t.crossingKeys
  | .equality cs, h, y, hy => RForest.citems_leafless cs h y hy
  | .crossing key p _ c, h, y, hy => by
    simp only [RTree.citems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · exact ⟨_, rfl, rfl, by simp [RTree.crossingKeys]⟩
    · obtain ⟨it, rfl, h₁, h₂⟩ := RTree.citems_leafless c h y hy
      exact ⟨it, rfl, h₁, by simp [RTree.crossingKeys, h₂]⟩
    · exact ⟨_, rfl, rfl, by simp [RTree.crossingKeys]⟩
  | .readout _ _ _ _, h, _, _ => by simp [RTree.leaves] at h
  | .corner _, h, _, _ => by simp [RTree.leaves] at h

theorem RForest.citems_leafless : ∀ cs : RForest, cs.leaves = 0 →
    ∀ y ∈ cs.citems, ∃ it, y = .inl it ∧ it.side.isSome ∧ it.key ∈ cs.crossingKeys
  | .nil, _, y, hy => by simp [RForest.citems] at hy
  | .cons t rest, h, y, hy => by
    simp only [RForest.leaves] at h
    simp only [RForest.citems, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨it, rfl, h₁, h₂⟩ := RTree.citems_leafless t (by omega) y hy
      exact ⟨it, rfl, h₁, by simp [RForest.crossingKeys, h₂]⟩
    · obtain ⟨it, rfl, h₁, h₂⟩ := RForest.citems_leafless rest (by omega) y hy
      exact ⟨it, rfl, h₁, by simp [RForest.crossingKeys, h₂]⟩
end

mutual
/-- **The normal form of a tree without leaves removes every crossing**, and makes no other step. -/
theorem RTree.norm_leafless_steps : ∀ (t : RTree) (s : WordProgram × ℕ), t.leaves = 0 →
    (∀ x ∈ (t.norm s).2.2, x.isStub) ∧ ∀ κ ∈ t.crossingKeys, ∃ p inv, NormStep.stub κ p inv ∈ (t.norm s).2.2
  | .equality cs, s, h => by
    simpa [RTree.norm, RTree.crossingKeys] using RForest.norm_leafless_steps cs s h
  | .crossing key p inv c, s, h => by
    simp only [RTree.leaves] at h
    obtain ⟨h₁, h₂⟩ := RTree.norm_leafless_steps c s h
    obtain ⟨e₁, -⟩ := RTree.norm_leafless c s h
    simp only [RTree.norm, e₁, RTree.crossOn, RTree.crossingKeys, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false]
    refine ⟨fun x hx => ?_, fun κ hκ => ?_⟩
    · rcases hx with hx | rfl
      · exact h₁ x hx
      · trivial
    · rcases hκ with rfl | hκ
      · exact ⟨p, inv, .inr rfl⟩
      · obtain ⟨q, iv, hq⟩ := h₂ κ hκ
        exact ⟨q, iv, .inl hq⟩
  | .readout _ _ _ _, _, h => by simp [RTree.leaves] at h
  | .corner _, _, h => by simp [RTree.leaves] at h

theorem RForest.norm_leafless_steps : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.leaves = 0 →
    (∀ x ∈ (cs.norm s).2.2, x.isStub) ∧ ∀ κ ∈ cs.crossingKeys, ∃ p inv, NormStep.stub κ p inv ∈ (cs.norm s).2.2
  | .nil, _, _ => by simp [RForest.norm, RForest.crossingKeys]
  | .cons t rest, s, h => by
    simp only [RForest.leaves] at h
    obtain ⟨h₁, h₂⟩ := RTree.norm_leafless_steps t s (by omega)
    obtain ⟨-, e⟩ := RTree.norm_leafless t s (by omega)
    obtain ⟨h₃, h₄⟩ := RForest.norm_leafless_steps rest (t.norm s).2.1 (by omega)
    simp only [RForest.norm, RForest.crossingKeys, List.mem_append]
    refine ⟨fun x hx => ?_, fun κ hκ => ?_⟩
    · rcases hx with hx | hx
      · exact h₁ x hx
      · exact h₃ x hx
    · rcases hκ with hκ | hκ
      · obtain ⟨q, iv, hq⟩ := h₂ κ hκ
        exact ⟨q, iv, .inl hq⟩
      · obtain ⟨q, iv, hq⟩ := h₄ κ hκ
        exact ⟨q, iv, .inr hq⟩
end

theorem NormStep.applyAll_nil_items : ∀ s : List NormStep, NormStep.applyAll s [] = []
  | [] => rfl
  | x :: s => by
    show NormStep.applyAll s (x.applyItems []) = []
    cases x <;> exact NormStep.applyAll_nil_items s

/-- Steps that only remove crossings, one of them the crossing of a side, make nothing of the side. -/
theorem NormStep.applyAll_stubs : ∀ (s : List NormStep) (it : RItem), (∀ x ∈ s, x.isStub) →
    (∃ p inv, NormStep.stub it.key p inv ∈ s) → it.side.isSome → NormStep.applyAll s [it] = []
  | [], _, _, ⟨_, _, h⟩, _ => by simp at h
  | x :: s, it, hs, ⟨p, inv, hx⟩, hside => by
    show NormStep.applyAll s (x.applyItems [it]) = []
    have hstub := hs x List.mem_cons_self
    cases x with
    | merge => exact absurd hstub id
    | absorb => exact absurd hstub id
    | stub key q iv =>
      by_cases hk : it.key = key
      · have hn : it.side ≠ none := Option.ne_none_iff_isSome.mpr hside
        have : (NormStep.stub key q iv).applyItems [it] = [] := by
          simp [NormStep.applyItems, hk, hside, hn]
        rw [this]; exact NormStep.applyAll_nil_items s
      · have : (NormStep.stub key q iv).applyItems [it] = [it] := by
          simp [NormStep.applyItems, hk]
        rw [this]
        refine NormStep.applyAll_stubs s it (fun y hy => hs y (List.mem_cons_of_mem _ hy)) ⟨p, inv, ?_⟩ hside
        rcases List.mem_cons.mp hx with h | h
        · cases h; exact absurd rfl hk
        · exact h

/-- **The contour of a tree without leaves is a deletion block** for its normal form. -/
theorem RTree.dblock_leafless (t : RTree) (s : WordProgram × ℕ) (h : t.leaves = 0) :
    DBlock (t.norm s).2.2 t.citems := by
  obtain ⟨h₁, h₂⟩ := RTree.norm_leafless_steps t s h
  refine ⟨t, rfl, h, ?_, h₂⟩
  refine List.flatMap_eq_nil_iff.mpr fun y hy => ?_
  obtain ⟨it, rfl, hside, hk⟩ := RTree.citems_leafless t h y hy
  simp only [liftSteps, List.map_eq_nil_iff]
  exact NormStep.applyAll_stubs _ it h₁ (h₂ it.key hk) hside

/-! ## The normal form deletes and coarsens -/

/-- **A crossing over a tree in normal form deletes and coarsens the contour**: a crossing on a leg that ends
nowhere is one deletion block; otherwise one merge, one absorption or nothing coarsens it. -/
theorem RTree.crossOn_scoarse (key p : ℕ) (inv : Bool) (c' : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hp : p < s.1.length) (hkey : key < s.2) (hkc : key ∉ c'.keys) (hb : c'.NodesBelow s.1.length)
    (hk : ∀ κ ∈ c'.keys, κ < s.2) (hnd : c'.keys.Nodup) (nm : Naming) :
    ∃ L₀, Del (RTree.crossOn key p inv c' s).2.2 (RTree.crossing key p inv c').citems L₀ ∧
      Coarse (RTree.crossOn key p inv c' s).2.2 s.1 nm (RTree.crossOn key p inv c' s).2.1.1
        (normNaming (RTree.crossOn key p inv c' s).2.2 nm) L₀ (RTree.crossOn key p inv c' s).1.citems := by
  by_cases hne : c' = .equality .nil
  · subst hne
    refine ⟨[], ?_, Coarse.nil⟩
    have hD : DBlock (RTree.crossOn key p inv (.equality .nil) s).2.2
        (RTree.crossing key p inv (.equality .nil)).citems := by
      refine ⟨RTree.crossing key p inv (.equality .nil), rfl, rfl, ?_, fun κ hκ => ?_⟩
      · refine List.flatMap_eq_nil_iff.mpr fun y hy => ?_
        simp only [RTree.citems, RForest.citems, List.nil_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;>
          simp [liftSteps, RTree.crossOn, NormStep.applyAll, NormStep.applyItems]
      · simp only [RTree.crossingKeys, RForest.crossingKeys, List.mem_singleton] at hκ
        subst hκ
        exact ⟨p, inv, by simp [RTree.crossOn]⟩
    simpa using Del.drop _ hD Del.nil
  · exact ⟨_, Del.refl _, RTree.crossOn_coarse key p inv c' s hB hp hkey hkc hb hk hnd hne nm⟩

theorem del_leafless (t : RTree) (s : WordProgram × ℕ) (hl : t.leaves = 0) (ws ws' : WordProgram)
    (nm nm' : Naming) :
    ∃ L₀, Del (t.norm s).2.2 t.citems L₀ ∧ Coarse (t.norm s).2.2 ws nm ws' nm' L₀ (t.norm s).1.citems := by
  refine ⟨[], by simpa using Del.drop _ (RTree.dblock_leafless t s hl) Del.nil, ?_⟩
  rw [(RTree.norm_leafless t s hl).1]
  exact Coarse.nil

mutual
/-- **The normal form of a tree deletes blocks from its contour and coarsens the rest** (proof of Lemma 14.23,
`Trees`): on a tree with distinct keys below the next fresh key, at every naming. -/
theorem RTree.norm_scoarse (Kt : OpenKit) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → t.keys.Nodup → ∀ nm : Naming,
    ∃ L₀, Del (t.norm s).2.2 t.citems L₀ ∧
      Coarse (t.norm s).2.2 s.1 nm (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm) L₀ (t.norm s).1.citems
  | .corner c, s, _, _, _, _, _, nm => ⟨_, Del.refl _, Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩⟩
  | .readout key k p d, s, _, _, _, _, _, nm => ⟨_, Del.refl _, Coarse.id fun y _ => ⟨liftSteps_nil y, rfl⟩⟩
  | .equality cs, s, hB, hb, hk, hf, hnd, nm => by
    obtain ⟨L₀, hD, hC⟩ := RForest.norm_scoarse Kt cs s hB hb hk hf hnd nm
    refine ⟨L₀, ?_, ?_⟩
    · simpa only [RTree.norm, RTree.citems] using hD
    · simp only [RTree.norm, RTree.citems_collapse]
      exact hC
  | .crossing key p inv c, s, hB, hb, hk, hf, hnd, nm => by
    by_cases hl : c.leaves = 0
    · exact del_leafless (.crossing key p inv c) s (by simpa [RTree.leaves] using hl) _ _ _ _
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit,
      List.nodup_cons] at hb hk hf hnd
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
    obtain ⟨knd, kmem, -⟩ := RTree.norm_keys c s hnd.2 hk.2
    obtain ⟨L₀, hD, ih⟩ := RTree.norm_scoarse Kt c s hB hb.2 hk.2 hf hnd.2 nm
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
    refine ⟨.inl ⟨key, some false, p⟩ :: (L₀ ++ [.inl ⟨key, some true, p⟩]), ?_, ?_⟩
    · simp only [RTree.norm, RTree.citems]
      exact (Del.keep _ (Del.append hD (Del.refl _))).mono fun B _ h => h.append_right
    · have := Coarse.trans wrap co
      simp only [RTree.norm, normNaming_append, RTree.citems]
      simpa [RTree.citems] using this

/-- **The normal form of a forest deletes blocks from its contour and coarsens the rest.** -/
theorem RForest.norm_scoarse (Kt : OpenKit) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    cs.keys.Nodup → ∀ nm : Naming,
    ∃ L₀, Del (cs.norm s).2.2 cs.citems L₀ ∧
      Coarse (cs.norm s).2.2 s.1 nm (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm) L₀
        ((cs.norm s).1.flatMap RTree.citems)
  | .nil, s, _, _, _, _, _, nm => ⟨[], .nil, Coarse.nil⟩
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
    obtain ⟨Lt, Dt, iht⟩ := RTree.norm_scoarse Kt t s hB hb.1 hk₁ hf₁ hnd.1 nm
    obtain ⟨Lr, Dr, ihr⟩ := RForest.norm_scoarse Kt rest (t.norm s).2.1 hok.backward hb₂ hk₂ hf₂' hnd.2.1
      (normNaming (t.norm s).2.2 nm)
    -- the steps of `t` read no key of the rest
    have freeR : ∀ x ∈ (t.norm s).2.2, ∀ it, Sum.inl it ∈ rest.citems → it.key ∉ x.reads := by
      intro x hx it hit hm
      obtain ⟨hkey, -⟩ := RForest.citems_facts rest hb.2 it hit
      have hlt := hk it.key (.inr hkey)
      rcases RTree.norm_reads t s hnd.1 hk₁ x hx it.key hm with h | h
      · exact hnd.2.2 _ h _ hkey rfl
      · omega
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
      (nm' := normNaming (t.norm s).2.2 nm) (L := Lr) fun y hy => by
        cases y with
        | inr c => exact ⟨rfl, rfl⟩
        | inl it =>
          have hit : Sum.inl it ∈ rest.citems := Dr.sublist.subset hy
          obtain ⟨hkey, hnode⟩ := RForest.citems_facts rest hb.2 it hit
          have hlt := hk it.key (.inr hkey)
          exact ⟨liftSteps_free fun x hx => freeR x hx it hit, (cexp_keep hok.grow hnode fun side i => by
            rw [hok.naming nm it.key (.inl hlt)]).symm⟩) ihr
    refine ⟨Lt ++ Lr, ?_, ?_⟩
    · simp only [RForest.norm, RForest.citems]
      refine Del.append (Dt.mono fun B _ h => h.append_right) (Dr.mono fun B hs h => h.append_left ?_)
      exact fun x hx it hit => freeR x hx it (hs _ hit)
    · have := Coarse.append A B
      simp only [RForest.norm, List.flatMap_append, RTree.citems_spliceOne, normNaming_append]
      exact this
end

/-- **What the normal form makes of the contour**: the steps make the contour into the contour of the normal form,
and the legs of the entries kept are the legs of the normal form. -/
theorem RTree.norm_scoarse_eq (Kt : OpenKit) (t : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2) (hf : t.ReadoutsFit s.1) (hnd : t.keys.Nodup)
    (nm : Naming) : ∃ L₀, Del (t.norm s).2.2 t.citems L₀ ∧
      t.citems.flatMap (liftSteps (t.norm s).2.2) = (t.norm s).1.citems ∧
      L₀.flatMap (cexp s.1 nm) = (t.norm s).1.citems.flatMap (cexp (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm)) := by
  obtain ⟨L₀, hD, hC⟩ := RTree.norm_scoarse Kt t s hB hb hk hf hnd nm
  obtain ⟨h₁, h₂⟩ := Coarse.map_eq hC
  exact ⟨L₀, hD, by rw [hD.flatMap_lift, h₁], h₂⟩

end SymPlGH.Paper.Section14Record
