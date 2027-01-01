module

public import SymPlGH.Decision.Even.Open.StateM2Step

/-!
# Surgery on the trees, the names and the region maps of the open state

Section 14 (the identities sum only deleted internal indices, inserting fresh names at new
joins; the incidence invariants): the moves of the open reduction put a tree in place of
a leaf (`CTree.substAt`), add strips on stems and on fringes, draw fresh names for many words at once, and insert cups
into the white maps. This file gives the facts the invariant of the open state reads on these operations:

* `CTree.items_substAt`, `CTree.leaves_substAt`, `CTree.WF_substAt`, `CTree.DecsIn_substAt`,
  `CTree.wordLegs_substAt`: a tree with a tree in place of a leaf;
* `Supply.allocateMany`, `freshAbove`: fresh names for many words, and fresh names without letters;
* `insertCups`, `mem_insertCups`, `insertCups_apply`: several cups inserted into one plane map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### A tree in place of a leaf -/

/-- A contour of legs is kept by the replacement of a leaf. -/
theorem flatMap_map_inl_replace (k : ℕ) (X : List Item) (a : List ℕ) :
    (a.map (Sum.inl : ℕ → Item)).flatMap (fun i => if i = Sum.inr k then X else [i]) = a.map Sum.inl := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [ih]

mutual
/-- **The contour of a tree with a tree in place of the leaf `k`.** -/
theorem CTree.items_substAt (k : ℕ) (s : CTree) : ∀ t : CTree,
    (t.substAt k s).items = t.items.flatMap (fun i => if i = Sum.inr k then s.items else [i])
  | .copy cs => by
      simp only [CTree.substAt, CTree.items]
      exact CForest.items_substAt k s cs
  | .strip W a b c => by
      simp only [CTree.substAt, CTree.items, List.flatMap_append, CTree.items_substAt k s c,
        flatMap_map_inl_replace]
  | .decoder d a => by
      simp only [CTree.substAt, CTree.items, flatMap_map_inl_replace]
  | .leaf j => by
      by_cases h : j = k
      · subst h; simp [CTree.substAt, CTree.items]
      · simp [CTree.substAt, CTree.items, h]

/-- The contour of a forest with a tree in place of the leaf `k`. -/
theorem CForest.items_substAt (k : ℕ) (s : CTree) : ∀ cs : CForest,
    (cs.substAt k s).items = cs.items.flatMap (fun i => if i = Sum.inr k then s.items else [i])
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.substAt, CForest.items, List.flatMap_append, CTree.items_substAt k s t,
        CForest.items_substAt k s rest]
end

mutual
/-- **The leaves of a tree with a tree in place of the leaf `k`.** -/
theorem CTree.leaves_substAt (k : ℕ) (s : CTree) : ∀ t : CTree,
    (t.substAt k s).leaves = t.leaves.flatMap (fun j => if j = k then s.leaves else [j])
  | .copy cs => by
      simp only [CTree.substAt, CTree.leaves]
      exact CForest.leaves_substAt k s cs
  | .strip W a b c => by
      simp only [CTree.substAt, CTree.leaves]
      exact CTree.leaves_substAt k s c
  | .decoder d a => by simp [CTree.substAt, CTree.leaves]
  | .leaf j => by
      by_cases h : j = k
      · subst h; simp [CTree.substAt, CTree.leaves]
      · simp [CTree.substAt, CTree.leaves, h]

/-- The leaves of a forest with a tree in place of the leaf `k`. -/
theorem CForest.leaves_substAt (k : ℕ) (s : CTree) : ∀ cs : CForest,
    (cs.substAt k s).leaves = cs.leaves.flatMap (fun j => if j = k then s.leaves else [j])
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.substAt, CForest.leaves, List.flatMap_append, CTree.leaves_substAt k s t,
        CForest.leaves_substAt k s rest]
end

variable {K : StrandKit} {letters : List ℕ}

mutual
/-- **A well-formed tree in place of a leaf of a well-formed tree** gives a well-formed tree. -/
theorem CTree.WF_substAt (k : ℕ) {s : CTree} (hs : s.WF K letters) : ∀ t : CTree, t.WF K letters →
    (t.substAt k s).WF K letters
  | .copy cs, h => CForest.WF_substAt k hs cs h
  | .strip W a b c, h => by
      obtain ⟨ha, hb, hW, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
        c.WF K letters := h
      exact ⟨ha, hb, hW, CTree.WF_substAt k hs c hc⟩
  | .decoder d a, h => h
  | .leaf j, _ => by
      unfold CTree.substAt
      split_ifs
      · exact hs
      · trivial

/-- A well-formed tree in place of a leaf of a well-formed forest. -/
theorem CForest.WF_substAt (k : ℕ) {s : CTree} (hs : s.WF K letters) : ∀ cs : CForest, cs.WF K letters →
    (cs.substAt k s).WF K letters
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.WF_substAt k hs t h.1, CForest.WF_substAt k hs rest h.2⟩
end

mutual
/-- **The decoders of a tree with a tree in place of a leaf** are among the listed decoders. -/
theorem CTree.DecsIn_substAt (ds : List ℕ) (k : ℕ) {s : CTree} (hs : s.DecsIn ds) : ∀ t : CTree, t.DecsIn ds →
    (t.substAt k s).DecsIn ds
  | .copy cs, h => CForest.DecsIn_substAt ds k hs cs h
  | .strip W a b c, h => CTree.DecsIn_substAt ds k hs c h
  | .decoder d a, h => h
  | .leaf j, _ => by
      unfold CTree.substAt
      split_ifs
      · exact hs
      · trivial

/-- The decoders of a forest with a tree in place of a leaf. -/
theorem CForest.DecsIn_substAt (ds : List ℕ) (k : ℕ) {s : CTree} (hs : s.DecsIn ds) : ∀ cs : CForest,
    cs.DecsIn ds → (cs.substAt k s).DecsIn ds
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.DecsIn_substAt ds k hs t h.1, CForest.DecsIn_substAt ds k hs rest h.2⟩
end

mutual
/-- **A tree reading the letters of its legs in place of a leaf** of a well-formed tree reading the letters of its
legs gives a tree reading the letters of its legs. -/
theorem CTree.wordLegs_substAt (ltr : ℕ → Letter) (k : ℕ) {s : CTree} (hs : s.word K = s.legs.map ltr) :
    ∀ t : CTree, t.WF K letters → t.word K = t.legs.map ltr → (t.substAt k s).word K = (t.substAt k s).legs.map ltr
  | .copy cs, hW, h => CForest.wordLegs_substAt ltr k hs cs hW h
  | .strip W a b c, hW, h => by
      obtain ⟨ha, -, -, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
        c.WF K letters := hW
      simp only [CTree.word, CTree.legs, List.map_append] at h
      simp only [CTree.substAt, CTree.word, CTree.legs, List.map_append]
      have l₁ : (WordNode.dualWord W).length = (a.map ltr).length := by
        rw [dualWord_length, List.length_map, ha]
      obtain ⟨h₁, h₂⟩ := List.append_inj h l₁
      have l₂ : (c.word K).length = (c.legs.map ltr).length := by
        rw [List.length_map, CTree.legs_length letters c hc]
      obtain ⟨h₃, h₄⟩ := List.append_inj h₂ l₂
      rw [h₁, CTree.wordLegs_substAt ltr k hs c hc h₃, h₄]
  | .decoder d a, _, h => by simpa only [CTree.substAt] using h
  | .leaf j, _, h => by
      unfold CTree.substAt
      split_ifs
      · exact hs
      · exact h

/-- A tree reading the letters of its legs in place of a leaf of a forest reading the letters of its legs. -/
theorem CForest.wordLegs_substAt (ltr : ℕ → Letter) (k : ℕ) {s : CTree} (hs : s.word K = s.legs.map ltr) :
    ∀ cs : CForest, cs.WF K letters → cs.word K = cs.legs.map ltr →
      (cs.substAt k s).word K = (cs.substAt k s).legs.map ltr
  | .nil, _, _ => rfl
  | .cons t rest, hW, h => by
      simp only [CForest.word, CForest.legs, List.map_append] at h
      simp only [CForest.substAt, CForest.word, CForest.legs, List.map_append]
      have l : (t.word K).length = (t.legs.map ltr).length := by
        rw [List.length_map, CTree.legs_length letters t hW.1]
      obtain ⟨h₁, h₂⟩ := List.append_inj h l
      rw [CTree.wordLegs_substAt ltr k hs t hW.1 h₁, CForest.wordLegs_substAt ltr k hs rest hW.2 h₂]
end

/-! ### Fresh names -/

/-! ### Several cups in one plane map -/
/-- **Cups inserted into a map**: the map read after `p` names, with the block of each pair `(m, A)` (`2m` names, a cup)
followed by the `|A|` names of the segment after it. -/
def insertCups (R : List ℕ → ℂ) : ℕ → List (ℕ × ℕ) → List ℕ → ℂ
  | _, [] => R
  | p, (m, a) :: rest => PlaneMaps.insertF p (2 * m) (insertCups R (p + a) rest) (cupLen m)


/-! ### Cup blocks inserted into a reading -/

/-- **A reading with cup blocks inserted**: `n` is `o` with the blocks `yf ++ ys.reverse` of the pairs `(yf, ys)`
inserted, the pairs listed in the order of their blocks. -/
inductive CupsIn : List Item → List Item → List (List ℕ × List ℕ) → Prop
  | nil : CupsIn [] [] []
  | item (x : Item) {o n : List Item} {c : List (List ℕ × List ℕ)} : CupsIn o n c → CupsIn (x :: o) (x :: n) c
  | cup (yf ys : List ℕ) {o n : List Item} {c : List (List ℕ × List ℕ)} :
      CupsIn o n c → CupsIn o ((yf ++ ys.reverse).map Sum.inl ++ n) ((yf, ys) :: c)

namespace CupsIn

/-- Every item list is obtained from itself with no cups. -/
theorem refl : ∀ o : List Item, CupsIn o o []
  | [] => .nil
  | x :: o => .item x (refl o)

/-- Cup relations concatenate. -/
theorem append {o₁ n₁ : List Item} {c₁ : List (List ℕ × List ℕ)} (h₁ : CupsIn o₁ n₁ c₁) :
    ∀ {o₂ n₂ : List Item} {c₂ : List (List ℕ × List ℕ)}, CupsIn o₂ n₂ c₂ → CupsIn (o₁ ++ o₂) (n₁ ++ n₂) (c₁ ++ c₂) := by
  induction h₁ with
  | nil => intro _ _ _ h₂; simpa using h₂
  | item x _ ih => intro _ _ _ h₂; exact .item x (ih h₂)
  | cup yf ys _ ih =>
      intro _ _ _ h₂
      simpa only [List.append_assoc, List.cons_append] using CupsIn.cup yf ys (ih h₂)

/-- One block inserted. -/
theorem single (A B : List Item) (yf ys : List ℕ) :
    CupsIn (A ++ B) (A ++ (yf ++ ys.reverse).map Sum.inl ++ B) [(yf, ys)] := by
  simpa only [List.append_assoc, List.nil_append, List.append_nil] using
    (refl A).append (CupsIn.cup yf ys (refl B))

/-- An item list obtained with no cups is the original list. -/
theorem eq_of_nil : ∀ {o n : List Item}, CupsIn o n [] → n = o := by
  intro o n h
  generalize hc : ([] : List (List ℕ × List ℕ)) = c at h
  induction h with
  | nil => rfl
  | item x _ ih => rw [ih hc]
  | cup _ _ _ _ => cases hc

/-- **The first block of an insertion**, after a part of the old reading. -/
theorem split_first {o n : List Item} {yf ys : List ℕ} {c : List (List ℕ × List ℕ)}
    (h : CupsIn o n ((yf, ys) :: c)) : ∃ A o' B, o = A ++ o' ∧ n = A ++ (yf ++ ys.reverse).map Sum.inl ++ B ∧
      CupsIn o' B c := by
  generalize hc : (yf, ys) :: c = cs at h
  induction h with
  | nil => cases hc
  | item x _ ih =>
      obtain ⟨A, o', B, e₁, e₂, h'⟩ := ih hc
      exact ⟨x :: A, o', B, by rw [e₁]; rfl, by rw [e₂]; rfl, h'⟩
  | cup yf' ys' h' _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj hc).1
      rw [(List.cons.inj hc).2]
      exact ⟨[], _, _, rfl, rfl, h'⟩

/-- **Blocks around an item of the old reading**: the blocks before the item go with the part before it, the blocks
after it with the part after it. -/
theorem split_at_item {x : Item} : ∀ {S T n : List Item} {c : List (List ℕ × List ℕ)},
    CupsIn (S ++ x :: T) n c → ∃ (S' T' : List Item) (c₁ c₂ : List (List ℕ × List ℕ)),
      n = S' ++ x :: T' ∧ c = c₁ ++ c₂ ∧ CupsIn S S' c₁ ∧ CupsIn T T' c₂ := by
  intro S T n c h
  generalize ho : S ++ x :: T = o at h
  induction h generalizing S with
  | nil => cases S <;> cases ho
  | item y h' ih =>
      cases S with
      | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj ho
          exact ⟨[], _, [], _, rfl, rfl, .nil, h'⟩
      | cons z S₀ =>
          obtain ⟨rfl, ho'⟩ := List.cons.inj ho
          obtain ⟨S', T', c₁, c₂, e, ec, h₁, h₂⟩ := ih ho'
          exact ⟨z :: S', T', c₁, c₂, by rw [e]; rfl, ec, .item z h₁, h₂⟩
  | cup yf ys h' ih =>
      obtain ⟨S', T', c₁, c₂, e, ec, h₁, h₂⟩ := ih ho
      exact ⟨(yf ++ ys.reverse).map Sum.inl ++ S', T', (yf, ys) :: c₁, c₂, by rw [e, List.append_assoc], by
        rw [ec]; rfl, .cup yf ys h₁, h₂⟩

/-- Empty blocks may be left out. -/
theorem filter_ne_nil : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    (∀ p ∈ c, p.1 = [] → p.2 = []) → CupsIn o n (c.filter fun p => !p.1.isEmpty) := by
  intro o n c h hc
  induction h with
  | nil => exact .nil
  | item x _ ih => exact .item x (ih hc)
  | cup yf ys _ ih =>
      have ih' := ih fun p hp => hc p (List.mem_cons_of_mem _ hp)
      cases yf with
      | nil =>
          have hys : ys = [] := hc _ List.mem_cons_self rfl
          subst hys
          simpa using ih'
      | cons y yt =>
          simpa using CupsIn.cup (y :: yt) ys ih'

end CupsIn

/-- The names of a list of cups. -/
def cupNames (cs : List (List ℕ × List ℕ)) : List ℕ := cs.flatMap fun p => p.1 ++ p.2

namespace CupsIn

/-- An item of the new reading is an item of the old one or a leg of a block. -/
theorem mem_or_leg : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    ∀ x ∈ n, x ∈ o ∨ ∃ m, x = Sum.inl m := by
  intro o n c h
  induction h with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | item y _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rcases ih x hx with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
  | cup yf ys _ ih =>
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
        exact Or.inr ⟨m, rfl⟩
      · exact ih x h

/-- **The blocks hold no other items**: the items that are not legs are those of the old reading. -/
theorem getRight : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    n.filterMap Sum.getRight? = o.filterMap Sum.getRight? := by
  intro o n c h
  induction h with
  | nil => rfl
  | item x _ ih =>
      cases x with
      | inl a => simp only [List.filterMap_cons, Sum.getRight?_inl]; exact ih
      | inr a => simp [ih]
  | cup yf ys _ ih =>
      rw [List.filterMap_append, ih, List.filterMap_eq_nil_iff.mpr (fun x hx => by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx; rfl), List.nil_append]

/-- **The legs of the new reading** are the old legs and the names of the blocks. -/
theorem legs_perm : ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c →
    (itemLegs n).Perm (itemLegs o ++ cupNames c) := by
  intro o n c h
  induction h with
  | nil => simp [itemLegs, cupNames]
  | item x _ ih =>
      rw [List.perm_iff_count] at ih ⊢
      intro m
      have := ih m
      cases x with
      | inl a =>
          simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.count_cons, List.count_append] at this ⊢
          omega
      | inr a =>
          simpa only [itemLegs, List.filterMap_cons, Sum.getLeft?_inr] using this
  | cup yf ys _ ih =>
      rw [List.perm_iff_count] at ih ⊢
      intro m
      have := ih m
      have hr := (List.reverse_perm ys).count_eq m
      simp only [itemLegs_append, itemLegs_map_inl, cupNames, List.flatMap_cons, List.count_append] at this hr ⊢
      omega

end CupsIn

/-- Two different entries of a list whose images are disjoint when flattened without repetition. -/
theorem not_mem_both_of_nodup {α β : Type} {f : α → List β} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ {p q : α}, p ∈ l → q ∈ l → p ≠ q → ∀ m, m ∈ f p → m ∈ f q → False
  | [], _, _, _, hp, _, _, _, _, _ => absurd hp List.not_mem_nil
  | x :: l, h, p, q, hp, hq, hpq, m, hmp, hmq => by
      rw [List.flatMap_cons] at h
      obtain ⟨-, hl, hdis⟩ := List.nodup_append.mp h
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · exact hpq rfl
      · exact hdis m hmp m (List.mem_flatMap.mpr ⟨q, hq', hmq⟩) rfl
      · exact hdis m hmq m (List.mem_flatMap.mpr ⟨p, hp', hmp⟩) rfl
      · exact not_mem_both_of_nodup hl hp' hq' hpq m hmp hmq

/-- **The cups of a reading in the order of its legs**: for each leg that is the first renamed leg of a listed cup, that
cup. -/
def orderCups (legs : List ℕ) (cs : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  legs.filterMap fun n => cs.find? fun p => p.1.head? == some n

/-- No leg outside the names of the listed cups starts a cup. -/
theorem orderCups_of_not_mem {cs : List (List ℕ × List ℕ)} {legs : List ℕ} (h : ∀ m ∈ legs, m ∉ cupNames cs) :
    orderCups legs cs = [] := by
  unfold orderCups
  rw [List.filterMap_eq_nil_iff]
  intro m hm
  rw [List.find?_eq_none]
  intro p hp hpm
  cases hq : p.1 with
  | nil => rw [hq] at hpm; simp at hpm
  | cons y yt =>
      rw [hq] at hpm
      simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hpm
      subst hpm
      exact h y hm (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ (by rw [hq]; exact List.mem_cons_self)⟩)

/-- **The cups of an insertion, read in the order of the legs**: with all names of the listed cups distinct and new to
the old reading, and the cups of the insertion among them, the cups read off the legs are those of the insertion with
a renamed leg. -/
theorem orderCups_eq {cs : List (List ℕ × List ℕ)} (hnd : (cupNames cs).Nodup) :
    ∀ {o n : List Item} {c : List (List ℕ × List ℕ)}, CupsIn o n c → (∀ p ∈ c, p ∈ cs) →
      (∀ m ∈ cupNames cs, m ∉ itemLegs o) →
      orderCups (itemLegs n) cs = c.filter fun p => !p.1.isEmpty := by
  intro o n c h
  induction h with
  | nil => intro _ _; rfl
  | item x h ih =>
      intro hc hf
      cases x with
      | inr a =>
          have hf' : ∀ m ∈ cupNames cs, m ∉ itemLegs _ := fun m hm hm' =>
            hf m hm (by simpa only [itemLegs, List.filterMap_cons, Sum.getLeft?_inr] using hm')
          simpa only [itemLegs, List.filterMap_cons, Sum.getLeft?_inr] using ih hc hf'
      | inl a =>
          have ha : a ∉ cupNames cs := fun hm => hf a hm (by simp [itemLegs])
          have hf' : ∀ m ∈ cupNames cs, m ∉ itemLegs _ := fun m hm hm' =>
            hf m hm (by simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl]; exact List.mem_cons_of_mem _ hm')
          have hnone : orderCups [a] cs = [] := orderCups_of_not_mem fun m hm => by
            rw [List.mem_singleton.mp hm]; exact ha
          have := ih hc hf'
          simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl] at this ⊢
          rw [show a :: List.filterMap Sum.getLeft? _ = [a] ++ List.filterMap Sum.getLeft? _ from rfl]
          unfold orderCups at this hnone ⊢
          rw [List.filterMap_append, hnone, List.nil_append]
          exact this
  | cup yf ys h ih =>
      intro hc hf
      have hpc : (yf, ys) ∈ cs := hc _ List.mem_cons_self
      have rest := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) hf
      have ownNd : (yf ++ ys).Nodup := (List.nodup_flatMap.mp hnd).1 _ hpc
      -- a name of the block that starts a listed cup starts this cup
      have own : ∀ m ∈ yf ++ ys, ∀ p ∈ cs, p.1.head? = some m → p = (yf, ys) := by
        intro m hm p hp hpm
        by_contra hne
        exact not_mem_both_of_nodup hnd hp hpc hne m
          (List.mem_append_left _ (List.mem_of_mem_head? hpm)) hm
      rw [itemLegs_append, itemLegs_map_inl]
      unfold orderCups at rest ⊢
      rw [List.filterMap_append, rest]
      cases yf with
      | nil =>
          have hblk : (([] ++ ys.reverse).filterMap fun n =>
              cs.find? fun (p : List ℕ × List ℕ) => p.1.head? == some n) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro m hm
            rw [List.find?_eq_none]
            intro p hp hpm
            have hm' : m ∈ ([] : List ℕ) ++ ys := List.mem_append_right _ (List.mem_reverse.mp (by simpa using hm))
            have hpm' : p.1.head? = some m := by simpa using hpm
            have := own m hm' p hp hpm'
            rw [this] at hpm'
            simp at hpm'
          rw [hblk]
          simp
      | cons y yt =>
          have hfind : (cs.find? fun (p : List ℕ × List ℕ) => p.1.head? == some y) = some (y :: yt, ys) := by
            obtain ⟨p, hp⟩ : ∃ p, cs.find? (fun (p : List ℕ × List ℕ) => p.1.head? == some y) = some p := by
              rw [← Option.isSome_iff_exists, List.find?_isSome]
              exact ⟨_, hpc, by simp⟩
            have hpm := List.find?_some hp
            have hpmem := List.mem_of_find?_eq_some hp
            simp only [beq_iff_eq] at hpm
            rw [hp, own y (List.mem_append_left _ List.mem_cons_self) p hpmem hpm]
          have htail : ((yt ++ ys.reverse).filterMap fun n =>
              cs.find? fun (p : List ℕ × List ℕ) => p.1.head? == some n) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro m hm
            rw [List.find?_eq_none]
            intro p hp hpm
            have hpm' : p.1.head? = some m := by simpa using hpm
            have hm' : m ∈ (y :: yt) ++ ys := by
              rcases List.mem_append.mp hm with h | h
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
              · exact List.mem_append_right _ (List.mem_reverse.mp h)
            have := own m hm' p hp hpm'
            rw [this] at hpm'
            simp only [List.head?_cons, Option.some.injEq] at hpm'
            subst hpm'
            rcases List.mem_append.mp hm with h | h
            · exact (List.nodup_cons.mp ownNd).1 (List.mem_append_left _ h)
            · exact (List.nodup_cons.mp ownNd).1 (List.mem_append_right _ (List.mem_reverse.mp h))
          rw [List.cons_append, List.filterMap_cons, hfind, htail]
          simp

/-- **Cups inserted at the names of their first legs**: each block found by the first of its renamed legs, the maps
inserted from the first block on. -/
def insertCupsAt : List (List ℕ × List ℕ) → List ℕ → (List ℕ → ℂ) → (List ℕ → ℂ)
  | [], _, R => R
  | (yf, _) :: rest, legs, R =>
      insertCup yf.head? yf.length legs
        (insertCupsAt rest (legs.take (legs.idxOf (yf.headD 0)) ++
          legs.drop (legs.idxOf (yf.headD 0) + 2 * yf.length)) R)

/-- Removing an inserted block from the legs of a reading. -/
theorem legs_remove_block (A B : List Item) {yf ys : List ℕ} (hlen : ys.length = yf.length)
    (hA : ∀ y, yf.head? = some y → y ∉ itemLegs A) :
    (itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).take
        ((itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).idxOf (yf.headD 0)) ++
      (itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).drop
        ((itemLegs (A ++ (yf ++ ys.reverse).map Sum.inl ++ B)).idxOf (yf.headD 0) + 2 * yf.length) =
      itemLegs (A ++ B) := by
  cases yf with
  | nil =>
      have hys : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hys
      simp
  | cons y rest =>
      have hy : y ∉ itemLegs A := hA y rfl
      have hidx : (itemLegs (A ++ ((y :: rest) ++ ys.reverse).map Sum.inl ++ B)).idxOf ((y :: rest).headD 0) =
          (itemLegs A).length := by
        have := idxOf_insert A B y (rest ++ ys.reverse) hy
        simp only [List.headD_cons]
        rw [List.cons_append]
        exact this
      have hL : itemLegs (A ++ ((y :: rest) ++ ys.reverse).map Sum.inl ++ B) =
          itemLegs A ++ (((y :: rest) ++ ys.reverse) ++ itemLegs B) := by
        rw [itemLegs_append, itemLegs_append, itemLegs_map_inl, List.append_assoc]
      have hl : ((y :: rest) ++ ys.reverse).length = 2 * (y :: rest).length := by
        simp [hlen]; ring
      rw [hidx, hL, List.take_left' rfl, ← List.drop_drop, List.drop_left' rfl, ← hl, List.drop_left' rfl,
        itemLegs_append]

/-- **Cups inserted into a plane map are plane**: blocks whose renamed legs carry a word and whose strip legs carry it
with flipped orientations, the first renamed leg of each block new to the old reading. -/
theorem mem_insertCupsAt {dim : ℕ → ℕ} (PM : PlaneMaps dim ℂ) {ltr : ℕ → Letter} :
    ∀ (cups : List (List ℕ × List ℕ)) {o n : List Item} {R : List ℕ → ℂ}, CupsIn o n cups →
      (∀ p ∈ cups, ∃ Y : Word, p.1.map ltr = Y ∧ p.2.map ltr = Y.map flipLetter) →
      (∀ p ∈ cups, ∀ y, p.1.head? = some y → y ∉ itemLegs o) →
      PM.mem ((itemLegs o).map ltr) R → PM.mem ((itemLegs n).map ltr) (insertCupsAt cups (itemLegs n) R)
  | [], o, n, R, h, _, _, hR => by
      rw [CupsIn.eq_of_nil h]
      exact hR
  | (yf, ys) :: c, o, n, R, h, hw, hf, hR => by
      obtain ⟨A, o', B, e₁, e₂, h'⟩ := CupsIn.split_first h
      have h₁ : CupsIn o (A ++ B) c := by rw [e₁]; exact (CupsIn.refl A).append h'
      obtain ⟨Y, hY, hYs⟩ := hw (yf, ys) List.mem_cons_self
      have hlen : ys.length = yf.length := by
        have a := congrArg List.length hY
        have b := congrArg List.length hYs
        simp only [List.length_map] at a b
        rw [b, a]
      have hA : ∀ y, yf.head? = some y → y ∉ itemLegs A := fun y hy hyA =>
        hf (yf, ys) List.mem_cons_self y hy (by rw [e₁, itemLegs_append]; exact List.mem_append_left _ hyA)
      have ih := mem_insertCupsAt PM c h₁ (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        (fun p hp => hf p (List.mem_cons_of_mem _ hp)) hR
      rw [e₂]
      simp only [insertCupsAt]
      rw [legs_remove_block A B hlen hA]
      exact mem_insertCup PM hY hYs A B hA ih

/-- **The value of a map with cups inserted**: the old map on the old legs, times the indicator joining the two sides of
each block. -/
theorem insertCupsAt_apply : ∀ (cups : List (List ℕ × List ℕ)) {o n : List Item} {R : List ℕ → ℂ},
    CupsIn o n cups → (∀ p ∈ cups, p.2.length = p.1.length) →
    (∀ p ∈ cups, ∀ y, p.1.head? = some y → y ∉ itemLegs o) → ∀ ℓ : ℕ → ℕ,
      insertCupsAt cups (itemLegs n) R ((itemLegs n).map ℓ) =
        R ((itemLegs o).map ℓ) * (cups.map fun p => joinVal p.1 p.2 ℓ).prod
  | [], o, n, R, h, _, _, ℓ => by
      rw [CupsIn.eq_of_nil h]
      simp [insertCupsAt]
  | (yf, ys) :: c, o, n, R, h, hl, hf, ℓ => by
      obtain ⟨A, o', B, e₁, e₂, h'⟩ := CupsIn.split_first h
      have h₁ : CupsIn o (A ++ B) c := by rw [e₁]; exact (CupsIn.refl A).append h'
      have hlen : ys.length = yf.length := hl (yf, ys) List.mem_cons_self
      have hA : ∀ y, yf.head? = some y → y ∉ itemLegs A := fun y hy hyA =>
        hf (yf, ys) List.mem_cons_self y hy (by rw [e₁, itemLegs_append]; exact List.mem_append_left _ hyA)
      have ih := insertCupsAt_apply c (R := R) h₁ (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        (fun p hp => hf p (List.mem_cons_of_mem _ hp)) ℓ
      rw [e₂]
      simp only [insertCupsAt]
      rw [legs_remove_block A B hlen hA, insertCup_value yf ys hlen.symm A B _ hA ℓ, ih, List.map_cons,
        List.prod_cons]
      ring

/-- **Cups inserted into an outer content split at the second mark** keep a split at the second mark into two plane
maps. -/
theorem split_insertCupsAt {dim : ℕ → ℕ} (PM : PlaneMaps dim ℂ) {ltr : ℕ → Letter} :
    ∀ (cups : List (List ℕ × List ℕ)) {o n : List Item} {R g₁ g₂ : List ℕ → ℂ} {k : ℕ}, CupsIn o n cups →
      (∀ p ∈ cups, ∃ Y : Word, p.1.map ltr = Y ∧ p.2.map ltr = Y.map flipLetter) →
      (∀ p ∈ cups, ∀ y, p.1.head? = some y → y ∉ itemLegs o) →
      k = (itemLegs (o.takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length →
      PM.mem (((itemLegs o).take k).map ltr) g₁ → PM.mem (((itemLegs o).drop k).map ltr) g₂ →
      (∀ l, R l = g₁ (l.take k) * g₂ (l.drop k)) →
      ∃ (k' : ℕ) (g₁' g₂' : List ℕ → ℂ),
        k' = (itemLegs (n.takeWhile fun x => decide (x ≠ Sum.inr markTwo))).length ∧
        PM.mem (((itemLegs n).take k').map ltr) g₁' ∧ PM.mem (((itemLegs n).drop k').map ltr) g₂' ∧
        ∀ l, insertCupsAt cups (itemLegs n) R l = g₁' (l.take k') * g₂' (l.drop k')
  | [], o, n, R, g₁, g₂, k, h, _, _, hk, h₁, h₂, hR => by
      rw [CupsIn.eq_of_nil h]
      exact ⟨k, g₁, g₂, hk, h₁, h₂, hR⟩
  | (yf, ys) :: c, o, n, R, g₁, g₂, k, h, hw, hf, hk, h₁, h₂, hR => by
      obtain ⟨A, o', B, e₁, e₂, h'⟩ := CupsIn.split_first h
      have hc : CupsIn o (A ++ B) c := by rw [e₁]; exact (CupsIn.refl A).append h'
      obtain ⟨Y, hY, hYs⟩ := hw (yf, ys) List.mem_cons_self
      have hlen : ys.length = yf.length := by
        have a := congrArg List.length hY
        have b := congrArg List.length hYs
        simp only [List.length_map] at a b
        rw [b, a]
      have hA : ∀ y, yf.head? = some y → y ∉ itemLegs A := fun y hy hyA =>
        hf (yf, ys) List.mem_cons_self y hy (by rw [e₁, itemLegs_append]; exact List.mem_append_left _ hyA)
      obtain ⟨k₁, g₁₁, g₂₁, hk₁, h₁₁, h₂₁, hR₁⟩ := split_insertCupsAt PM c hc
        (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (fun p hp => hf p (List.mem_cons_of_mem _ hp)) hk h₁ h₂ hR
      rw [e₂]
      simp only [insertCupsAt]
      rw [legs_remove_block A B hlen hA]
      exact split_insertCup PM hY hYs A B hA hk₁ h₁₁ h₂₁ hR₁

/-! ### The corners of a vertex alternate -/

section Alternate

variable {D : Type}

/-- **The darts of a vertex after its root**: a white corner, then pairs of a black and a white corner. -/
def AltDarts (black : D → Bool) : List D → Prop
  | [] => False
  | [w] => black w = false
  | w :: b :: rest => black w = false ∧ black b = true ∧ AltDarts black rest

/-- **Successive entries of a list following a map.** -/
def StepChain (f : D → D) : List D → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => f a = b ∧ StepChain f (b :: rest)

/-- A list each of whose entries is sent by `f` to the next is a step chain. -/
theorem stepChain_of_step {f : D → D} : ∀ (M : List D), (∀ (i : ℕ) (h : i + 1 < M.length), f M[i] = M[i + 1]) →
    StepChain f M
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨h 0 (by simp),
      stepChain_of_step (b :: rest) fun i hi => h (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)⟩

/-- **Alternating colours along a chain**: from a black corner, a chain whose map flips the colour and whose last entry
is white reads a white corner, then pairs of a black and a white corner. -/
theorem altDarts_of_chain {black : D → Bool} {f : D → D} (hf : ∀ x, black (f x) = !black x) :
    ∀ (x : D) (l : List D), black x = true → StepChain f (x :: l) →
      (∀ h : l ≠ [], black (l.getLast h) = false) → l ≠ [] → AltDarts black l
  | _, [], _, _, _, hne => absurd rfl hne
  | x, [y], hx, hc, _, _ => by
      have e : f x = y := hc.1
      show black y = false
      rw [← e, hf, hx]; rfl
  | x, y :: z :: rest, hx, hc, hlast, _ => by
      obtain ⟨e₁, hc'⟩ := hc
      obtain ⟨e₂, hc''⟩ := hc'
      have hy : black y = false := by rw [← e₁, hf, hx]; rfl
      have hz : black z = true := by rw [← e₂, hf, hy]; rfl
      refine ⟨hy, hz, ?_⟩
      cases rest with
      | nil =>
          have := hlast (by simp)
          simp only [List.getLast_cons_cons, List.getLast_singleton] at this
          rw [hz] at this
          exact absurd this (by decide)
      | cons u rest' =>
          refine altDarts_of_chain hf z (u :: rest') hz ⟨hc''.1, hc''.2⟩ (fun h => ?_) (by simp)
          have := hlast (by simp)
          simpa only [List.getLast_cons_cons, List.getLast_cons h] using this

/-- **Blocks inserted into the contour of a vertex go into its white corners**: the contour read corner by corner, the
black corners single leaves, the new contour is read corner by corner with the black corners kept. -/
theorem CupsIn.distrib_darts [DecidableEq D] {black : D → Bool} {ci : D → List Item} {cn : D → ℕ}
    (hb : ∀ x, black x = true → ci x = [Sum.inr (cn x)]) :
    ∀ (ds : List D), ds.Nodup → AltDarts black ds → ∀ {n : List Item} {c : List (List ℕ × List ℕ)},
      CupsIn (ds.map ci).flatten n c →
      ∃ (ci' : D → List Item) (cx : D → List (List ℕ × List ℕ)),
        n = (ds.map ci').flatten ∧ c = (ds.map cx).flatten ∧ (∀ x ∈ ds, CupsIn (ci x) (ci' x) (cx x)) ∧
        ∀ x, (x ∉ ds ∨ black x = true) → ci' x = ci x ∧ cx x = []
  | [], _, h, _, _, _ => absurd h id
  | [w], _, hw, n, c, h => by
      have hw' : black w = false := hw
      refine ⟨Function.update ci w n, Function.update (fun _ => []) w c, by simp, by simp, ?_, ?_⟩
      · intro x hx
        rw [List.mem_singleton.mp hx]
        simpa using h
      · intro x hx
        have ne : x ≠ w := by
          rintro rfl
          rcases hx with h' | h'
          · exact h' List.mem_cons_self
          · rw [hw'] at h'; cases h'
        simp [Function.update_of_ne ne]
  | w :: b :: rest, hnd, hw, n, c, h => by
      obtain ⟨hwW, hbB, hrest⟩ := hw
      obtain ⟨wNot, hnd₁⟩ := List.nodup_cons.mp hnd
      obtain ⟨bNot, hnd₂⟩ := List.nodup_cons.mp hnd₁
      have h' : CupsIn (ci w ++ Sum.inr (cn b) :: (rest.map ci).flatten) n c := by
        simpa [hb b hbB] using h
      obtain ⟨S', T', c₁, c₂, e, ec, h₁, h₂⟩ := CupsIn.split_at_item h'
      obtain ⟨ci'', cx'', e', ec', hmem, hoff⟩ := CupsIn.distrib_darts hb rest hnd₂ hrest h₂
      have wRest : ∀ x ∈ rest, x ≠ w := fun x hx e => wNot (e ▸ List.mem_cons_of_mem _ hx)
      have bw : b ≠ w := fun e => wNot (e ▸ List.mem_cons_self)
      have ciRest : rest.map (Function.update ci'' w S') = rest.map ci'' :=
        List.map_congr_left fun x hx => Function.update_of_ne (wRest x hx) _ _
      have cxRest : rest.map (Function.update cx'' w c₁) = rest.map cx'' :=
        List.map_congr_left fun x hx => Function.update_of_ne (wRest x hx) _ _
      obtain ⟨cib, cxb⟩ := hoff b (Or.inl bNot)
      refine ⟨Function.update ci'' w S', Function.update cx'' w c₁, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, Function.update_self, Function.update_of_ne bw, cib,
          hb b hbB, ciRest, ← e', e]
        rfl
      · simp only [List.map_cons, List.flatten_cons, Function.update_self, Function.update_of_ne bw, cxb,
          cxRest, ← ec', ec, List.nil_append]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa only [Function.update_self] using h₁
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [Function.update_of_ne bw, Function.update_of_ne bw, cib, cxb]
          exact CupsIn.refl _
        · rw [Function.update_of_ne (wRest x hx), Function.update_of_ne (wRest x hx)]
          exact hmem x hx
      · intro x hx
        have ne : x ≠ w := by
          rintro rfl
          rcases hx with h'' | h''
          · exact h'' List.mem_cons_self
          · rw [hwW] at h''; cases h''
        rw [Function.update_of_ne ne, Function.update_of_ne ne]
        refine hoff x ?_
        rcases hx with h'' | h''
        · exact Or.inl fun hr => h'' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
        · exact Or.inr h''

end Alternate

/-! ### Readings with cup blocks inserted -/

section Readings

variable {D : Type}

/-- The cups of a run of entries, read against the walk. -/
def chainCups (cupsOf : D → D → List (List ℕ × List ℕ)) : D → List D → List (List ℕ × List ℕ)
  | _, [] => []
  | p, w :: ws => chainCups cupsOf w ws ++ cupsOf w p

/-- The cups of the reading of a white face. -/
def readingCups (cupsOf : D → D → List (List ℕ × List ℕ)) (L : List D) : List (List ℕ × List ℕ) :=
  match L.getLast? with
  | none => []
  | some g => chainCups cupsOf g L

/-- **An entry with cups inserted in its fringes and in its corner.** -/
theorem Deco.entry_cupsIn {dc dc' : Deco D} (hr : dc'.right = dc.right) {w w' : D}
    {cf cs : List (List ℕ × List ℕ)}
    (hF : CupsIn ((dc.fringeLegs (dc.right w)).map Sum.inl) ((dc'.fringeLegs (dc.right w)).map Sum.inl) cf)
    (hS : CupsIn (dc.seg (dc.right w')) (dc'.seg (dc.right w')) cs) :
    CupsIn (dc.entry w w') (dc'.entry w w') (cf ++ cs) := by
  simp only [Deco.entry, hr]
  exact hF.append hS

/-- **A run of entries with cups inserted.** -/
theorem Deco.chain_cupsIn {dc dc' : Deco D} (cupsOf : D → D → List (List ℕ × List ℕ)) :
    ∀ (p : D) (L : List D),
      (∀ pr ∈ pairsOf p L, CupsIn (dc.entry pr.1 pr.2) (dc'.entry pr.1 pr.2) (cupsOf pr.1 pr.2)) →
      CupsIn (dc.chain p L) (dc'.chain p L) (chainCups cupsOf p L)
  | p, [], _ => CupsIn.nil
  | p, w :: ws, h => by
      simp only [Deco.chain_cons, chainCups]
      exact (Deco.chain_cupsIn cupsOf w ws fun pr hpr => h pr (by simp [pairsOf, hpr])).append
        (h (w, p) (by simp [pairsOf]))

/-- **The reading of a white face with cups inserted in its entries.** -/
theorem Deco.reading_cupsIn {dc dc' : Deco D} (cupsOf : D → D → List (List ℕ × List ℕ)) (L : List D)
    (h : ∀ g, L.getLast? = some g →
      ∀ pr ∈ pairsOf g L, CupsIn (dc.entry pr.1 pr.2) (dc'.entry pr.1 pr.2) (cupsOf pr.1 pr.2)) :
    CupsIn (dc.reading L) (dc'.reading L) (readingCups cupsOf L) := by
  unfold Deco.reading readingCups
  cases hg : L.getLast? with
  | none => exact CupsIn.nil
  | some g => exact Deco.chain_cupsIn cupsOf g L (h g hg)

end Readings

end SymPlGH.Decision.Even.Open
