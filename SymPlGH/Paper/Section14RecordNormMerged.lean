module

public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# The normal form of a tree of a record keeps its structure against the state (proof of Lemma 14.23, `Trees`)

A tree of a record has the structure of the cleaned tree of the state (`CTree.Merged`): a crossing is a stack of
strips, an equality tensor a COPY vertex with nonempty COPY children possibly spliced in. The normal form of the
record tree has the structure of the state tree with its strips on legs that end nowhere removed and cleaned
(`CTree.clearDead`, then `CTree.clean`), `RTree.norm_merged`: a merge is one longer stack, an absorption keeps the
tree of the diagram, a removed crossing is the removed strips, and a spliced or dropped equality tensor is a splice
or a dropped COPY child.

The tools: the children of a COPY vertex with its COPY children spliced in, all the way down (`CForest.flat`);
inversion of `Merged`; `Merged` on spliced children (`CForest.MergedF.flat`, `CForest.mergedF_of_flat`); and the
flat children of a cleaned forest (`CForest.flat_clearDead_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Trees of the state: live trees, dead strips, spliced children -/

mutual
/-- **A tree with a leaf or a decoder.** -/
def CTree.live : CTree → Bool
  | .copy cs => CForest.live cs
  | .strip _ _ _ c => CTree.live c
  | .decoder _ _ => true
  | .leaf _ => true

/-- A forest with a leaf or a decoder. -/
def CForest.live : CForest → Bool
  | .nil => false
  | .cons t rest => CTree.live t || CForest.live rest
end

mutual
/-- **The strips on legs that end nowhere removed**: a strip over a tree without leaves and decoders becomes an empty
COPY vertex. -/
def CTree.clearDead : CTree → CTree
  | .copy cs => .copy (CForest.clearDead cs)
  | .strip W a b c => if CTree.live c then .strip W a b (CTree.clearDead c) else .copy .nil
  | .decoder d a => .decoder d a
  | .leaf k => .leaf k

/-- The strips on legs that end nowhere removed from a forest. -/
def CForest.clearDead : CForest → CForest
  | .nil => .nil
  | .cons t rest => .cons (CTree.clearDead t) (CForest.clearDead rest)
end

mutual
/-- **The children that a tree gives to a COPY vertex** with every COPY child spliced in: those of a COPY vertex, or
the tree itself. -/
def CTree.flatT : CTree → List CTree
  | .copy cs => CForest.flat cs
  | .strip W a b c => [.strip W a b c]
  | .decoder d a => [.decoder d a]
  | .leaf k => [.leaf k]

/-- **The children of a COPY vertex with every COPY child spliced in.** -/
def CForest.flat : CForest → List CTree
  | .nil => []
  | .cons t rest => CTree.flatT t ++ CForest.flat rest
end

mutual
/-- **Every strip of a tree has a letter** (a cleaned tree has no strip through the empty word with no legs). -/
def CTree.StripsFull : CTree → Prop
  | .copy cs => CForest.StripsFull cs
  | .strip W a b c => ¬ (W = [] ∧ a = [] ∧ b = []) ∧ CTree.StripsFull c
  | .decoder _ _ => True
  | .leaf _ => True

/-- Every strip of a forest has a letter. -/
def CForest.StripsFull : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.StripsFull t ∧ CForest.StripsFull rest
end

/-- A COPY vertex. -/
def CTree.IsCopy : CTree → Prop
  | .copy _ => True
  | _ => False

mutual
/-- Every COPY child, all the way down through COPY children, has at least two children. -/
def CForest.NoEmpty : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.NoEmptyT t ∧ CForest.NoEmpty rest

/-- A tree that is not a COPY vertex, or a COPY vertex with at least two children, each of them so. -/
def CTree.NoEmptyT : CTree → Prop
  | .copy inner => 2 ≤ inner.toList.length ∧ CForest.NoEmpty inner
  | _ => True
end

/-- The tree of a record of an equality tensor with the given further legs, as a tree of the diagram. -/
def CTree.rcollapse : List CTree → CTree
  | [] => .copy .nil
  | [x] => x
  | x :: y :: xs => .copy (CForest.ofList (x :: y :: xs))

/-! ## Facts on stacks and forests -/

theorem forestApp_nil_norm : ∀ cs : CForest, forestApp cs .nil = cs
  | .nil => rfl
  | .cons t rest => by simp only [forestApp, forestApp_nil_norm rest]

theorem forestApp_assoc : ∀ a b c : CForest, forestApp (forestApp a b) c = forestApp a (forestApp b c)
  | .nil, _, _ => rfl
  | .cons t rest, b, c => by simp only [forestApp, forestApp_assoc rest b c]

theorem CForest.flat_forestApp : ∀ a b : CForest, CForest.flat (forestApp a b) = CForest.flat a ++ CForest.flat b
  | .nil, _ => rfl
  | .cons t rest, b => by simp only [forestApp, CForest.flat, CForest.flat_forestApp rest b, List.append_assoc]

theorem CForest.ofList_append : ∀ X Y : List CTree,
    CForest.ofList (X ++ Y) = forestApp (CForest.ofList X) (CForest.ofList Y)
  | [], _ => rfl
  | x :: X, Y => by simp only [List.cons_append, CForest.ofList, forestApp, CForest.ofList_append X Y]

theorem stackOn_append' : ∀ ps qs : StripStack, ∀ C : CTree, stackOn (ps ++ qs) C = stackOn ps (stackOn qs C)
  | [], _, _ => rfl
  | (W, a, b) :: ps, qs, C => by simp only [List.cons_append, stackOn, stackOn_append' ps qs C]

theorem stackWord_append_norm : ∀ ps qs : StripStack, stackWord (ps ++ qs) = stackWord qs ++ stackWord ps
  | [], qs => by simp [stackWord]
  | (W, a, b) :: ps, qs => by simp only [List.cons_append, stackWord, stackWord_append_norm ps qs, List.append_assoc]

theorem stackA_append' : ∀ ps qs : StripStack, stackA (ps ++ qs) = stackA ps ++ stackA qs
  | [], qs => by simp [stackA]
  | (W, a, b) :: ps, qs => by simp only [List.cons_append, stackA, stackA_append' ps qs, List.append_assoc]

theorem stackB_append' : ∀ ps qs : StripStack, stackB (ps ++ qs) = stackB qs ++ stackB ps
  | [], qs => by simp [stackB]
  | (W, a, b) :: ps, qs => by simp only [List.cons_append, stackB, stackB_append' ps qs, List.append_assoc]

theorem stackOn_strip_of_ne : ∀ (ps : StripStack) (C : CTree), ps ≠ [] →
    ∃ W a b c, stackOn ps C = .strip W a b c
  | [], _, h => absurd rfl h
  | (W, a, b) :: ps, C, _ => ⟨W, a, b, stackOn ps C, rfl⟩

theorem live_stackOn : ∀ (ps : StripStack) (C : CTree), CTree.live (stackOn ps C) = CTree.live C
  | [], _ => rfl
  | (W, a, b) :: ps, C => by simp only [stackOn, CTree.live, live_stackOn ps C]

theorem stripsFull_stackOn : ∀ (ps : StripStack) (C : CTree), CTree.StripsFull (stackOn ps C) →
    CTree.StripsFull C
  | [], _, h => h
  | (W, a, b) :: ps, C, h => stripsFull_stackOn ps C h.2

theorem clearDead_clean_stackOn : ∀ (ps : StripStack) (C : CTree), CTree.live C = true →
    CTree.StripsFull (stackOn ps C) →
    (CTree.clearDead (stackOn ps C)).clean = stackOn ps (CTree.clearDead C).clean
  | [], _, _, _ => rfl
  | (W, a, b) :: ps, C, h, hf => by
    simp only [stackOn, CTree.clearDead, live_stackOn, h, if_true]
    rw [CTree.clean_strip _ hf.1, clearDead_clean_stackOn ps C h hf.2]

theorem clearDead_clean_stackOn_dead : ∀ (ps : StripStack) (C : CTree), ps ≠ [] → CTree.live C = false →
    (CTree.clearDead (stackOn ps C)).clean = .copy .nil
  | [], _, h, _ => absurd rfl h
  | (W, a, b) :: ps, C, _, h => by
    simp only [stackOn, CTree.clearDead, live_stackOn, h, Bool.false_eq_true, if_false]
    rfl

theorem live_forestApp : ∀ a b : CForest, CForest.live (forestApp a b) = (CForest.live a || CForest.live b)
  | .nil, _ => by simp [forestApp, CForest.live]
  | .cons t rest, b => by simp only [forestApp, CForest.live, live_forestApp rest b, Bool.or_assoc]

/-! ## Inversion of `Merged` -/

theorem merged_leaf_inv_norm {k : ℕ} {T : CTree} (h : CTree.Merged (.leaf k) T) : T = .leaf k := by
  generalize hx : CTree.leaf k = x at h
  cases h with
  | leaf k' => cases hx; rfl
  | decoder => cases hx
  | strip ps c C hne _ _ =>
    obtain ⟨W, a, b, c', e⟩ := stackOn_strip_of_ne ps c hne
    cases ps with
    | nil => exact absurd rfl hne
    | cons x ps => obtain ⟨W, a, b⟩ := x; cases hx
  | copy => cases hx

theorem merged_decoder_inv {d : ℕ} {a : List ℕ} {T : CTree} (h : CTree.Merged (.decoder d a) T) :
    T = .decoder d a := by
  generalize hx : CTree.decoder d a = x at h
  cases h with
  | leaf => cases hx
  | decoder => cases hx; rfl
  | strip ps c C hne _ _ =>
    cases ps with
    | nil => exact absurd rfl hne
    | cons x ps => obtain ⟨W, a, b⟩ := x; cases hx
  | copy => cases hx

theorem merged_strip_inv_norm {W : Word} {a b : List ℕ} {c T : CTree} (h : CTree.Merged (.strip W a b c) T) :
    ∃ ps C, ps ≠ [] ∧ SidesOK ps ∧ W = stackWord ps ∧ a = stackA ps ∧ b = stackB ps ∧ CTree.Merged c C ∧
      T = stackOn ps C := by
  generalize hx : CTree.strip W a b c = x at h
  cases h with
  | leaf => cases hx
  | decoder => cases hx
  | strip ps c' C hne hs hm =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := CTree.strip.inj hx
    exact ⟨ps, C, hne, hs, rfl, rfl, rfl, hm, rfl⟩
  | copy => cases hx

theorem merged_copy_inv_norm {cs : CForest} {T : CTree} (h : CTree.Merged (.copy cs) T) :
    ∃ CS, T = .copy CS ∧ CForest.MergedF cs CS := by
  generalize hx : CTree.copy cs = x at h
  cases h with
  | leaf => cases hx
  | decoder => cases hx
  | strip ps c C hne _ _ =>
    cases ps with
    | nil => exact absurd rfl hne
    | cons x ps => obtain ⟨W, a, b⟩ := x; cases hx
  | copy cs' CS hF => cases hx; exact ⟨CS, rfl, hF⟩

/-! ## Live trees -/

mutual
theorem CTree.Merged.live_eq : ∀ {x T : CTree}, CTree.Merged x T → CTree.live x = CTree.live T
  | _, _, .leaf _ => rfl
  | _, _, .decoder _ _ => rfl
  | _, _, .strip ps c C hne _ hm => by
    obtain ⟨W, a, b, c', e⟩ := stackOn_strip_of_ne ps C hne
    cases ps with
    | nil => exact absurd rfl hne
    | cons x ps =>
      obtain ⟨W, a, b⟩ := x
      simp only [stackWord, stackA, stackB, stackOn, CTree.live, live_stackOn]
      exact CTree.Merged.live_eq hm
  | _, _, .copy _ _ hF => by simp only [CTree.live]; exact CForest.MergedF.live_eq hF

theorem CForest.MergedF.live_eq : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.live cs = CForest.live CS
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ hm hr => by
    simp only [CForest.live, CTree.Merged.live_eq hm, CForest.MergedF.live_eq hr]
  | _, _, .splice _ inner rest _ hr => by
    rw [CForest.MergedF.live_eq hr, live_forestApp]
    simp [CForest.live, CTree.live]
end

theorem readoutC_live (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), CTree.live (readoutC nm key k Xs start len) = true
  | [], _, _ => rfl
  | X :: Xs, start, len => by simp only [readoutC, CTree.live, readoutC_live nm key k Xs]

mutual
theorem RTree.live_toCTree (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, CTree.live (t.toCTree ws nm) = decide (t.leaves ≠ 0)
  | .equality cs => by rw [RTree.toCTree, CTree.live, RForest.live_toCForest ws nm cs]; rfl
  | .crossing _ _ _ c => by rw [RTree.toCTree, CTree.live, RTree.live_toCTree ws nm c]; rfl
  | .readout _ _ _ _ => by simp [RTree.toCTree, readoutC_live, RTree.leaves]
  | .corner _ => by simp [RTree.toCTree, CTree.live, RTree.leaves]

theorem RForest.live_toCForest (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, CForest.live (cs.toCForest ws nm) = decide (cs.leaves ≠ 0)
  | .nil => by simp [RForest.toCForest, CForest.live, RForest.leaves]
  | .cons t rest => by
    simp only [RForest.toCForest, CForest.live, RForest.leaves, RTree.live_toCTree ws nm t,
      RForest.live_toCForest ws nm rest]
    by_cases h₁ : t.leaves = 0 <;> by_cases h₂ : rest.leaves = 0 <;> simp [h₁, h₂] <;> omega
end

/-! ## `Merged` on spliced children -/

mutual
theorem CTree.Merged.flatT : ∀ {x T : CTree}, CTree.Merged x T → List.Forall₂ CTree.Merged (CTree.flatT x) (CTree.flatT T)
  | _, _, .leaf k => .cons (.leaf k) .nil
  | _, _, .decoder d a => .cons (.decoder d a) .nil
  | _, _, .strip ps c C hne hs hm => by
    obtain ⟨W, a, b, c', e⟩ := stackOn_strip_of_ne ps C hne
    rw [e]
    simp only [CTree.flatT]
    rw [← e]
    exact .cons (.strip ps c C hne hs hm) .nil
  | _, _, .copy _ _ hF => by simp only [CTree.flatT]; exact CForest.MergedF.flat hF

theorem CForest.MergedF.flat : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    List.Forall₂ CTree.Merged (CForest.flat cs) (CForest.flat CS)
  | _, _, .nil => .nil
  | _, _, .cons _ _ _ _ hm hr => by
    simp only [CForest.flat]
    exact List.rel_append (CTree.Merged.flatT hm) (CForest.MergedF.flat hr)
  | _, _, .splice _ inner rest _ hr => by
    have := CForest.MergedF.flat hr
    rw [CForest.flat_forestApp] at this
    simpa [CForest.flat, CTree.flatT] using this
end

theorem CTree.flatT_of_not_copy {x : CTree} (h : ¬ CTree.IsCopy x) : CTree.flatT x = [x] := by
  cases x with
  | copy cs => exact absurd trivial h
  | _ => rfl

theorem CTree.not_copy_of_merged {x T : CTree} (hm : CTree.Merged x T) (h : ¬ CTree.IsCopy x) :
    ¬ CTree.IsCopy T := by
  cases x with
  | copy cs => exact absurd trivial h
  | leaf k => rw [merged_leaf_inv_norm hm]; exact id
  | decoder d a => rw [merged_decoder_inv hm]; exact id
  | strip W a b c =>
    obtain ⟨ps, C, hne, -, -, -, -, -, rfl⟩ := merged_strip_inv_norm hm
    obtain ⟨W', a', b', c', e⟩ := stackOn_strip_of_ne ps C hne
    rw [e]; exact id

theorem forall₂_split {α β : Type} {R : α → β → Prop} :
    ∀ (l₁ l₂ : List α) {A : List β}, List.Forall₂ R (l₁ ++ l₂) A →
      ∃ A₁ A₂, A = A₁ ++ A₂ ∧ List.Forall₂ R l₁ A₁ ∧ List.Forall₂ R l₂ A₂
  | [], _, A, h => ⟨[], A, rfl, .nil, h⟩
  | a :: l₁, l₂, _, .cons hab h => by
    obtain ⟨A₁, A₂, rfl, h₁, h₂⟩ := forall₂_split l₁ l₂ h
    exact ⟨_ :: A₁, A₂, rfl, .cons hab h₁, h₂⟩

theorem forall₂_split_right {α β : Type} {R : α → β → Prop} :
    ∀ (A B : List β) {L : List α}, List.Forall₂ R L (A ++ B) →
      ∃ L₁ L₂, L = L₁ ++ L₂ ∧ List.Forall₂ R L₁ A ∧ List.Forall₂ R L₂ B
  | [], _, L, h => ⟨[], L, rfl, .nil, h⟩
  | b :: A, B, _, .cons hab h => by
    obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := forall₂_split_right A B h
    exact ⟨_ :: L₁, L₂, rfl, .cons hab h₁, h₂⟩

theorem forall₂_singleton_right {α β : Type} {R : α → β → Prop} {l : List α} {b : β}
    (h : List.Forall₂ R l [b]) : ∃ a, l = [a] ∧ R a b := by
  cases h with
  | cons hab h' => cases h'; exact ⟨_, rfl, hab⟩

theorem mergedF_cons_single {T : CTree} {L₁ L₂ : List CTree} {H : CForest} (hT : ¬ CTree.IsCopy T)
    (h₁ : List.Forall₂ CTree.Merged L₁ (CTree.flatT T)) (h₂ : CForest.MergedF (CForest.ofList L₂) H) :
    CForest.MergedF (CForest.ofList (L₁ ++ L₂)) (.cons T H) := by
  rw [CTree.flatT_of_not_copy hT] at h₁
  obtain ⟨x, rfl, hx⟩ := forall₂_singleton_right h₁
  exact .cons _ _ _ _ hx h₂

mutual
theorem CTree.mergedF_of_flat : ∀ (T : CTree) (L₁ L₂ : List CTree) (H : CForest), CTree.NoEmptyT T →
    List.Forall₂ CTree.Merged L₁ (CTree.flatT T) → (∀ x ∈ L₁, ¬ CTree.IsCopy x) →
    CForest.MergedF (CForest.ofList L₂) H → CForest.MergedF (CForest.ofList (L₁ ++ L₂)) (.cons T H)
  | .copy inner, L₁, L₂, H, hT, h₁, hc, h₂ => by
    have hne : inner ≠ .nil := fun e => by subst e; exact absurd hT.1 (by simp [CForest.toList])
    refine .splice _ inner H hne ?_
    exact CForest.mergedF_of_flat inner L₁ L₂ H hT.2 h₁ hc h₂
  | .strip W a b c, L₁, L₂, H, _, h₁, _, h₂ => mergedF_cons_single (by exact id) h₁ h₂
  | .decoder d a, L₁, L₂, H, _, h₁, _, h₂ => mergedF_cons_single (by exact id) h₁ h₂
  | .leaf k, L₁, L₂, H, _, h₁, _, h₂ => mergedF_cons_single (by exact id) h₁ h₂

theorem CForest.mergedF_of_flat : ∀ (G : CForest) (L₁ L₂ : List CTree) (H : CForest), CForest.NoEmpty G →
    List.Forall₂ CTree.Merged L₁ (CForest.flat G) → (∀ x ∈ L₁, ¬ CTree.IsCopy x) →
    CForest.MergedF (CForest.ofList L₂) H → CForest.MergedF (CForest.ofList (L₁ ++ L₂)) (forestApp G H)
  | .nil, L₁, L₂, H, _, h₁, _, h₂ => by
    obtain rfl := List.forall₂_nil_right_iff.mp h₁
    exact h₂
  | .cons T rest, L₁, L₂, H, hG, h₁, hc, h₂ => by
    simp only [CForest.flat] at h₁
    obtain ⟨La, Lb, rfl, ha, hb⟩ := forall₂_split_right (CTree.flatT T) (CForest.flat rest) h₁
    have hr := CForest.mergedF_of_flat rest Lb L₂ H hG.2 hb (fun x hx => hc x (List.mem_append_right _ hx)) h₂
    have := CTree.mergedF_of_flat T La (Lb ++ L₂) (forestApp rest H) hG.1 ha
      (fun x hx => hc x (List.mem_append_left _ hx)) hr
    simpa [forestApp, List.append_assoc] using this
end

/-! ## Cleaned forests -/

theorem CTree.flatT_collapse (F : CForest) : CTree.flatT (CForest.collapse F) = CForest.flat F := by
  unfold CForest.collapse
  split
  · simp [CForest.flat]
  · rfl

theorem CTree.clean_copy_nil : (CTree.copy .nil).clean = .copy .nil := rfl

mutual
theorem CTree.flatT_clearDead_clean : ∀ T : CTree, CTree.StripsFull T → CTree.flatT (CTree.clearDead T).clean =
    ((CTree.flatT T).filter CTree.live).map fun U => (CTree.clearDead U).clean
  | .copy cs, hf => by
    simp only [CTree.clearDead, CTree.clean_copy, CTree.flatT_collapse, CTree.flatT]
    exact CForest.flat_clearDead_clean cs hf
  | .strip W a b c, hf => by
    by_cases h : CTree.live c = true
    · simp only [CTree.clearDead, h, if_true]
      rw [CTree.clean_strip _ hf.1]
      simp [CTree.clearDead, h, CTree.clean_strip _ hf.1, CTree.flatT, CTree.live]
    · simp only [Bool.not_eq_true] at h
      simp [CTree.clearDead, h, CTree.clean_copy_nil, CTree.flatT, CForest.flat, CTree.live]
  | .decoder d a, _ => by simp [CTree.clearDead, CTree.flatT, CTree.live]; rfl
  | .leaf k, _ => by simp [CTree.clearDead, CTree.flatT, CTree.live]; rfl

theorem CForest.flat_clearDead_clean : ∀ cs : CForest, CForest.StripsFull cs →
    CForest.flat (CForest.clearDead cs).clean =
    ((CForest.flat cs).filter CTree.live).map fun U => (CTree.clearDead U).clean
  | .nil, _ => rfl
  | .cons t rest, hf => by
    simp only [CForest.clearDead, CForest.clean, CForest.flat, List.filter_append, List.map_append]
    split_ifs with h
    · rw [← CTree.flatT_clearDead_clean t hf.1, CTree.eq_of_isEmptyCopy h, CForest.flat_clearDead_clean rest hf.2]
      rfl
    · simp only [CForest.flat, CTree.flatT_clearDead_clean t hf.1, CForest.flat_clearDead_clean rest hf.2]
end

mutual
theorem CTree.stripsFull_flatT : ∀ T : CTree, CTree.StripsFull T → ∀ U ∈ CTree.flatT T, CTree.StripsFull U
  | .copy cs, hf => CForest.stripsFull_flat cs hf
  | .strip W a b c, hf => by simp only [CTree.flatT, List.mem_singleton]; rintro U rfl; exact hf
  | .decoder d a, _ => by simp only [CTree.flatT, List.mem_singleton]; rintro U rfl; trivial
  | .leaf k, _ => by simp only [CTree.flatT, List.mem_singleton]; rintro U rfl; trivial

theorem CForest.stripsFull_flat : ∀ cs : CForest, CForest.StripsFull cs → ∀ U ∈ CForest.flat cs, CTree.StripsFull U
  | .nil, _ => by simp [CForest.flat]
  | .cons t rest, hf => by
    intro U hU
    simp only [CForest.flat, List.mem_append] at hU
    rcases hU with hU | hU
    · exact CTree.stripsFull_flatT t hf.1 U hU
    · exact CForest.stripsFull_flat rest hf.2 U hU
end

theorem CForest.stripsFull_collapse : ∀ F : CForest, CForest.StripsFull F → CTree.StripsFull F.collapse
  | .nil, h => h
  | .cons _ .nil, h => h.1
  | .cons _ (.cons _ _), h => h

mutual
/-- **A cleaned tree has a letter on every strip.** -/
theorem CTree.stripsFull_clean_norm : ∀ T : CTree, CTree.StripsFull T.clean
  | .copy cs => by
    rw [CTree.clean_copy]
    exact CForest.stripsFull_collapse _ (CForest.stripsFull_clean_norm cs)
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil]
      exact CTree.stripsFull_clean_norm c
    · rw [CTree.clean_strip c h]
      exact ⟨h, CTree.stripsFull_clean_norm c⟩
  | .decoder _ _ => trivial
  | .leaf _ => trivial

theorem CForest.stripsFull_clean_norm : ∀ cs : CForest, CForest.StripsFull cs.clean
  | .nil => trivial
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs
    · exact CForest.stripsFull_clean_norm rest
    · exact ⟨CTree.stripsFull_clean_norm t, CForest.stripsFull_clean_norm rest⟩
end

mutual
theorem CTree.noEmpty_clean : ∀ T : CTree, CTree.NoEmptyT T.clean ∨ T.clean = .copy .nil
  | .copy cs => by
    rw [CTree.clean_copy]
    have hF := CForest.noEmpty_clean cs
    generalize cs.clean = F at hF ⊢
    cases F with
    | nil => exact .inr rfl
    | cons y rest =>
      cases rest with
      | nil => exact .inl hF.1
      | cons z rest => exact .inl ⟨by simp [CForest.toList], hF⟩
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil]
      exact CTree.noEmpty_clean c
    · rw [CTree.clean_strip c h]
      exact .inl trivial
  | .decoder _ _ => .inl trivial
  | .leaf _ => .inl trivial

theorem CForest.noEmpty_clean : ∀ cs : CForest, CForest.NoEmpty cs.clean
  | .nil => trivial
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · exact CForest.noEmpty_clean rest
    · refine ⟨?_, CForest.noEmpty_clean rest⟩
      rcases CTree.noEmpty_clean t with h' | h'
      · exact h'
      · rw [h'] at h; exact absurd rfl h
end

mutual
theorem CTree.flatT_length : ∀ T : CTree, CTree.NoEmptyT T →
    1 ≤ (CTree.flatT T).length ∧ (CTree.IsCopy T → 2 ≤ (CTree.flatT T).length)
  | .copy inner, h => by
    obtain ⟨h1, h2⟩ := h
    have := CForest.flat_length inner h2
    simp only [CTree.flatT]
    exact ⟨by omega, fun _ => by omega⟩
  | .strip _ _ _ _, _ => ⟨by simp [CTree.flatT], fun h => absurd h id⟩
  | .decoder _ _, _ => ⟨by simp [CTree.flatT], fun h => absurd h id⟩
  | .leaf _, _ => ⟨by simp [CTree.flatT], fun h => absurd h id⟩

theorem CForest.flat_length : ∀ F : CForest, CForest.NoEmpty F → F.toList.length ≤ (CForest.flat F).length
  | .nil, _ => by simp [CForest.toList, CForest.flat]
  | .cons t rest, h => by
    have h₁ := (CTree.flatT_length t h.1).1
    have h₂ := CForest.flat_length rest h.2
    simp only [CForest.toList, CForest.flat, List.length_cons, List.length_append]
    omega
end

theorem CForest.collapse_cons_cons (y z : CTree) (rest : CForest) :
    CForest.collapse (.cons y (.cons z rest)) = .copy (.cons y (.cons z rest)) := rfl

/-- **The equality tensor of normal further legs** has the structure of the cleaned COPY vertex whose spliced
children they match. -/
theorem merged_rcollapse {G : CForest} (hG : CForest.NoEmpty G) {Lx : List CTree}
    (h : List.Forall₂ CTree.Merged Lx (CForest.flat G)) (hc : ∀ x ∈ Lx, ¬ CTree.IsCopy x) :
    CTree.Merged (CTree.rcollapse Lx) (CForest.collapse G) := by
  have hA : ∀ G', CForest.NoEmpty G' → List.Forall₂ CTree.Merged Lx (CForest.flat G') →
      CForest.MergedF (CForest.ofList Lx) G' := fun G' hG' h' => by
    simpa [forestApp_nil_norm] using CForest.mergedF_of_flat G' Lx [] .nil hG' h' hc .nil
  have hlen := CForest.flat_length G hG
  have hl := h.length_eq
  match Lx, G, h, hG, hlen, hl, hA with
  | [], .nil, _, _, _, _, _ => exact .copy _ _ .nil
  | [], .cons y rest, _, hG, _, hl, _ =>
    have := (CTree.flatT_length y hG.1).1
    simp [CForest.flat] at hl; omega
  | _ :: _, .nil, _, _, _, hl, _ => simp [CForest.flat] at hl
  | [x], .cons y .nil, h, hG, _, hl, _ =>
    have hy : ¬ CTree.IsCopy y := fun hcy => by
      have := (CTree.flatT_length y hG.1).2 hcy
      simp [CForest.flat] at hl; omega
    simp only [CForest.flat, CTree.flatT_of_not_copy hy, List.append_nil] at h
    obtain ⟨w, hw, hxy⟩ := forall₂_singleton_right h
    obtain rfl : x = w := (List.cons.inj hw).1
    exact hxy
  | [x], .cons y (.cons z rest), _, hG, hlen, hl, _ =>
    simp [CForest.toList] at hlen hl; omega
  | x :: x' :: xs, .cons y .nil, h, hG, _, hl, hA =>
    have hy : CTree.IsCopy y := by
      by_contra hy
      simp [CForest.flat, CTree.flatT_of_not_copy hy] at hl
    cases y with
    | copy inner =>
      simp only [CForest.flat, CTree.flatT, List.append_nil] at h
      exact .copy _ _ (hA inner hG.1.2 h)
    | _ => exact absurd hy id
  | x :: x' :: xs, .cons y (.cons z rest), h, hG, _, _, hA =>
    rw [CForest.collapse_cons_cons]
    exact .copy _ _ (hA _ hG h)

/-! ## Readout leaves -/

theorem merged_readoutC_clean (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ) (T : CTree), CTree.Merged (readoutC nm key k Xs start len) T →
      CTree.StripsFull T → (CTree.clearDead T).clean = T
  | [], start, len, T, h, _ => by
    simp only [readoutC] at h
    rw [merged_decoder_inv h]
    rfl
  | X :: Xs, start, len, T, h, hf => by
    simp only [readoutC] at h
    obtain ⟨ps, C, -, -, -, -, -, hm, rfl⟩ := merged_strip_inv_norm h
    have hl : CTree.live C = true := by rw [← hm.live_eq, readoutC_live]
    rw [clearDead_clean_stackOn ps C hl hf, merged_readoutC_clean nm key k Xs _ _ C hm (stripsFull_stackOn ps C hf)]

/-! ## Trees of the record -/

theorem RTree.collapse_toCTree (ws : WordProgram) (nm : Naming) (L : List RTree) :
    (RTree.collapse L).toCTree ws nm = CTree.rcollapse (L.map fun u => u.toCTree ws nm) := by
  match L with
  | [] => rfl
  | [u] => rfl
  | u :: v :: L =>
    simp only [RTree.collapse, RTree.toCTree, List.map_cons, CTree.rcollapse]
    rw [RForest.toCForest_ofTrees]
    rfl

theorem RForest.trees_ofTrees : ∀ L : List RTree, (RForest.ofTrees L).trees = L
  | [] => rfl
  | u :: L => by simp only [RForest.ofTrees, RForest.trees, RForest.trees_ofTrees L]

theorem RTree.spliceOne_collapse {L : List RTree} (h : ∀ u ∈ L, u.NotEquality) :
    (RTree.collapse L).spliceOne = L := by
  match L with
  | [] => rfl
  | [u] =>
    have hu := h u (by simp)
    cases u with
    | equality cs => exact absurd hu id
    | _ => rfl
  | u :: v :: L => simp only [RTree.collapse, RTree.spliceOne, RForest.trees_ofTrees]

theorem RTree.not_copy_toCTree (ws : WordProgram) (nm : Naming) {u : RTree} (h : u.NotEquality) :
    ¬ CTree.IsCopy (u.toCTree ws nm) := by
  cases u with
  | equality cs => exact absurd h id
  | crossing => exact id
  | readout key k p d =>
    simp only [RTree.toCTree]
    cases (peel ws p d).1 with
    | nil => exact id
    | cons X Xs => exact id
  | corner => exact id

theorem RTree.norm_notEquality_of (t : RTree) (s : WordProgram × ℕ) (ht : t.NotEquality) :
    (t.norm s).1 = .equality .nil ∨ (t.norm s).1.NotEquality := by
  cases t with
  | equality cs => exact absurd ht id
  | crossing key p inv c =>
    simp only [RTree.norm]
    generalize (c.norm s).1 = c'
    generalize (c.norm s).2.1 = s'
    cases c' with
    | equality cs =>
      cases cs with
      | nil => exact .inl rfl
      | cons => exact .inr trivial
    | _ => exact .inr trivial
  | readout => exact .inr trivial
  | corner => exact .inr trivial

/-! ## The structure is kept -/

/-- **A crossing over a tree in normal form keeps the structure**: over a stack of strips of the state. -/
theorem RTree.crossOn_merged (key p : ℕ) (inv : Bool) (c' : RTree) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hp : p < s.1.length) (hb : c'.NodesBelow s.1.length) (hk : ∀ κ ∈ c'.keys, κ < s.2) (hf : c'.ReadoutsFit s.1)
    (nm : Naming) (ps : StripStack) (C : CTree) (hne : ps ≠ []) (hs : SidesOK ps)
    (hW : crossWord s.1 p inv = stackWord ps)
    (ha : names nm key nearSide 0 (crossWord s.1 p inv).length = stackA ps)
    (hbb : names nm key farSide 0 (crossWord s.1 p inv).length = stackB ps)
    (hc : c' ≠ .equality .nil) (hm : CTree.Merged (c'.toCTree s.1 nm) C) :
    CTree.Merged ((RTree.crossOn key p inv c' s).1.toCTree (RTree.crossOn key p inv c' s).2.1.1
      (normNaming (RTree.crossOn key p inv c' s).2.2 nm)) (stackOn ps C) := by
  have keep : CTree.Merged ((RTree.crossing key p inv c').toCTree s.1 nm) (stackOn ps C) := by
    simp only [RTree.toCTree]
    rw [ha, hbb, hW]
    exact .strip ps _ C hne hs hm
  cases c' with
  | equality cs =>
    cases cs with
    | nil => exact absurd rfl hc
    | cons t rest => exact keep
  | corner c => exact keep
  | crossing k₂ p₂ inv₂ c₂ =>
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp] at hb hk
    simp only [RTree.crossOn, normNaming_single, NormStep.naming]
    rw [toCTree_merge s.1 hB nm s.2 key k₂ p p₂ inv inv₂ c₂ hp hb.1 hb.2 fun h => by
      have := hk.2 _ h; omega]
    simp only [RTree.toCTree] at hm
    obtain ⟨ps₂, C₂, hne₂, hs₂, hW₂, ha₂, hb₂, hm₂, rfl⟩ := merged_strip_inv_norm hm
    rw [ha, ha₂, hbb, hb₂, hW, hW₂, ← stackWord_append_norm, ← stackA_append', ← stackB_append', ← stackOn_append']
    refine .strip (ps ++ ps₂) _ C₂ (by simp [hne]) (fun x hx => ?_) hm₂
    rcases List.mem_append.mp hx with hx | hx
    · exact hs x hx
    · exact hs₂ x hx
  | readout kr k z d =>
    simp only [RTree.NodesBelow, RTree.ReadoutsFit] at hb hf
    simp only [RTree.crossOn, normNaming_single, NormStep.naming]
    rw [absorb_toCTree s.1 hB nm s.2 key kr k p z d inv hp hb hf]
    exact keep


/-- The part of one further leg that is not an equality tensor. -/
theorem tpart_single (t : RTree) (s : WordProgram × ℕ) (nm : Naming) (ht : t.NotEquality) {A₁ : List CTree}
    {ws : WordProgram}
    (h₁ : List.Forall₂ CTree.Merged (CTree.flatT (t.toCTree ws nm)) A₁)
    (hne : (t.norm s).1 = .equality .nil ∨ (t.norm s).1.NotEquality)
    (hA : ∀ U ∈ A₁, CTree.StripsFull U)
    (ih : ∀ T, CTree.Merged (t.toCTree ws nm) T → CTree.StripsFull T →
      CTree.Merged ((t.norm s).1.toCTree (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm)) (CTree.clearDead T).clean) :
    List.Forall₂ CTree.Merged
      ((t.norm s).1.spliceOne.map fun u => u.toCTree (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm))
      ((A₁.filter CTree.live).map fun U => (CTree.clearDead U).clean) := by
  rw [CTree.flatT_of_not_copy (RTree.not_copy_toCTree ws nm ht)] at h₁
  obtain ⟨T, rfl, hm⟩ : ∃ T, A₁ = [T] ∧ CTree.Merged (t.toCTree ws nm) T := by
    cases h₁ with
    | cons hab h' => cases h'; exact ⟨_, rfl, hab⟩
  by_cases hl : t.leaves = 0
  · have hT : CTree.live T = false := by rw [← hm.live_eq, RTree.live_toCTree]; simp [hl]
    rw [(RTree.norm_eq_nil_iff t s).mpr hl]
    simp [hT, RTree.spliceOne, RForest.trees]
  · have hT : CTree.live T = true := by rw [← hm.live_eq, RTree.live_toCTree]; simp [hl]
    have hn : (t.norm s).1 ≠ .equality .nil := fun e => hl ((RTree.norm_eq_nil_iff t s).mp e)
    have hne' := hne.resolve_left hn
    have hs : (t.norm s).1.spliceOne = [(t.norm s).1] := by
      generalize (t.norm s).1 = u at hne'
      cases u with
      | equality cs => exact absurd hne' id
      | _ => rfl
    rw [hs]
    simp only [List.map_cons, List.map_nil, List.filter_cons, hT, if_true, List.filter_nil]
    exact .cons (ih T hm (hA T (by simp))) .nil

/-- One further leg and the rest, combined. -/
theorem forest_cons_combine (Kt : OpenKit) (t : RTree) (rest : RForest) (s : WordProgram × ℕ) (hB : Backward s.1)
    (hb : (RForest.cons t rest).NodesBelow s.1.length) (hk : ∀ κ ∈ (RForest.cons t rest).keys, κ < s.2)
    (hf : RTree.ReadoutsFit s.1 (.equality (.cons t rest))) (nm : Naming) (A : List CTree)
    (h : List.Forall₂ CTree.Merged (CForest.flat ((RForest.cons t rest).toCForest s.1 nm)) A)
    (hA : ∀ U ∈ A, CTree.StripsFull U)
    (tp : ∀ A₁, List.Forall₂ CTree.Merged (CTree.flatT (t.toCTree s.1 nm)) A₁ → (∀ U ∈ A₁, CTree.StripsFull U) →
      List.Forall₂ CTree.Merged
        ((t.norm s).1.spliceOne.map fun u => u.toCTree (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm))
        ((A₁.filter CTree.live).map fun U => (CTree.clearDead U).clean))
    (rp : Backward (t.norm s).2.1.1 → rest.NodesBelow (t.norm s).2.1.1.length →
      (∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2) → RTree.ReadoutsFit (t.norm s).2.1.1 (.equality rest) →
      ∀ (nm : Naming) (A : List CTree), List.Forall₂ CTree.Merged (CForest.flat (rest.toCForest (t.norm s).2.1.1 nm)) A →
      (∀ U ∈ A, CTree.StripsFull U) → List.Forall₂ CTree.Merged ((rest.norm (t.norm s).2.1).1.map fun u =>
          u.toCTree (rest.norm (t.norm s).2.1).2.1.1 (normNaming (rest.norm (t.norm s).2.1).2.2 nm))
        ((A.filter CTree.live).map fun U => (CTree.clearDead U).clean)) :
    List.Forall₂ CTree.Merged (((RForest.cons t rest).norm s).1.map fun u =>
        u.toCTree ((RForest.cons t rest).norm s).2.1.1 (normNaming ((RForest.cons t rest).norm s).2.2 nm))
      ((A.filter CTree.live).map fun U => (CTree.clearDead U).clean) := by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    have hk₁ : ∀ κ ∈ t.keys, κ < s.2 := fun κ h => hk κ (.inl h)
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false t s hB hb.1 hk₁ hf₁
    have hB₁ := hok.backward
    have hb₂ := RForest.nodesBelow_le hok.length_le rest hb.2
    have hk₂ : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys
    have hf₂' := hok.fitF hB hb.2 hf₂
    obtain ⟨hok₂, -⟩ := RForest.norm_spec Kt false rest (t.norm s).2.1 hB₁ hb₂ hk₂ hf₂'
    simp only [RForest.toCForest, CForest.flat] at h
    obtain ⟨A₁, A₂, rfl, h₁, h₂⟩ := forall₂_split _ _ h
    have tpart := tp A₁ h₁ (fun U hU => hA U (List.mem_append_left _ hU))
    have e₂ := hok.toCForest hB hb.2 (fun κ h => hk κ (.inr h)) nm
    rw [← e₂] at h₂
    have rpart := rp hB₁ hb₂ hk₂ hf₂' (normNaming (t.norm s).2.2 nm) A₂ h₂
      (fun U hU => hA U (List.mem_append_right _ hU))
    simp only [RForest.norm, List.map_append, List.filter_append, normNaming_append]
    refine List.rel_append ?_ rpart
    convert tpart using 1
    refine List.map_congr_left fun u hu => ?_
    have hu' := RTree.spliceOne_facts hu
    exact hok₂.toCTree hB₁ (hu'.1 _ hb') (fun κ hκ => hk' κ (hu'.2.1 κ hκ)) _

mutual
/-- **The normal form keeps the structure of the tree against the state** (proof of Lemma 14.23, `Trees`): when the
tree of the diagram of a record tree has the structure of a tree `T` of the state, that of its normal form, under the
naming of its steps, has the structure of `T` with its strips on legs that end nowhere removed, cleaned. -/
theorem RTree.norm_merged (Kt : OpenKit) : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 → t.NodesBelow s.1.length →
    (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → ∀ (nm : Naming) (T : CTree),
    CTree.Merged (t.toCTree s.1 nm) T → CTree.StripsFull T →
    CTree.Merged ((t.norm s).1.toCTree (t.norm s).2.1.1 (normNaming (t.norm s).2.2 nm)) (CTree.clearDead T).clean
  | .corner c, s, _, _, _, _, nm, T, h, _ => by
    simp only [RTree.toCTree] at h
    rw [merged_leaf_inv_norm h]
    exact .leaf c
  | .readout key k p d, s, _, _, _, _, nm, T, h, hT => by
    simp only [RTree.toCTree] at h
    simp only [RTree.norm, RTree.toCTree]
    rw [merged_readoutC_clean nm key k _ _ _ T h hT]
    exact h
  | .equality cs, s, hB, hb, hk, hf, nm, T, h, hT => by
    simp only [RTree.toCTree] at h
    obtain ⟨CS, rfl, hF⟩ := merged_copy_inv_norm h
    have q := RForest.norm_merged Kt cs s hB hb hk hf nm _ hF.flat (CForest.stripsFull_flat CS hT)
    rw [← CForest.flat_clearDead_clean _ hT] at q
    simp only [RTree.norm, CTree.clearDead, CTree.clean_copy]
    rw [RTree.collapse_toCTree]
    refine merged_rcollapse (CForest.noEmpty_clean _) q fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact RTree.not_copy_toCTree _ _ (RForest.norm_normal' cs s u hu).1
  | .crossing key p inv c, s, hB, hb, hk, hf, nm, T, h, hT => by
    have hb₀ := hb
    have hk₀ := hk
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    simp only [RTree.toCTree] at h
    obtain ⟨ps, C, hne, hs, hW, ha, hbb, hm, rfl⟩ := merged_strip_inv_norm h
    by_cases hl : c.leaves = 0
    · obtain ⟨h₁, h₂⟩ := RTree.norm_leafless c s hl
      have hC : CTree.live C = false := by
        rw [← hm.live_eq, RTree.live_toCTree]; simp [hl]
      rw [clearDead_clean_stackOn_dead ps C hne hC]
      simp only [RTree.norm, h₁, h₂, RTree.crossOn, RTree.toCTree, RForest.toCForest]
      exact .copy _ _ .nil
    · have hC : CTree.live C = true := by
        rw [← hm.live_eq, RTree.live_toCTree]; simp [hl]
      rw [clearDead_clean_stackOn ps C hC hT]
      obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt false c s hB hb.2 hk.2 hf
      have ih := RTree.norm_merged Kt c s hB hb.2 hk.2 hf nm C hm (stripsFull_stackOn ps C hT)
      have hn : (c.norm s).1 ≠ .equality .nil := fun e => hl (by rw [← RTree.norm_leaves c s, e]; rfl)
      obtain ⟨more, e⟩ := hok.grow
      have hw : crossWord (c.norm s).2.1.1 p inv = crossWord s.1 p inv := by rw [e]; exact crossWord_append' hb.1 inv
      have hnm : ∀ side, names (normNaming (c.norm s).2.2 nm) key side 0 (crossWord s.1 p inv).length =
          names nm key side 0 (crossWord s.1 p inv).length := fun side =>
        names_congr _ _ _ _ _ _ fun i => by rw [hok.naming nm key (.inl hk.1)]
      have := RTree.crossOn_merged key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
        (lt_of_lt_of_le hb.1 hok.length_le) hb' hk' hf' (normNaming (c.norm s).2.2 nm) ps _ hne hs
        (by rw [hw, hW]) (by rw [hw, hnm, ha]) (by rw [hw, hnm, hbb]) hn ih
      simp only [RTree.norm]
      rw [normNaming_append]
      exact this

/-- **The normal form of the further legs of an equality tensor keeps the structure**, on the spliced children. -/
theorem RForest.norm_merged (Kt : OpenKit) : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 → cs.NodesBelow s.1.length →
    (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) → ∀ (nm : Naming) (A : List CTree),
    List.Forall₂ CTree.Merged (CForest.flat (cs.toCForest s.1 nm)) A → (∀ U ∈ A, CTree.StripsFull U) →
    List.Forall₂ CTree.Merged ((cs.norm s).1.map fun u => u.toCTree (cs.norm s).2.1.1 (normNaming (cs.norm s).2.2 nm))
      ((A.filter CTree.live).map fun U => (CTree.clearDead U).clean)
  | .nil, s, _, _, _, _, nm, A, h, _ => by
    simp only [RForest.toCForest, CForest.flat] at h
    obtain rfl := List.forall₂_nil_left_iff.mp h
    exact .nil
  | .cons (.equality cs') rest, s, hB, hb, hk, hf, nm, A, h, hA =>
    forest_cons_combine Kt (.equality cs') rest s hB hb hk hf nm A h hA
      (fun A₁ h₁ hA₁ => by
        simp only [RTree.toCTree, CTree.flatT] at h₁
        have q := RForest.norm_merged Kt cs' s hB hb.1 (fun κ h => hk κ (List.mem_append_left _ h)) hf.1 nm A₁ h₁ hA₁
        simp only [RTree.norm]
        rw [RTree.spliceOne_collapse fun u hu => (RForest.norm_normal' cs' s u hu).1]
        exact q)
      (RForest.norm_merged Kt rest _)
  | .cons (.crossing key p inv c) rest, s, hB, hb, hk, hf, nm, A, h, hA =>
    forest_cons_combine Kt (.crossing key p inv c) rest s hB hb hk hf nm A h hA
      (fun A₁ h₁ hA₁ => tpart_single (.crossing key p inv c) s nm trivial h₁ (RTree.norm_notEquality_of _ s trivial) hA₁
        (RTree.norm_merged Kt (.crossing key p inv c) s hB hb.1 (fun κ h => hk κ (List.mem_append_left _ h)) hf.1 nm))
      (RForest.norm_merged Kt rest _)
  | .cons (.readout key k p d) rest, s, hB, hb, hk, hf, nm, A, h, hA =>
    forest_cons_combine Kt (.readout key k p d) rest s hB hb hk hf nm A h hA
      (fun A₁ h₁ hA₁ => tpart_single (.readout key k p d) s nm trivial h₁ (RTree.norm_notEquality_of _ s trivial) hA₁
        (RTree.norm_merged Kt (.readout key k p d) s hB hb.1 (fun κ h => hk κ (List.mem_append_left _ h)) hf.1 nm))
      (RForest.norm_merged Kt rest _)
  | .cons (.corner c) rest, s, hB, hb, hk, hf, nm, A, h, hA =>
    forest_cons_combine Kt (.corner c) rest s hB hb hk hf nm A h hA
      (fun A₁ h₁ hA₁ => tpart_single (.corner c) s nm trivial h₁ (RTree.norm_notEquality_of _ s trivial) hA₁
        (RTree.norm_merged Kt (.corner c) s hB hb.1 (fun κ h => hk κ (List.mem_append_left _ h)) hf.1 nm))
      (RForest.norm_merged Kt rest _)
end

end SymPlGH.Paper.Section14Record
