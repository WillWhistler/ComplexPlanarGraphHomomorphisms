module

public import SymPlGH.Decision.Even.Open.StateRootBare

/-!
# The normal form of a tree with two mark leaves dropped (proof of Theorem 14.10, `Clearing`)

A tree whose two mark leaves are adjacent children of one COPY vertex (`MarkPairIn`): dropping the mark leaves
(`CTree.dropMarks`), the chains of a normal form of the tree without the two chains over the marks are the chains of a
normal form of the tree without the marks, below the same stack with the first or the last sides of its strips
renamed (`StackRel`), the sides of some strips of the tree renamed (`SideRel`), and the cups around the marks merged
(`pushes_dropMarks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- A leaf of a mark. -/
def CTree.isMarkLeaf : CTree → Bool
  | .leaf k => k == markOne || k == markTwo
  | _ => false

mutual
/-- **The tree with its mark leaves dropped** from the COPY vertices. -/
def CTree.dropMarks : CTree → CTree
  | .copy cs => .copy cs.dropMarks
  | .strip W a b c => .strip W a b c.dropMarks
  | t => t

/-- The forest with its mark leaves dropped. -/
def CForest.dropMarks : CForest → CForest
  | .nil => .nil
  | .cons t rest => if t.isMarkLeaf then rest.dropMarks else .cons t.dropMarks rest.dropMarks
end

/-- A tree without mark leaves. -/
def CTree.NoMarks (t : CTree) : Prop := markOne ∉ t.leaves ∧ markTwo ∉ t.leaves

/-- A chain over a mark leaf. -/
def CTree.isMarkChain (c : CTree) : Bool := c.leaves.any fun k => k == markOne || k == markTwo

/-- The two marks, in some order. -/
def IsMarkPair (m₁ m₂ : ℕ) : Prop := (m₁ = markOne ∧ m₂ = markTwo) ∨ (m₁ = markTwo ∧ m₂ = markOne)

/-- **A tree whose two mark leaves are adjacent children of one COPY vertex.** -/
inductive MarkPairIn : CTree → Prop
  | node (L₁ L₂ : List CTree) (m₁ m₂ : ℕ) : IsMarkPair m₁ m₂ → L₁ ++ L₂ ≠ [] → (∀ c ∈ L₁ ++ L₂, c.NoMarks) →
      MarkPairIn (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)))
  | strip (W : Word) (a b : List ℕ) (c : CTree) : a.length = W.length → b.length = W.length → MarkPairIn c →
      MarkPairIn (.strip W a b c)
  | child (L₁ L₂ : List CTree) (c : CTree) : MarkPairIn c → (∀ c' ∈ L₁ ++ L₂, c'.NoMarks) →
      MarkPairIn (.copy (CForest.ofList (L₁ ++ c :: L₂)))

/-- The stack with the first sides of its strips replaced. -/
def StripStack.withNear : List (Word × List ℕ × List ℕ) → List (List ℕ) → List (Word × List ℕ × List ℕ)
  | x :: ps, n :: ns => (x.1, n, x.2.2) :: StripStack.withNear ps ns
  | _, _ => []

/-- The stack with the second sides of its strips replaced. -/
def StripStack.withFar : List (Word × List ℕ × List ℕ) → List (List ℕ) → List (Word × List ℕ × List ℕ)
  | x :: ps, f :: fs => (x.1, x.2.1, f) :: StripStack.withFar ps fs
  | _, _ => []

/-- **A stack with the first or the last sides of its strips renamed**, of the same lengths. -/
def StackRel (ps ps' : List (Word × List ℕ × List ℕ)) : Prop :=
  ps' = ps ∨
    (∃ N : List (List ℕ), List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps N ∧
      ps' = StripStack.withNear ps N) ∨
    (∃ F : List (List ℕ), List.Forall₂ (fun (x : Word × List ℕ × List ℕ) f => f.length = x.1.length) ps F ∧
      ps' = StripStack.withFar ps F)

mutual
/-- **Two trees of one shape**, the sides of their strips of the same lengths, their leaves and decoders alike. -/
inductive SideRel : CTree → CTree → Prop
  | leaf (k : ℕ) : SideRel (.leaf k) (.leaf k)
  | decoder (d : ℕ) (a : List ℕ) : SideRel (.decoder d a) (.decoder d a)
  | strip (W : Word) (a b a' b' : List ℕ) (c c' : CTree) : a'.length = a.length → b'.length = b.length →
      SideRel c c' → SideRel (.strip W a b c) (.strip W a' b' c')
  | copy (cs cs' : CForest) : SideRelF cs cs' → SideRel (.copy cs) (.copy cs')

/-- Two forests of one shape. -/
inductive SideRelF : CForest → CForest → Prop
  | nil : SideRelF .nil .nil
  | cons (t t' : CTree) (cs cs' : CForest) : SideRel t t' → SideRelF cs cs' → SideRelF (.cons t cs) (.cons t' cs')
end

mutual
theorem SideRel.refl : ∀ t : CTree, SideRel t t
  | .leaf k => .leaf k
  | .decoder d a => .decoder d a
  | .strip W a b c => .strip W a b a b c c rfl rfl (SideRel.refl c)
  | .copy cs => .copy cs cs (SideRelF.refl cs)

theorem SideRelF.refl : ∀ cs : CForest, SideRelF cs cs
  | .nil => .nil
  | .cons t rest => .cons t t rest rest (SideRel.refl t) (SideRelF.refl rest)
end


/-! ## Stacks with renamed sides -/

/-- The block with the first sides replaced. -/
def blockWithFst : List (List ℕ × List ℕ) → List (List ℕ) → List (List ℕ × List ℕ)
  | g :: gs, f :: fs => (f, g.2) :: blockWithFst gs fs
  | _, _ => []

/-- The block with the second sides replaced. -/
def blockWithSnd : List (List ℕ × List ℕ) → List (List ℕ) → List (List ℕ × List ℕ)
  | g :: gs, s :: ss => (g.1, s) :: blockWithSnd gs ss
  | _, _ => []

theorem stackLeft_withNear : ∀ (ps : List (Word × List ℕ × List ℕ)) (N : List (List ℕ))
    (β : List (List ℕ × List ℕ)), ps.length = N.length → ps.length = β.length →
    stackLeft (StripStack.withNear ps N) β = StripStack.withNear (stackLeft ps β) N
  | [], [], [], _, _ => rfl
  | x :: ps, n :: N, g :: β, h₁, h₂ => by
    simp only [StripStack.withNear, stackLeft]
    rw [stackLeft_withNear ps N β (by simpa using h₁) (by simpa using h₂)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem stackRight_withNear : ∀ (ps : List (Word × List ℕ × List ℕ)) (N : List (List ℕ))
    (β : List (List ℕ × List ℕ)), ps.length = N.length →
    stackRight (StripStack.withNear ps N) β = stackRight ps β
  | [], [], _, _ => rfl
  | x :: ps, n :: N, [], _ => by simp [StripStack.withNear, stackRight]
  | x :: ps, n :: N, g :: β, h₁ => by
    simp only [StripStack.withNear, stackRight]
    rw [stackRight_withNear ps N β (by simpa using h₁)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem stackLeft_withFar : ∀ (ps : List (Word × List ℕ × List ℕ)) (F : List (List ℕ))
    (β : List (List ℕ × List ℕ)), ps.length = F.length →
    stackLeft (StripStack.withFar ps F) β = stackLeft ps β
  | [], [], _, _ => rfl
  | x :: ps, f :: F, [], _ => by simp [StripStack.withFar, stackLeft]
  | x :: ps, f :: F, g :: β, h₁ => by
    simp only [StripStack.withFar, stackLeft]
    rw [stackLeft_withFar ps F β (by simpa using h₁)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem stackRight_withFar : ∀ (ps : List (Word × List ℕ × List ℕ)) (F : List (List ℕ))
    (β : List (List ℕ × List ℕ)), ps.length = F.length → ps.length = β.length →
    stackRight (StripStack.withFar ps F) β = StripStack.withFar (stackRight ps β) F
  | [], [], [], _, _ => rfl
  | x :: ps, f :: F, g :: β, h₁, h₂ => by
    simp only [StripStack.withFar, stackRight]
    rw [stackRight_withFar ps F β (by simpa using h₁) (by simpa using h₂)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem stackLeft_blockWithFst : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ))
    (F : List (List ℕ)), β.length = F.length →
    stackLeft ps (blockWithFst β F) = StripStack.withFar (stackLeft ps β) F
  | [], β, F, _ => by cases β <;> cases F <;> simp [stackLeft, stackRight, StripStack.withFar, StripStack.withNear, blockWithFst, blockWithSnd]
  | x :: ps, [], [], _ => rfl
  | x :: ps, g :: β, f :: F, h => by
    simp only [blockWithFst, stackLeft, StripStack.withFar]
    rw [stackLeft_blockWithFst ps β F (by simpa using h)]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

theorem stackRight_blockWithFst : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ))
    (F : List (List ℕ)), β.length = F.length → stackRight ps (blockWithFst β F) = stackRight ps β
  | [], β, F, _ => by cases β <;> cases F <;> simp [stackLeft, stackRight, StripStack.withFar, StripStack.withNear, blockWithFst, blockWithSnd]
  | x :: ps, [], [], _ => rfl
  | x :: ps, g :: β, f :: F, h => by
    simp only [blockWithFst, stackRight]
    rw [stackRight_blockWithFst ps β F (by simpa using h)]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

theorem stackLeft_blockWithSnd : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ))
    (S : List (List ℕ)), β.length = S.length → stackLeft ps (blockWithSnd β S) = stackLeft ps β
  | [], β, F, _ => by cases β <;> cases F <;> simp [stackLeft, stackRight, StripStack.withFar, StripStack.withNear, blockWithFst, blockWithSnd]
  | x :: ps, [], [], _ => rfl
  | x :: ps, g :: β, f :: S, h => by
    simp only [blockWithSnd, stackLeft]
    rw [stackLeft_blockWithSnd ps β S (by simpa using h)]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

theorem stackRight_blockWithSnd : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ))
    (S : List (List ℕ)), β.length = S.length →
    stackRight ps (blockWithSnd β S) = StripStack.withNear (stackRight ps β) (S.map List.reverse)
  | [], β, F, _ => by cases β <;> cases F <;> simp [stackLeft, stackRight, StripStack.withFar, StripStack.withNear, blockWithFst, blockWithSnd]
  | x :: ps, [], [], _ => rfl
  | x :: ps, g :: β, s :: S, h => by
    simp only [blockWithSnd, stackRight, StripStack.withNear, List.map_cons]
    rw [stackRight_blockWithSnd ps β S (by simpa using h)]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h

theorem stackLeft_eq_withFar : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → stackLeft ps β = StripStack.withFar ps (β.map Prod.fst)
  | [], [], _ => rfl
  | x :: ps, g :: β, h => by
    simp only [stackLeft, StripStack.withFar, List.map_cons]
    rw [stackLeft_eq_withFar ps β (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem stackRight_stackRight : ∀ (ps : List (Word × List ℕ × List ℕ)) (β γ : List (List ℕ × List ℕ)),
    ps.length = β.length → ps.length = γ.length →
    stackRight (stackRight ps β) γ = StripStack.withNear ps (γ.map fun g => g.2.reverse)
  | [], [], [], _, _ => rfl
  | x :: ps, g :: β, h :: γ, h₁, h₂ => by
    simp only [stackRight, StripStack.withNear, List.map_cons]
    rw [stackRight_stackRight ps β γ (by simpa using h₁) (by simpa using h₂)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h


theorem stackRight_length_cv : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → (stackRight ps β).length = ps.length
  | [], [], _ => rfl
  | _ :: ps, _ :: β, h => by simp [stackRight, stackRight_length_cv ps β (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## Dropping the marks -/

mutual
theorem CTree.dropMarks_of : ∀ t : CTree, markOne ∉ t.leaves → markTwo ∉ t.leaves → t.dropMarks = t
  | .copy cs, h₁, h₂ => by
    simp only [CTree.dropMarks, CTree.leaves] at h₁ h₂ ⊢
    rw [CForest.dropMarks_of cs h₁ h₂]
  | .strip W a b c, h₁, h₂ => by
    simp only [CTree.dropMarks, CTree.leaves] at h₁ h₂ ⊢
    rw [CTree.dropMarks_of c h₁ h₂]
  | .decoder _ _, _, _ => rfl
  | .leaf _, _, _ => rfl

theorem CForest.dropMarks_of : ∀ cs : CForest, markOne ∉ cs.leaves → markTwo ∉ cs.leaves → cs.dropMarks = cs
  | .nil, _, _ => rfl
  | .cons t rest, h₁, h₂ => by
    simp only [CForest.leaves, List.mem_append, not_or] at h₁ h₂
    have ht : t.isMarkLeaf = false := by
      cases t with
      | leaf k =>
        simp only [CTree.leaves, List.mem_singleton] at h₁ h₂
        simp [CTree.isMarkLeaf, Ne.symm h₁.1, Ne.symm h₂.1]
      | _ => rfl
    simp only [CForest.dropMarks, ht, Bool.false_eq_true, ↓reduceIte]
    rw [CTree.dropMarks_of t h₁.1 h₂.1, CForest.dropMarks_of rest h₁.2 h₂.2]
end

theorem CTree.NoMarks.dropMarks {t : CTree} (h : t.NoMarks) : t.dropMarks = t := CTree.dropMarks_of t h.1 h.2

theorem CTree.NoMarks.not_markLeaf {t : CTree} (h : t.NoMarks) : t.isMarkLeaf = false := by
  cases t with
  | leaf k =>
    have h₁ := h.1; have h₂ := h.2
    simp only [CTree.leaves, List.mem_singleton] at h₁ h₂
    simp [CTree.isMarkLeaf, Ne.symm h₁, Ne.symm h₂]
  | _ => rfl

theorem dropMarks_ofList_noMarks : ∀ L : List CTree, (∀ c ∈ L, c.NoMarks) →
    (CForest.ofList L).dropMarks = CForest.ofList L
  | [], _ => rfl
  | c :: L, h => by
    have hc := h c List.mem_cons_self
    simp only [CForest.ofList, CForest.dropMarks, hc.not_markLeaf, Bool.false_eq_true, ↓reduceIte, hc.dropMarks,
      dropMarks_ofList_noMarks L fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem dropMarks_ofList_pair {m₁ m₂ : ℕ} (hm : IsMarkPair m₁ m₂) : ∀ (L₁ L₂ : List CTree),
    (∀ c ∈ L₁ ++ L₂, c.NoMarks) →
    (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).dropMarks = CForest.ofList (L₁ ++ L₂)
  | [], L₂, h => by
    have h₁ : (CTree.leaf m₁).isMarkLeaf = true := by
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [CTree.isMarkLeaf]
    have h₂ : (CTree.leaf m₂).isMarkLeaf = true := by
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [CTree.isMarkLeaf]
    simp only [List.nil_append, CForest.ofList, CForest.dropMarks, h₁, h₂, ↓reduceIte]
    exact dropMarks_ofList_noMarks L₂ (by simpa using h)
  | c :: L₁, L₂, h => by
    have hc := h c List.mem_cons_self
    simp only [List.cons_append, CForest.ofList, CForest.dropMarks, hc.not_markLeaf, Bool.false_eq_true,
      ↓reduceIte, hc.dropMarks]
    rw [dropMarks_ofList_pair hm L₁ L₂ fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem dropMarks_ofList_child {c : CTree} (hc : c.isMarkLeaf = false) : ∀ (L₁ L₂ : List CTree),
    (∀ c' ∈ L₁ ++ L₂, c'.NoMarks) →
    (CForest.ofList (L₁ ++ c :: L₂)).dropMarks = CForest.ofList (L₁ ++ c.dropMarks :: L₂)
  | [], L₂, h => by
    simp only [List.nil_append, CForest.ofList, CForest.dropMarks, hc, Bool.false_eq_true, ↓reduceIte]
    rw [dropMarks_ofList_noMarks L₂ (by simpa using h)]
  | d :: L₁, L₂, h => by
    have hd := h d List.mem_cons_self
    simp only [List.cons_append, CForest.ofList, CForest.dropMarks, hd.not_markLeaf, Bool.false_eq_true,
      ↓reduceIte, hd.dropMarks]
    rw [dropMarks_ofList_child hc L₁ L₂ fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem MarkPairIn.not_markLeaf {X : CTree} (h : MarkPairIn X) : X.isMarkLeaf = false := by
  cases h <;> rfl

/-- The chains of a tree without marks are no chains over a mark. -/
theorem chains_noMarks {ps : StripStack} {t : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps t ch cu) (ht : t.NoMarks) : ch.filter (fun c => !c.isMarkChain) = ch := by
  refine List.filter_eq_self.mpr fun c hc => ?_
  have hl := h.leaves
  have hsub : ∀ k ∈ c.leaves, k ∈ t.leaves := fun k hk => by rw [← hl]; exact List.mem_flatMap.mpr ⟨c, hc, hk⟩
  simp only [CTree.isMarkChain, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or]
  exact fun k hk => ⟨fun e => ht.1 (e ▸ hsub k hk), fun e => ht.2 (e ▸ hsub k hk)⟩

theorem markChain_stackOn (q : StripStack) {m : ℕ} (hm : m = markOne ∨ m = markTwo) :
    (Decision.Even.Open.stackOn q (.leaf m)).isMarkChain = true := by
  simp only [CTree.isMarkChain, leaves_stackOn, CTree.leaves, List.any_cons, List.any_nil, Bool.or_false]
  rcases hm with rfl | rfl <;> simp

theorem withNear_append : ∀ (ps : List (Word × List ℕ × List ℕ)) (x : Word × List ℕ × List ℕ) (N : List (List ℕ)),
    ps.length + 1 = N.length →
    StripStack.withNear (ps ++ [x]) N = StripStack.withNear ps N.dropLast ++ [(x.1, N.getLast?.getD [], x.2.2)]
  | [], x, [n], _ => rfl
  | [], x, [], h => by simp at h
  | [], x, _ :: _ :: _, h => by simp at h
  | y :: ps, x, n :: N, h => by
    have hN : N ≠ [] := by rintro rfl; simp at h
    simp only [List.cons_append, StripStack.withNear]
    rw [withNear_append ps x N (by simpa using h), List.dropLast_cons_of_ne_nil hN,
      List.getLast?_cons_of_ne_nil hN]
    rfl
  | _ :: _, _, [], h => by simp at h

theorem withFar_append : ∀ (ps : List (Word × List ℕ × List ℕ)) (x : Word × List ℕ × List ℕ) (F : List (List ℕ)),
    ps.length + 1 = F.length →
    StripStack.withFar (ps ++ [x]) F = StripStack.withFar ps F.dropLast ++ [(x.1, x.2.1, F.getLast?.getD [])]
  | [], x, [n], _ => rfl
  | [], x, [], h => by simp at h
  | [], x, _ :: _ :: _, h => by simp at h
  | y :: ps, x, n :: N, h => by
    have hN : N ≠ [] := by rintro rfl; simp at h
    simp only [List.cons_append, StripStack.withFar]
    rw [withFar_append ps x N (by simpa using h), List.dropLast_cons_of_ne_nil hN,
      List.getLast?_cons_of_ne_nil hN]
    rfl
  | _ :: _, _, [], h => by simp at h


/-! ## The normal form without the marks -/

/-- The result of dropping the marks of a normal form below `ps`: a normal form of a tree of the shape of `X'` below a
stack related to `ps`, with the chains `ch'`. -/
def DropResult (ps : StripStack) (X₀ : CTree) (ch' : List CTree) : Prop :=
  ∃ (X' : CTree) (ps' : StripStack) (cu' : List (Word × List ℕ × List ℕ)),
    StackRel ps ps' ∧ SideRel X₀ X' ∧ Pushes ps' X' ch' cu'

theorem forall₂_len_withNear {ps : List (Word × List ℕ × List ℕ)} {N : List (List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps N) :
    ps.length = N.length := h.length_eq


theorem hb_blockWithSnd : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)} {N : List (List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) (stackRight ps β) N →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps (blockWithSnd β (N.map List.reverse))
  | [], [], _, .nil, h => by cases h; exact .nil
  | x :: ps, g :: β, n :: N, .cons h₁ h₂, .cons k₁ k₂ => by
    simp only [stackRight] at k₁
    exact .cons ⟨h₁.1, by simp [k₁]⟩ (hb_blockWithSnd h₂ k₂)
  | _ :: _, _ :: _, [], _, h => by cases h

theorem hb_withFar : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)} {F : List (List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β → ps.length = F.length →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (StripStack.withFar ps F) β
  | [], [], _, .nil, _ => by cases ‹List (List ℕ)› <;> exact .nil
  | x :: ps, g :: β, f :: F, .cons h₁ h₂, hl => .cons h₁ (hb_withFar h₂ (by simpa using hl))
  | _ :: _, _ :: _, [], _, hl => by simp at hl

theorem far_of_stackRight : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)} {F : List (List ℕ)},
    ps.length = β.length →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) f => f.length = x.1.length) (stackRight ps β) F →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) f => f.length = x.1.length) ps F
  | [], [], _, _, h => by cases h; exact .nil
  | x :: ps, g :: β, f :: F, hl, .cons h₁ h₂ => .cons h₁ (far_of_stackRight (by simpa using hl) h₂)
  | x :: ps, g :: β, [], _, h => by cases h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem forall₂_append_split_cv : ∀ (ps : List (Word × List ℕ × List ℕ)) {x : Word × List ℕ × List ℕ}
    {N : List (List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) (ps ++ [x]) N →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps N.dropLast ∧
      (N.getLast?.getD []).length = x.1.length
  | [], x, N, h => by
    cases N with
    | nil => cases h
    | cons n N' => cases h with | cons h₁ h₂ => cases h₂; exact ⟨.nil, h₁⟩
  | y :: ps, x, N, h => by
    cases N with
    | nil => cases h
    | cons n N' =>
      cases h with
      | cons h₁ h₂ =>
        obtain ⟨k₁, k₂⟩ := forall₂_append_split_cv ps h₂
        have hN : N' ≠ [] := by rintro rfl; have := h₂.length_eq; simp at this
        rw [List.dropLast_cons_of_ne_nil hN, List.getLast?_cons_of_ne_nil hN]
        exact ⟨.cons h₁ k₁, k₂⟩

theorem forall₂_append_split_cv' : ∀ (ps : List (Word × List ℕ × List ℕ)) {x : Word × List ℕ × List ℕ}
    {N : List (List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) (ps ++ [x]) N →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps N.dropLast ∧
      (N.getLast?.getD []).length = x.1.length
  | [], x, N, h => by
    cases N with
    | nil => cases h
    | cons n N' => cases h with | cons h₁ h₂ => cases h₂; exact ⟨.nil, h₁⟩
  | y :: ps, x, N, h => by
    cases N with
    | nil => cases h
    | cons n N' =>
      cases h with
      | cons h₁ h₂ =>
        obtain ⟨k₁, k₂⟩ := forall₂_append_split_cv' ps h₂
        have hN : N' ≠ [] := by rintro rfl; have := h₂.length_eq; simp at this
        rw [List.dropLast_cons_of_ne_nil hN, List.getLast?_cons_of_ne_nil hN]
        exact ⟨.cons h₁ k₁, k₂⟩

/-- **The child before the rest**: a normal form of the rest with the marks dropped, rebuilt with the first child. -/
theorem rebuild_right {ps : StripStack} {β : List (List ℕ × List ℕ)} {d : CTree} {chd : List CTree}
    {cud : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hd : Pushes (stackLeft ps β) d chd cud) {cs₀ : CForest} {chR : List CTree} (hne : cs₀ ≠ .nil)
    (hR : DropResult (stackRight ps β) (.copy cs₀) chR) :
    DropResult ps (.copy (.cons d cs₀)) (chd ++ chR) := by
  obtain ⟨X', q', cuR, hq, hX, hP⟩ := hR
  cases hX with
  | copy _ cs' hcs =>
    obtain ⟨c', cs'', rfl⟩ : ∃ c' cs'', cs' = .cons c' cs'' := by
      cases hcs with
      | nil => exact absurd rfl hne
      | cons t t' _ cs'' _ _ => exact ⟨t', cs'', rfl⟩
    have hlenβ : ps.length = β.length := hb.length_eq
    rcases hq with rfl | ⟨N, hN, rfl⟩ | ⟨F, hF, rfl⟩
    · exact ⟨_, ps, _, .inl rfl, .copy _ _ (.cons _ _ _ _ (SideRel.refl d) hcs), .cons ps d c' cs'' β chd chR cud cuR hb hd hP⟩
    · -- the first sides of the rest renamed: the block of the gap renamed
      have hNl : (stackRight ps β).length = N.length := hN.length_eq
      set β' := blockWithSnd β (N.map List.reverse) with hβ'
      have hlen' : β.length = (N.map List.reverse).length := by
        simp only [List.length_map]; rw [← hNl, stackRight_length_cv ps β hlenβ, hlenβ]
      have hb' : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
          gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β' := hb_blockWithSnd hb hN
      have e₁ : stackLeft ps β' = stackLeft ps β := stackLeft_blockWithSnd ps β _ hlen'
      have e₂ : stackRight ps β' = StripStack.withNear (stackRight ps β) N := by
        rw [stackRight_blockWithSnd ps β _ hlen', List.map_map]
        simp
      rw [← e₂] at hP
      rw [← e₁] at hd
      exact ⟨_, ps, _, .inl rfl, .copy _ _ (.cons _ _ _ _ (SideRel.refl d) hcs), .cons ps d c' cs'' β' chd chR cud cuR hb' hd hP⟩
    · -- the last sides of the rest renamed: the last sides of the stack renamed
      have hFl : (stackRight ps β).length = F.length := hF.length_eq
      have hpsF : ps.length = F.length := by rw [← hFl, stackRight_length_cv ps β hlenβ]
      have e₁ : StripStack.withFar (stackRight ps β) F = stackRight (StripStack.withFar ps F) β :=
        (stackRight_withFar ps F β hpsF hlenβ).symm
      have e₂ : stackLeft (StripStack.withFar ps F) β = stackLeft ps β := stackLeft_withFar ps F β hpsF
      rw [e₁] at hP
      rw [← e₂] at hd
      have hb' : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
          gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (StripStack.withFar ps F) β := hb_withFar hb hpsF
      refine ⟨_, StripStack.withFar ps F, _, .inr (.inr ⟨F, ?_, rfl⟩), .copy _ _ (.cons _ _ _ _ (SideRel.refl d) hcs),
        .cons _ d c' cs'' β chd chR cud cuR hb' hd hP⟩
      exact far_of_stackRight hlenβ hF


theorem hb_withNear : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)} {N : List (List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β → ps.length = N.length →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (StripStack.withNear ps N) β
  | [], [], _, .nil, _ => by cases ‹List (List ℕ)› <;> exact .nil
  | x :: ps, g :: β, n :: N, .cons h₁ h₂, hl => .cons h₁ (hb_withNear h₂ (by simpa using hl))
  | _ :: _, _ :: _, [], _, hl => by simp at hl

theorem hb_blockWithFst : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)} {F : List (List ℕ)},
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) f => f.length = x.1.length) (stackLeft ps β) F →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps (blockWithFst β F)
  | [], [], _, .nil, h => by cases h; exact .nil
  | x :: ps, g :: β, f :: F, .cons h₁ h₂, .cons k₁ k₂ => by
    simp only [stackLeft] at k₁
    exact .cons ⟨by simp [k₁], h₁.2⟩ (hb_blockWithFst h₂ k₂)
  | _ :: _, _ :: _, [], _, h => by cases h

theorem near_of_stackLeft : ∀ {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)} {N : List (List ℕ)},
    ps.length = β.length →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) (stackLeft ps β) N →
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps N
  | [], [], _, _, h => by cases h; exact .nil
  | x :: ps, g :: β, n :: N, hl, .cons h₁ h₂ => .cons h₁ (near_of_stackLeft (by simpa using hl) h₂)
  | x :: ps, g :: β, [], _, h => by cases h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem stackLeft_length_cv : ∀ (ps : List (Word × List ℕ × List ℕ)) (β : List (List ℕ × List ℕ)),
    ps.length = β.length → (stackLeft ps β).length = ps.length
  | [], [], _ => rfl
  | _ :: ps, _ :: β, h => by simp [stackLeft, stackLeft_length_cv ps β (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The marked child before the rest**: a normal form of the child with the marks dropped, rebuilt with the rest. -/
theorem rebuild_left {ps : StripStack} {β : List (List ℕ × List ℕ)} {d₀ : CTree} {chd : List CTree}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hd : DropResult (stackLeft ps β) d₀ chd) {c' : CTree} {cs : CForest} {chR : List CTree}
    {cuR : List (Word × List ℕ × List ℕ)} (hR : Pushes (stackRight ps β) (.copy (.cons c' cs)) chR cuR) :
    DropResult ps (.copy (.cons d₀ (.cons c' cs))) (chd ++ chR) := by
  obtain ⟨X', q', cud, hq, hX, hP⟩ := hd
  have hlenβ : ps.length = β.length := hb.length_eq
  have hsr : SideRelF (.cons c' cs) (.cons c' cs) := SideRelF.refl _
  rcases hq with rfl | ⟨N, hN, rfl⟩ | ⟨F, hF, rfl⟩
  · exact ⟨_, ps, _, .inl rfl, .copy _ _ (.cons _ _ _ _ hX hsr), .cons ps X' c' cs β chd chR cud cuR hb hP hR⟩
  · have hNl : (stackLeft ps β).length = N.length := hN.length_eq
    have hpsN : ps.length = N.length := by rw [← hNl, stackLeft_length_cv ps β hlenβ]
    rw [← stackLeft_withNear ps N β hpsN hlenβ] at hP
    rw [← stackRight_withNear ps N β hpsN] at hR
    exact ⟨_, StripStack.withNear ps N, _, .inr (.inl ⟨N, near_of_stackLeft hlenβ hN, rfl⟩),
      .copy _ _ (.cons _ _ _ _ hX hsr), .cons _ X' c' cs β chd chR cud cuR (hb_withNear hb hpsN) hP hR⟩
  · have hFl : (stackLeft ps β).length = F.length := hF.length_eq
    have hβF : β.length = F.length := by rw [← hFl, stackLeft_length_cv ps β hlenβ, hlenβ]
    rw [← stackLeft_blockWithFst ps β F hβF] at hP
    rw [← stackRight_blockWithFst ps β F hβF] at hR
    exact ⟨_, ps, _, .inl rfl, .copy _ _ (.cons _ _ _ _ hX hsr),
      .cons ps X' c' cs _ chd chR cud cuR (hb_blockWithFst hb hF) hP hR⟩

/-- A single child. -/
theorem rebuild_one {ps : StripStack} {c₀ : CTree} {ch : List CTree} (h : DropResult ps c₀ ch) :
    DropResult ps (.copy (.cons c₀ .nil)) ch := by
  obtain ⟨X', q', cu', hq, hX, hP⟩ := h
  exact ⟨_, q', cu', hq, .copy _ _ (.cons _ _ _ _ hX .nil), .one q' X' ch cu' hP⟩

/-- A strip above. -/
theorem rebuild_strip {ps : StripStack} {W : Word} {a b : List ℕ} {c₀ : CTree} {ch : List CTree}
    (ha : a.length = W.length) (hb' : b.length = W.length) (h : DropResult (ps ++ [(W, a, b)]) c₀ ch) : DropResult ps (.strip W a b c₀) ch := by
  obtain ⟨X', q', cu', hq, hX, hP⟩ := h
  rcases hq with rfl | ⟨N, hN, rfl⟩ | ⟨F, hF, rfl⟩
  · exact ⟨_, ps, cu', .inl rfl, .strip W a b a b c₀ X' rfl rfl hX, .strip ps W a b X' ch cu' hP⟩
  · have hl : ps.length + 1 = N.length := by rw [← hN.length_eq]; simp
    rw [withNear_append ps (W, a, b) N hl] at hP
    obtain ⟨hN₁, hN₂⟩ := forall₂_append_split_cv ps hN
    refine ⟨_, StripStack.withNear ps N.dropLast, cu', .inr (.inl ⟨N.dropLast, hN₁, rfl⟩),
      .strip W a b _ b c₀ X' (hN₂.trans ha.symm) rfl hX, .strip _ W _ b X' ch cu' hP⟩
  · have hl : ps.length + 1 = F.length := by rw [← hF.length_eq]; simp
    rw [withFar_append ps (W, a, b) F hl] at hP
    obtain ⟨hF₁, hF₂⟩ := forall₂_append_split_cv' ps hF
    refine ⟨_, StripStack.withFar ps F.dropLast, cu', .inr (.inr ⟨F.dropLast, hF₁, rfl⟩),
      .strip W a b a _ c₀ X' rfl (hF₂.trans hb'.symm) hX, .strip _ W a _ X' ch cu' hP⟩


theorem lengths_of_forall₂_block {ps : List (Word × List ℕ × List ℕ)} {β : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) f => f.length = x.1.length) ps (β.map Prod.fst) ∧
      List.Forall₂ (fun (x : Word × List ℕ × List ℕ) n => n.length = x.1.length) ps
        (β.map fun g => g.2.reverse) := by
  induction hb with
  | nil => exact ⟨.nil, .nil⟩
  | cons h _ ih => exact ⟨.cons h.1 ih.1, .cons (by simp [h.2]) ih.2⟩

theorem forall₂_block_stackRight {ps : List (Word × List ℕ × List ℕ)} {β γ : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hγ : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (stackRight ps β) γ) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps γ := by
  induction hb generalizing γ with
  | nil => cases hγ; exact .nil
  | cons h _ ih =>
    cases hγ with
    | cons k₁ k₂ => exact .cons k₁ (ih k₂)

/-- **The node of the marks**: the normal form of the COPY vertex of the two marks, without them. -/
theorem drop_node {m₁ m₂ : ℕ} (hm : IsMarkPair m₁ m₂) : ∀ (L₁ L₂ : List CTree), L₁ ++ L₂ ≠ [] →
    (∀ c ∈ L₁ ++ L₂, c.NoMarks) → ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂))) ch cu →
    DropResult ps (.copy (CForest.ofList (L₁ ++ L₂))) (ch.filter fun c => !c.isMarkChain)
  | [], L₂, hne, hno, ps, ch, cu, h => by
    obtain ⟨e, L₂', rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hne)
    have hm₁ : m₁ = markOne ∨ m₁ = markTwo := by rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hm₂ : m₂ = markOne ∨ m₂ = markTwo := by rcases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    simp only [List.nil_append, CForest.ofList] at h
    cases h with
    | cons _ _ _ _ β ch₁ ch₂ cu₁ cu₂ hb h₁ h₂ =>
      cases h₁ with
      | leaf =>
        cases h₂ with
        | cons _ _ _ _ γ ch₃ ch₄ cu₃ cu₄ hγ h₃ h₄ =>
          cases h₃ with
          | leaf =>
            have hlenβ : ps.length = β.length := hb.length_eq
            have hlenγ : (stackRight ps β).length = γ.length := hγ.length_eq
            have hγ' := forall₂_block_stackRight hb hγ
            rw [stackRight_stackRight ps β γ hlenβ (by rw [← hlenγ, stackRight_length_cv ps β hlenβ])] at h₄
            have hno' : (CTree.copy (CForest.ofList (e :: L₂'))).NoMarks := by
              constructor <;>
              · simp only [CTree.leaves, CForest.leaves_ofList, List.mem_flatMap, not_exists, not_and]
                intro c hc
                first | exact (hno c (by simpa using hc)).1 | exact (hno c (by simpa using hc)).2
            have hf : ((Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
                (Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄)).filter
                fun c => !c.isMarkChain) = ch₄ := by
              rw [List.filter_cons, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂]
              exact chains_noMarks h₄ hno'
            simp only [List.singleton_append]
            rw [hf]
            exact ⟨_, _, cu₄, .inr (.inl ⟨_, (lengths_of_forall₂_block hγ').2, rfl⟩), SideRel.refl _, h₄⟩
  | d :: L₁', L₂, _, hno, ps, ch, cu, h => by
    have hd : d.NoMarks := hno d List.mem_cons_self
    have hno' : ∀ c ∈ L₁' ++ L₂, c.NoMarks := fun c hc => hno c (List.mem_cons_of_mem _ hc)
    have hm₁ : m₁ = markOne ∨ m₁ = markTwo := by rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hm₂ : m₂ = markOne ∨ m₂ = markTwo := by rcases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show L₁' ++ CTree.leaf m₁ :: CTree.leaf m₂ :: L₂ ≠ [] by simp)
    simp only [List.cons_append, CForest.ofList] at h
    rw [hy, CForest.ofList] at h
    cases h with
    | cons _ _ _ _ β chd chr cud cur hb hd' hr =>
      rw [← CForest.ofList, ← hy] at hr
      rw [List.filter_append, chains_noMarks hd' hd]
      by_cases hne : L₁' ++ L₂ = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hne
        simp only [List.nil_append, CForest.ofList] at hr
        cases hr with
        | cons _ _ _ _ γ ch₃ ch₄ cu₃ cu₄ hγ h₃ h₄ =>
          cases h₃ with
          | leaf =>
            cases h₄ with
            | one _ _ _ _ h₅ =>
              cases h₅ with
              | leaf =>
                have hlenβ : ps.length = β.length := hb.length_eq
                have hf : ([Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁)] ++
                    [Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]).filter
                    (fun c => !c.isMarkChain) = [] := by
                  simp [markChain_stackOn _ hm₁, markChain_stackOn _ hm₂]
                rw [hf, List.append_nil]
                rw [stackLeft_eq_withFar ps β hlenβ] at hd'
                rw [show chd ++ [] = chd from List.append_nil chd]
                show DropResult ps (.copy (.cons d .nil)) chd
                exact ⟨_, _, cud, .inr (.inr ⟨_, (lengths_of_forall₂_block hb).1, rfl⟩), SideRel.refl _,
                  .one _ d chd cud hd'⟩
      · have ih := drop_node hm L₁' L₂ hne hno' hr
        have hne' : CForest.ofList (L₁' ++ L₂) ≠ .nil := by
          obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
          rw [hy]; exact fun h => by cases h
        exact rebuild_right hb hd' hne' ih


/-- **A child holding the marks**: the normal form of its parent without them. -/
theorem drop_child {c : CTree}
    (ihc : ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}, Pushes ps c ch cu →
      DropResult ps c.dropMarks (ch.filter fun c => !c.isMarkChain)) :
    ∀ (L₁ L₂ : List CTree), (∀ c' ∈ L₁ ++ L₂, c'.NoMarks) →
    ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps (.copy (CForest.ofList (L₁ ++ c :: L₂))) ch cu →
    DropResult ps (.copy (CForest.ofList (L₁ ++ c.dropMarks :: L₂))) (ch.filter fun c => !c.isMarkChain)
  | [], [], _, ps, ch, cu, h => by
    simp only [List.nil_append, CForest.ofList] at h ⊢
    cases h with
    | one _ _ _ _ h' => exact rebuild_one (ihc h')
  | [], e :: L₂', hno, ps, ch, cu, h => by
    simp only [List.nil_append, CForest.ofList] at h ⊢
    cases h with
    | cons _ _ _ _ β chc chr cuc cur hb hc hr =>
      have hno' : (CTree.copy (CForest.cons e (CForest.ofList L₂'))).NoMarks := by
        have : CForest.cons e (CForest.ofList L₂') = CForest.ofList (e :: L₂') := rfl
        rw [this]
        constructor <;>
        · simp only [CTree.leaves, CForest.leaves_ofList, List.mem_flatMap, not_exists, not_and]
          intro c' hc'
          first | exact (hno c' (by simpa using hc')).1 | exact (hno c' (by simpa using hc')).2
      rw [List.filter_append, chains_noMarks hr hno']
      exact rebuild_left hb (ihc hc) hr
  | d :: L₁', L₂, hno, ps, ch, cu, h => by
    have hd : d.NoMarks := hno d List.mem_cons_self
    have hno' : ∀ c' ∈ L₁' ++ L₂, c'.NoMarks := fun c' hc' => hno c' (List.mem_cons_of_mem _ hc')
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show L₁' ++ c :: L₂ ≠ [] by simp)
    simp only [List.cons_append, CForest.ofList] at h ⊢
    rw [hy, CForest.ofList] at h
    cases h with
    | cons _ _ _ _ β chd chr cud cur hb hd' hr =>
      rw [← CForest.ofList, ← hy] at hr
      rw [List.filter_append, chains_noMarks hd' hd]
      have ih := drop_child ihc L₁' L₂ hno' hr
      have hne : CForest.ofList (L₁' ++ c.dropMarks :: L₂) ≠ .nil := by
        obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (show L₁' ++ c.dropMarks :: L₂ ≠ [] by simp)
        rw [hz]; exact fun h => by cases h
      exact rebuild_right hb hd' hne ih

/-- **The normal form with the marks dropped** (see the module comment). -/
theorem pushes_dropMarks : ∀ {X : CTree}, MarkPairIn X → ∀ {ps : StripStack} {ch : List CTree}
    {cu : List (Word × List ℕ × List ℕ)}, Pushes ps X ch cu →
    DropResult ps X.dropMarks (ch.filter fun c => !c.isMarkChain)
  | _, .node L₁ L₂ m₁ m₂ hm hne hno, ps, ch, cu, h => by
    show DropResult ps (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).dropMarks) _
    rw [dropMarks_ofList_pair hm L₁ L₂ hno]
    exact drop_node hm L₁ L₂ hne hno h
  | _, .strip W a b c ha hb hc, ps, ch, cu, h => by
    cases h with
    | strip _ _ _ _ _ _ _ h' => exact rebuild_strip ha hb (pushes_dropMarks hc h')
  | _, .child L₁ L₂ c hc hno, ps, ch, cu, h => by
    show DropResult ps (.copy (CForest.ofList (L₁ ++ c :: L₂)).dropMarks) _
    rw [dropMarks_ofList_child hc.not_markLeaf L₁ L₂ hno]
    exact drop_child (fun h' => pushes_dropMarks hc h') L₁ L₂ hno h

end SymPlGH.Decision.Even.Open
