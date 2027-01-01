module

public import SymPlGH.Decision.Even.Open.StateVertCupsVal
public import SymPlGH.Decision.Even.Open.TreeNorm

/-!
# The normal form of a root tree in the state

Section 14 and Theorem 14.10 (the two root COPY trees are made bare
internally): the normal form of a root tree (`Pushes`, one COPY vertex over strip chains) reads the old contour with
one cup block between consecutive chains (`Pushes.contour`), and a normal form with fresh names carrying the letters
of
the cups exists for a letter function with a supply (`CTree.exists_pushes`). Its chains are well formed and read their
letters node by node (`Pushes.chains_ok`); they are strip chains above leaves, or have no leaves, so the normal form of
the root tree of a vertex of a white bigon, rooted at its surviving corner, has the form `CTree.BigonRoot`
(`Pushes.bigonRoot`).

In the state, the normal form replaces the root tree and puts the cups into the white corners of the vertex
(`OState.vertCups`): the step keeps the invariant and the value (`VertCupsData.treeStep`, `StateInv.rootBare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The contour of the normal form -/

/-- The first sides of a stack of strips, outermost first. -/
def stackA (ps : StripStack) : List Item := (ps.flatMap fun x => x.2.1).map Sum.inl

/-- The second sides of a stack of strips, innermost first. -/
def stackB (ps : StripStack) : List Item := (ps.reverse.flatMap fun x => x.2.2).map Sum.inl

/-- The items of a tree stacked on strips are the first strip names, the items of the tree and the
    second strip names. -/
theorem items_stackOn : ∀ (ps : StripStack) (t : CTree), (stackOn ps t).items = stackA ps ++ t.items ++ stackB ps
  | [], t => by simp [stackOn, stackA, stackB]
  | x :: ps, t => by
      simp only [stackOn, CTree.items, items_stackOn ps t, stackA, stackB, List.flatMap_cons, List.reverse_cons,
        List.flatMap_append, List.flatMap_nil, List.append_nil, List.map_append, List.append_assoc]

/-- The first sides of an appended strip stack are appended in order. -/
theorem stackA_append (ps qs : StripStack) : stackA (ps ++ qs) = stackA ps ++ stackA qs := by
  simp [stackA]

/-- The second sides of an appended strip stack are appended in reverse order. -/
theorem stackB_append (ps qs : StripStack) : stackB (ps ++ qs) = stackB qs ++ stackB ps := by
  simp [stackB]

/-- The earlier child keeps the first sides of the stack. -/
theorem stackA_stackLeft {R : Word × List ℕ × List ℕ → List ℕ × List ℕ → Prop} :
    ∀ {ps : StripStack} {block : List (List ℕ × List ℕ)}, List.Forall₂ R ps block →
      stackA (stackLeft ps block) = stackA ps
  | [], [], _ => rfl
  | x :: ps, gp :: gs, .cons _ h => by
      have := stackA_stackLeft h
      simp only [stackLeft, stackA, List.flatMap_cons, List.map_append] at this ⊢
      rw [this]

/-- The earlier child reads the names of the gap on its second sides. -/
theorem stackB_stackLeft {R : Word × List ℕ × List ℕ → List ℕ × List ℕ → Prop} :
    ∀ {ps : StripStack} {block : List (List ℕ × List ℕ)}, List.Forall₂ R ps block →
      stackB (stackLeft ps block) = ((block.map Prod.fst).reverse.flatten).map Sum.inl
  | [], [], _ => rfl
  | x :: ps, gp :: gs, .cons _ h => by
      have := stackB_stackLeft h
      simp only [stackB, stackLeft, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        List.flatten_nil] at this ⊢
      rw [this]

/-- The children after the first read the names of the gap, reversed, on their first sides. -/
theorem stackA_stackRight {R : Word × List ℕ × List ℕ → List ℕ × List ℕ → Prop} :
    ∀ {ps : StripStack} {block : List (List ℕ × List ℕ)}, List.Forall₂ R ps block →
      stackA (stackRight ps block) = ((block.map Prod.snd).reverse.flatten).reverse.map Sum.inl
  | [], [], _ => rfl
  | x :: ps, gp :: gs, .cons _ h => by
      have := stackA_stackRight h
      simp only [stackA, stackRight, List.flatMap_cons, List.map_append, List.map_cons, List.reverse_cons,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.reverse_append] at this ⊢
      rw [this]

/-- The children after the first keep the second sides of the stack. -/
theorem stackB_stackRight {R : Word × List ℕ × List ℕ → List ℕ × List ℕ → Prop} :
    ∀ {ps : StripStack} {block : List (List ℕ × List ℕ)}, List.Forall₂ R ps block →
      stackB (stackRight ps block) = stackB ps
  | [], [], _ => rfl
  | x :: ps, gp :: gs, .cons _ h => by
      have := stackB_stackRight h
      simp only [stackB, stackRight, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append] at this ⊢
      rw [this]

/-- The two sides of the cups of a normal form. -/
def cupPairs (cups : List (Word × List ℕ × List ℕ)) : List (List ℕ × List ℕ) := cups.map fun x => (x.2.1, x.2.2)

/-- The names of the cup pairs are the cup legs. -/
theorem cupNames_cupPairs (cups : List (Word × List ℕ × List ℕ)) : cupNames (cupPairs cups) = cupLegs cups := by
  simp only [cupNames, cupPairs, cupLegs, List.flatMap_map]

/-- The product of the join values of the cup pairs is the value of the cups. -/
theorem prod_joinVal_cupPairs (cups : List (Word × List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    ((cupPairs cups).map fun p => joinVal p.1 p.2 ℓ).prod = cupsVal cups ℓ := by
  simp only [cupPairs, cupsVal, List.map_map, Function.comp_def]

/-- **The contour of the normal form**: between the sides of the stack, the old contour with one cup block, the gap
names `U ++ G.reverse`, between the contents of consecutive chains. -/
theorem Pushes.contour {ps : StripStack} {t : CTree} {chains : List CTree} {cups : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps t chains cups) : ∃ M : List Item, chains.flatMap CTree.items = stackA ps ++ M ++ stackB ps ∧
      CupsIn t.items M (cupPairs cups) := by
  unfold cupPairs
  induction h with
  | leaf ps k => exact ⟨_, by simp [items_stackOn], CupsIn.refl _⟩
  | decoder ps d a => exact ⟨_, by simp [items_stackOn], CupsIn.refl _⟩
  | nil ps => exact ⟨_, by simp [items_stackOn], CupsIn.refl _⟩
  | strip ps S a b c chains cups _ ih =>
      obtain ⟨M, e, hM⟩ := ih
      refine ⟨a.map Sum.inl ++ M ++ b.map Sum.inl, ?_, ?_⟩
      · rw [e, stackA_append, stackB_append]
        simp [stackA, stackB, List.append_assoc]
      · have := ((CupsIn.refl (a.map Sum.inl)).append hM).append (CupsIn.refl (b.map Sum.inl))
        simpa only [CTree.items, List.nil_append, List.append_nil, List.append_assoc] using this
  | one ps c chains cups _ ih =>
      obtain ⟨M, e, hM⟩ := ih
      exact ⟨M, e, by simpa only [CTree.items, CForest.items, List.append_nil] using hM⟩
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
      obtain ⟨M₁, e₁, h₁⟩ := ih₁
      obtain ⟨M₂, e₂, h₂⟩ := ih₂
      rw [stackA_stackLeft hb, stackB_stackLeft hb] at e₁
      rw [stackA_stackRight hb, stackB_stackRight hb] at e₂
      refine ⟨M₁ ++ (((block.map Prod.fst).reverse.flatten ++ ((block.map Prod.snd).reverse.flatten).reverse).map
        Sum.inl ++ M₂), ?_, ?_⟩
      · rw [List.flatMap_append, e₁, e₂]
        simp only [List.map_append, List.append_assoc]
      · have := h₁.append (CupsIn.cup ((block.map Prod.fst).reverse.flatten)
          ((block.map Prod.snd).reverse.flatten) h₂)
        simpa only [CTree.items, CForest.items, List.map_append, List.map_cons, cupBlock] using this

/-! ### A normal form with fresh names -/

section Names

variable {ltr : ℕ → Letter}

/-- **The letters of the cups of a normal form**: the renamed side carries the word, the other side its flips. -/
def CupsLetters (ltr : ℕ → Letter) (cups : List (Word × List ℕ × List ℕ)) : Prop :=
  ∀ x ∈ cups, x.2.1.map ltr = x.1 ∧ x.2.2.map ltr = x.1.map flipLetter

/-- **Names for a gap**: for each strip of the stack, distinct new names carrying its word and its flipped word. -/
theorem exists_block (hf : Supply ltr) (avoid : List ℕ) : ∀ (ps : StripStack) (u : List ℕ), u.Nodup →
    ∃ block : List (List ℕ × List ℕ),
      List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps block ∧
      (u ++ gapLegs block).Nodup ∧ ∀ n ∈ avoid, n ∉ gapLegs block
  | [], u, hu => ⟨[], .nil, by simpa [gapLegs] using hu, by simp [gapLegs]⟩
  | x :: ps, u, hu => by
      obtain ⟨g₁, h₁, a₁, m₁⟩ := hf.allocate avoid x.1 u hu
      obtain ⟨g₂, h₂, a₂, m₂⟩ := hf.allocate avoid (x.1.map flipLetter) (u ++ g₁) h₁
      obtain ⟨block, hb, hnd, ha⟩ := exists_block hf avoid ps (u ++ g₁ ++ g₂) h₂
      refine ⟨(g₁, g₂) :: block, .cons ⟨m₁, m₂⟩ hb,
        by simpa [gapLegs, List.flatMap_cons, List.append_assoc] using hnd, ?_⟩
      intro n hn h
      simp only [gapLegs, List.flatMap_cons, List.mem_append] at h
      rcases h with (h | h) | h
      · exact a₁ n hn h
      · exact a₂ n hn h
      · exact ha n hn h

/-- The cup of a gap carries the letters of its strips. -/
theorem cupBlock_letters {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps block) :
    (cupBlock ps block).2.1.map ltr = (cupBlock ps block).1 ∧
      (cupBlock ps block).2.2.map ltr = (cupBlock ps block).1.map flipLetter := by
  induction hb with
  | nil => simp [cupBlock]
  | @cons x gp ps gs hx _ ih =>
      rw [cupBlock_cons]
      simp only [List.map_append]
      exact ⟨by rw [ih.1, hx.1], by rw [ih.2, hx.2]⟩

mutual
/-- **A normal form with fresh names exists** for a letter function with a supply: the names of its cups are distinct,
new after `u`, outside `avoid`, and carry the letters of the cups. -/
theorem CTree.exists_pushes (hf : Supply ltr) (avoid : List ℕ) : ∀ (t : CTree) (ps : StripStack) (u : List ℕ),
    u.Nodup → ∃ (chains : List CTree) (cups : List (Word × List ℕ × List ℕ)), Pushes ps t chains cups ∧
      (u ++ cupLegs cups).Nodup ∧ (∀ n ∈ avoid, n ∉ cupLegs cups) ∧ CupsLetters ltr cups
  | .leaf k, ps, u, hu => ⟨_, [], .leaf ps k, by simpa [cupLegs] using hu, by simp [cupLegs], by simp [CupsLetters]⟩
  | .decoder d a, ps, u, hu =>
      ⟨_, [], .decoder ps d a, by simpa [cupLegs] using hu, by simp [cupLegs], by simp [CupsLetters]⟩
  | .strip S a b c, ps, u, hu => by
      obtain ⟨chains, cups, h, hnd, ha, hl⟩ := CTree.exists_pushes hf avoid c (ps ++ [(S, a, b)]) u hu
      exact ⟨chains, cups, .strip ps S a b c chains cups h, hnd, ha, hl⟩
  | .copy cs, ps, u, hu => CForest.exists_pushes hf avoid cs ps u hu

/-- A normal form with fresh names exists for a COPY vertex. -/
theorem CForest.exists_pushes (hf : Supply ltr) (avoid : List ℕ) : ∀ (cs : CForest) (ps : StripStack) (u : List ℕ),
    u.Nodup → ∃ (chains : List CTree) (cups : List (Word × List ℕ × List ℕ)), Pushes ps (.copy cs) chains cups ∧
      (u ++ cupLegs cups).Nodup ∧ (∀ n ∈ avoid, n ∉ cupLegs cups) ∧ CupsLetters ltr cups
  | .nil, ps, u, hu => ⟨_, [], .nil ps, by simpa [cupLegs] using hu, by simp [cupLegs], by simp [CupsLetters]⟩
  | .cons c .nil, ps, u, hu => by
      obtain ⟨chains, cups, h, hnd, ha, hl⟩ := CTree.exists_pushes hf avoid c ps u hu
      exact ⟨chains, cups, .one ps c chains cups h, hnd, ha, hl⟩
  | .cons c (.cons c' cs), ps, u, hu => by
      obtain ⟨block, hb, hbnd, hba⟩ := exists_block hf avoid ps u hu
      obtain ⟨chains, cups, h₁, hnd₁, ha₁, hl₁⟩ :=
        CTree.exists_pushes hf avoid c (stackLeft ps block) (u ++ gapLegs block) hbnd
      obtain ⟨chains', cups', h₂, hnd₂, ha₂, hl₂⟩ :=
        CForest.exists_pushes hf avoid (.cons c' cs) (stackRight ps block) (u ++ gapLegs block ++ cupLegs cups) hnd₁
      have hlen : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
          gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block :=
        hb.imp fun {x gp} h => ⟨by rw [← h.1, List.length_map], by rw [← List.length_map (f := flipLetter),
          ← h.2, List.length_map]⟩
      have hperm := perm_gapLegs_cupBlock ps block
      refine ⟨chains ++ chains', cups ++ cupBlock ps block :: cups',
        .cons ps c c' cs block chains chains' cups cups' hlen h₁ h₂, ?_, ?_, ?_⟩
      · rw [cupLegs_append_cons]
        refine (List.Perm.nodup_iff ?_).mp hnd₂
        rw [List.perm_iff_count]
        intro n
        have := hperm.count_eq n
        simp only [List.count_append] at this ⊢
        omega
      · intro n hn h
        rw [cupLegs_append_cons, List.mem_append, List.mem_append] at h
        rcases h with h | h | h
        · exact ha₁ n hn h
        · exact hba n hn (hperm.mem_iff.mpr h)
        · exact ha₂ n hn h
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hl₁ x h
        rcases List.mem_cons.mp h with rfl | h
        · exact cupBlock_letters hb
        · exact hl₂ x h
end

end Names

/-! ### The letters of a tree read node by node -/

section Read

variable (K : StrandKit) in
mutual
/-- **The letters of a tree read node by node**: the first side of every strip carries the dual of its word, the
second side its word, the legs of every decoder its word. -/
def CTree.NodesRead (ltr : ℕ → Letter) : CTree → Prop
  | .copy cs => cs.NodesRead ltr
  | .strip W a b c => a.map ltr = WordNode.dualWord W ∧ b.map ltr = W ∧ c.NodesRead ltr
  | .decoder d a => a.map ltr = K.decWord d
  | .leaf _ => True

/-- The letters of a forest read node by node. -/
def CForest.NodesRead (ltr : ℕ → Letter) : CForest → Prop
  | .nil => True
  | .cons t rest => t.NodesRead ltr ∧ rest.NodesRead ltr
end

variable {K : StrandKit} {letters : List ℕ} (ltr : ℕ → Letter)

/-- The dual word has the length of the word. -/
theorem length_dualWord (W : Word) : (WordNode.dualWord W).length = W.length := by
  rw [dualWord_eq_map_flip, List.length_reverse, List.length_map]

mutual
/-- **The letters of the legs of a well-formed tree are its contour word** exactly when they are read node by node. -/
theorem CTree.nodesRead_iff : ∀ t : CTree, t.WF K letters → (t.legs.map ltr = t.word K ↔ t.NodesRead K ltr)
  | .copy cs, hw => by
      simp only [CTree.legs, CTree.word, CTree.NodesRead]
      exact CForest.nodesRead_iff cs hw
  | .strip W a b c, hw => by
      simp only [CTree.WF] at hw
      obtain ⟨ha, -, -, hc⟩ := hw
      have l₁ : (a.map ltr).length = (WordNode.dualWord W).length := by
        rw [List.length_map, length_dualWord, ha]
      have l₂ : (c.legs.map ltr).length = (c.word K).length := by
        rw [List.length_map, CTree.legs_length letters c hc]
      simp only [CTree.legs, CTree.word, CTree.NodesRead, List.map_append]
      constructor
      · intro h
        obtain ⟨e₁, h'⟩ := List.append_inj h l₁
        obtain ⟨e₂, e₃⟩ := List.append_inj h' l₂
        exact ⟨e₁, e₃, (CTree.nodesRead_iff c hc).mp e₂⟩
      · rintro ⟨e₁, e₃, h'⟩
        rw [e₁, e₃, (CTree.nodesRead_iff c hc).mpr h']
  | .decoder d a, _ => by simp only [CTree.legs, CTree.word, CTree.NodesRead]
  | .leaf _, _ => by simp [CTree.legs, CTree.word, CTree.NodesRead]

/-- The letters of the legs of a well-formed forest are its contour word exactly when they are read node by node. -/
theorem CForest.nodesRead_iff : ∀ cs : CForest, cs.WF K letters →
    (cs.legs.map ltr = cs.word K ↔ cs.NodesRead K ltr)
  | .nil, _ => by simp [CForest.legs, CForest.word, CForest.NodesRead]
  | .cons t rest, hw => by
      simp only [CForest.WF] at hw
      obtain ⟨ht, hr⟩ := hw
      have l : (t.legs.map ltr).length = (t.word K).length := by
        rw [List.length_map, CTree.legs_length letters t ht]
      simp only [CForest.legs, CForest.word, CForest.NodesRead, List.map_append]
      constructor
      · intro h
        obtain ⟨e₁, e₂⟩ := List.append_inj h l
        exact ⟨(CTree.nodesRead_iff t ht).mp e₁, (CForest.nodesRead_iff rest hr).mp e₂⟩
      · rintro ⟨h₁, h₂⟩
        rw [(CTree.nodesRead_iff t ht).mpr h₁, (CForest.nodesRead_iff rest hr).mpr h₂]
end

/-- **The letters of a stack read strip by strip**: each strip carries the dual of its word on its first side and its
word on its second side. -/
def StackRead (ps : StripStack) : Prop := ∀ x ∈ ps, x.2.1.map ltr = WordNode.dualWord x.1 ∧ x.2.2.map ltr = x.1

/-- A stacked tree reads its nodes exactly when the stack and the tree do. -/
theorem nodesRead_stackOn (ps : StripStack) (t : CTree) :
    (stackOn ps t).NodesRead K ltr ↔ StackRead ltr ps ∧ t.NodesRead K ltr := by
  induction ps with
  | nil => simp [stackOn, StackRead]
  | cons x ps ih =>
      simp only [stackOn, CTree.NodesRead, ih, StackRead, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Stacking strips does not change the decoders of a tree. -/
theorem decsIn_stackOn (dl : List ℕ) (ps : StripStack) (t : CTree) : (stackOn ps t).DecsIn dl ↔ t.DecsIn dl := by
  induction ps with
  | nil => rfl
  | cons x ps ih => simpa only [stackOn, CTree.DecsIn] using ih

/-- The forest of a list of trees reads its nodes exactly when every tree does. -/
theorem CForest.nodesRead_ofList : ∀ ts : List CTree,
    (CForest.ofList ts).NodesRead K ltr ↔ ∀ t ∈ ts, t.NodesRead K ltr
  | [] => by simp [CForest.ofList, CForest.NodesRead]
  | t :: ts => by
      simp only [CForest.ofList, CForest.NodesRead, CForest.nodesRead_ofList ts, List.mem_cons, forall_eq_or_imp]

/-- The forest of a list of trees has its decoders in a list exactly when every tree does. -/
theorem CForest.decsIn_ofList (dl : List ℕ) : ∀ ts : List CTree,
    (CForest.ofList ts).DecsIn dl ↔ ∀ t ∈ ts, t.DecsIn dl
  | [] => by simp [CForest.ofList, CForest.DecsIn]
  | t :: ts => by
      simp only [CForest.ofList, CForest.DecsIn, CForest.decsIn_ofList dl ts, List.mem_cons, forall_eq_or_imp]

/-- The stacks on two consecutive children read their letters strip by strip, when the names of the gap carry the
letters of the stack. -/
theorem stackRead_left_right {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps block) (hr : StackRead ltr ps) :
    StackRead ltr (stackLeft ps block) ∧ StackRead ltr (stackRight ps block) := by
  induction hb with
  | nil => simp [stackLeft, stackRight, StackRead]
  | @cons x gp ps gs hx _ ih =>
      have hx' := hr x List.mem_cons_self
      have ih' := ih fun y hy => hr y (List.mem_cons_of_mem x hy)
      rw [stackLeft_cons, stackRight_cons]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hx'.1, hx.1⟩
        · exact ih'.1 y hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · refine ⟨?_, hx'.2⟩
          show gp.2.reverse.map ltr = WordNode.dualWord x.1
          rw [List.map_reverse, hx.2, dualWord_eq_map_flip]
        · exact ih'.2 y hy

/-- The names of a gap carry the letters of its strips when its cup carries the letters of its word. -/
theorem letters_of_cupBlock {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block)
    (h : (cupBlock ps block).2.1.map ltr = (cupBlock ps block).1 ∧
      (cupBlock ps block).2.2.map ltr = (cupBlock ps block).1.map flipLetter) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map ltr = x.1 ∧ gp.2.map ltr = x.1.map flipLetter) ps block := by
  induction hb with
  | nil => exact .nil
  | @cons x gp ps gs hx _ ih =>
      rw [cupBlock_cons] at h
      simp only [List.map_append] at h
      obtain ⟨e₁, e₂⟩ := List.append_inj' h.1 (by rw [List.length_map, hx.1])
      obtain ⟨e₃, e₄⟩ := List.append_inj' h.2 (by rw [List.length_map, List.length_map, hx.2])
      exact .cons ⟨e₂, e₄⟩ (ih ⟨e₁, e₃⟩)

/-- **The chains of a normal form are well formed and read their letters node by node** when the stack and the tree
do and the cups carry their letters. -/
theorem Pushes.chains_ok {dl : List ℕ} {ps : StripStack} {t : CTree} {chains : List CTree}
    {cups : List (Word × List ℕ × List ℕ)} (h : Pushes ps t chains cups) :
    CupsLetters ltr cups → StackWF letters ps → StackRead ltr ps → t.WF K letters → t.NodesRead K ltr →
      t.DecsIn dl → ∀ c ∈ chains, c.WF K letters ∧ c.NodesRead K ltr ∧ c.DecsIn dl := by
  induction h with
  | leaf ps k =>
      intro _ hw hr _ _ _ c hc
      rw [List.mem_singleton.mp hc]
      exact ⟨(wf_stackOn ps _).mpr ⟨hw, trivial⟩, (nodesRead_stackOn ltr ps _).mpr ⟨hr, trivial⟩,
        (decsIn_stackOn dl ps _).mpr trivial⟩
  | decoder ps d a =>
      intro _ hw hr htw htr htd c hc
      rw [List.mem_singleton.mp hc]
      exact ⟨(wf_stackOn ps _).mpr ⟨hw, htw⟩, (nodesRead_stackOn ltr ps _).mpr ⟨hr, htr⟩,
        (decsIn_stackOn dl ps _).mpr htd⟩
  | nil ps =>
      intro _ hw hr htw htr htd c hc
      rw [List.mem_singleton.mp hc]
      exact ⟨(wf_stackOn ps _).mpr ⟨hw, htw⟩, (nodesRead_stackOn ltr ps _).mpr ⟨hr, htr⟩,
        (decsIn_stackOn dl ps _).mpr htd⟩
  | strip ps S a b c chains cups _ ih =>
      intro hl hw hr htw htr htd
      simp only [CTree.WF] at htw
      simp only [CTree.NodesRead] at htr
      simp only [CTree.DecsIn] at htd
      refine ih hl (fun x hx => ?_) (fun x hx => ?_) htw.2.2.2 htr.2.2 htd
      · rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · rw [List.mem_singleton.mp hx]
          exact ⟨htw.1, htw.2.1, htw.2.2.1⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact hr x hx
        · rw [List.mem_singleton.mp hx]
          exact ⟨htr.1, htr.2.1⟩
  | one ps c chains cups _ ih =>
      intro hl hw hr htw htr htd
      simp only [CTree.WF, CForest.WF] at htw
      simp only [CTree.NodesRead, CForest.NodesRead] at htr
      simp only [CTree.DecsIn, CForest.DecsIn] at htd
      exact ih hl hw hr htw.1 htr.1 htd.1
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
      intro hl hw hr htw htr htd
      have hl₁ : CupsLetters ltr cups := fun x hx => hl x (List.mem_append_left _ hx)
      have hl₂ : CupsLetters ltr cups' := fun x hx => hl x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have hblock := letters_of_cupBlock ltr hb (hl _ (List.mem_append_right _ List.mem_cons_self))
      obtain ⟨hwl, hwr⟩ := stackWF_left_right hb hw
      obtain ⟨hrl, hrr⟩ := stackRead_left_right ltr hblock hr
      have htw' : c.WF K letters ∧ (CTree.copy (.cons c' cs)).WF K letters := by
        simp only [CTree.WF, CForest.WF] at htw ⊢
        exact ⟨htw.1, htw.2⟩
      have htr' : c.NodesRead K ltr ∧ (CTree.copy (.cons c' cs)).NodesRead K ltr := by
        simp only [CTree.NodesRead, CForest.NodesRead] at htr ⊢
        exact ⟨htr.1, htr.2⟩
      have htd' : c.DecsIn dl ∧ (CTree.copy (.cons c' cs)).DecsIn dl := by
        simp only [CTree.DecsIn, CForest.DecsIn] at htd ⊢
        exact ⟨htd.1, htd.2⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih₁ hl₁ hwl hrl htw'.1 htr'.1 htd'.1 x hx
      · exact ih₂ hl₂ hwr hrr htw'.2 htr'.2 htd'.2 x hx

end Read

/-! ### The shape of the normal form -/

section Shape

/-- Stacking strips keeps the leaves of a tree. -/
theorem leaves_stackOn (ps : StripStack) (t : CTree) : (stackOn ps t).leaves = t.leaves := by
  induction ps with
  | nil => rfl
  | cons x ps ih => simpa only [stackOn, CTree.leaves] using ih

/-- Strips stacked on a leaf form a chain at that leaf. -/
theorem isChain_stackOn (ps : StripStack) (k : ℕ) : (stackOn ps (.leaf k)).IsChain k := by
  induction ps with
  | nil => exact .leaf
  | cons x ps ih => exact .strip _ _ _ _ ih

/-- **The leaves of the chains of a normal form** are the leaves of the tree, in contour order. -/
theorem Pushes.leaves {ps : StripStack} {t : CTree} {chains : List CTree} {cups : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps t chains cups) : chains.flatMap CTree.leaves = t.leaves := by
  induction h with
  | leaf ps k => simp [leaves_stackOn, CTree.leaves]
  | decoder ps d a => simp [leaves_stackOn, CTree.leaves]
  | nil ps => simp [leaves_stackOn, CTree.leaves, CForest.leaves]
  | strip ps S a b c chains cups _ ih => rw [ih]; rfl
  | one ps c chains cups _ ih => rw [ih]; simp [CTree.leaves, CForest.leaves]
  | cons ps c c' cs block chains chains' cups cups' _ _ _ ih₁ ih₂ =>
      rw [List.flatMap_append, ih₁, ih₂]; rfl

/-- **The chains of a normal form** are chains of strips above one leaf, or have no leaves. -/
theorem Pushes.chain_shape {ps : StripStack} {t : CTree} {chains : List CTree}
    {cups : List (Word × List ℕ × List ℕ)} (h : Pushes ps t chains cups) :
    ∀ c ∈ chains, (∃ k, c.IsChain k ∧ c.leaves = [k]) ∨ c.leaves = [] := by
  induction h with
  | leaf ps k =>
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact .inl ⟨k, isChain_stackOn ps k, by rw [leaves_stackOn]; rfl⟩
  | decoder ps d a =>
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact .inr (by rw [leaves_stackOn]; rfl)
  | nil ps =>
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact .inr (by rw [leaves_stackOn]; rfl)
  | strip ps S a b c chains cups _ ih => exact ih
  | one ps c chains cups _ ih => exact ih
  | cons ps c c' cs block chains chains' cups cups' _ _ _ ih₁ ih₂ =>
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih₁ x hx
      · exact ih₂ x hx

/-- Chains of strips above one leaf or without leaves, whose first leaf is `k`: leafless chains, then the chain above
`k`, then the others. -/
theorem exists_split_chains {chains : List CTree}
    (hs : ∀ c ∈ chains, (∃ k, c.IsChain k ∧ c.leaves = [k]) ∨ c.leaves = []) {k : ℕ} {ks : List ℕ}
    (hl : chains.flatMap CTree.leaves = k :: ks) :
    ∃ (gs : List CTree) (ch : CTree) (rest : List CTree), chains = gs ++ ch :: rest ∧ (∀ g ∈ gs, g.leaves = []) ∧
      ch.IsChain k := by
  induction chains with
  | nil => simp at hl
  | cons c cs ih =>
      rcases hs c List.mem_cons_self with ⟨k', hk', hl'⟩ | hl'
      · simp only [List.flatMap_cons, hl', List.singleton_append, List.cons.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        exact ⟨[], c, cs, rfl, by simp, hk'⟩
      · simp only [List.flatMap_cons, hl', List.nil_append] at hl
        obtain ⟨gs, ch, rest, e, hg, hch⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem c hx)) hl
        refine ⟨c :: gs, ch, rest, by rw [e, List.cons_append], fun g hg' => ?_, hch⟩
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hl'
        · exact hg g hg'

/-- **The normal form of the root tree of a vertex of a white bigon** (Section 14): when the first leaf of
the tree is `k`, its normal form is one COPY vertex over leafless chains, then the chain of strips above the leaf `k`,
then the other chains. -/
theorem Pushes.bigonRoot {ps : StripStack} {t : CTree} {chains : List CTree}
    {cups : List (Word × List ℕ × List ℕ)} (h : Pushes ps t chains cups) {k : ℕ} {ks : List ℕ}
    (hk : t.leaves = k :: ks) : (CTree.copy (CForest.ofList chains)).BigonRoot k := by
  obtain ⟨gs, ch, rest, e, hg, hch⟩ := exists_split_chains h.chain_shape (h.leaves.trans hk)
  exact ⟨gs, ch, rest, by rw [e], hg, hch⟩

end Shape

/-! ### The normal form as a step of the state -/

section Step

variable {D : Type} [Fintype D] [DecidableEq D]
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pre post : List (VRec D)} {r : D} {ds : List D}
  {T : CTree} {chains : List CTree} {cups : List (Word × List ℕ × List ℕ)} {ci' : D → List Item}
  {cx : D → List (List ℕ × List ℕ)}

include inv in
/-- **The first leaf of a root tree** is the name of the first black corner after the root, when the white corner
between them holds only legs. -/
theorem StateInv.leaves_first {v : VRec D} (hv : v ∈ st.verts) {w b : D} {rest : List D}
    (hds : v.ds = w :: b :: rest) (hw : ∀ x ∈ st.seg w, ∃ n, x = Sum.inl n) :
    ∃ ks, v.tree.leaves = st.cname b :: ks := by
  have halt := inv.alt_darts hv
  rw [hds] at halt
  obtain ⟨hwb, hbb, -⟩ := halt
  have hsw : (st.seg w).filterMap Sum.getRight? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨n, rfl⟩ := hw x hx
    rfl
  refine ⟨((rest.map st.cornerItems).flatten).filterMap Sum.getRight?, ?_⟩
  rw [CTree.leaves_eq_items, inv.items v hv, hds]
  simp only [List.map_cons, List.flatten_cons, List.filterMap_append, OState.cornerItems, hwb, hbb]
  simp [hsw]

include inv in
/-- **The normal form of a root tree as a step of the state** (Section 14): the root tree `T` of the vertex is replaced
with the COPY vertex over the chains of a normal form, the names of the cups enter the sum, and the regions gain the
cups (`OState.vertCups`). -/
def VertCupsData.treeStep (laws : KitLaws Kt letters decs)
    (dat : VertCupsData Kt letters decs st pre post r ds T (.copy (CForest.ofList chains)) ci' cx (cupPairs cups))
    (hp : Pushes [] T chains cups) (hl : CupsLetters st.ltr cups)
    (hfr : ∀ e, ∀ n ∈ intervalLegs (st.fringes e), n ∉ cupLegs cups) :
    TreeStep Kt st.frame (st.vertCups pre post r ds (.copy (CForest.ofList chains)) ci' (cupPairs cups)).frame where
  pre := pre
  post := post
  r := r
  ds := ds
  T := T
  T' := .copy (CForest.ofList chains)
  N := cupLegs cups
  G := cupsVal cups
  verts := dat.verts
  verts' := rfl
  blacks' := rfl
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes' := rfl
  corners' := rfl
  legs' := by
    show st.legs ++ cupNames (cupPairs cups) = st.legs ++ cupLegs cups
    rw [cupNames_cupPairs]
  ltr_old := fun _ _ => rfl
  fresh_verts := fun v hv n hn hc => by
    have hv' : v ∈ st.verts := by
      rw [dat.verts]
      rcases List.mem_append.mp hv with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    exact dat.fresh n (inv.tree_legs hv' n hn) (by rw [cupNames_cupPairs]; exact hc)
  fresh_fringes := hfr
  tree := fun κ ℓ hℓ => by
    have hmem := dat.mem
    obtain ⟨hwf, hword, -⟩ := inv.tree_ok _ hmem
    have hwf' : T.WF (Kt.strand (st.C.shore r)) letters := hwf
    have hword' : T.word (Kt.strand (st.C.shore r)) = T.legs.map st.ltr := hword
    have hnd : (cupLegs cups).Nodup := by rw [← cupNames_cupPairs]; exact dat.nodup
    have hfresh : ∀ n ∈ cupLegs cups, n ∉ (stackOn [] T).legs := fun n hn hT =>
      dat.fresh n (inv.tree_legs hmem n hT) (by rw [cupNames_cupPairs]; exact hn)
    have hdims : ∀ x ∈ cups, x.2.1.map (fun n => (st.ltr n).1) = x.1.map Prod.fst ∧
        x.2.2.map (fun n => (st.ltr n).1) = x.1.map Prod.fst := fun x hx => by
      obtain ⟨h₁, h₂⟩ := hl x hx
      refine ⟨?_, ?_⟩
      · calc x.2.1.map (fun n => (st.ltr n).1) = (x.2.1.map st.ltr).map Prod.fst := by
              simp only [List.map_map, Function.comp_def]
          _ = x.1.map Prod.fst := by rw [h₁]
      · calc x.2.2.map (fun n => (st.ltr n).1) = (x.2.2.map st.ltr).map Prod.fst := by
              simp only [List.map_map, Function.comp_def]
          _ = (x.1.map flipLetter).map Prod.fst := by rw [h₂]
          _ = x.1.map Prod.fst := by simp only [List.map_map, Function.comp_def, flipLetter]
    have hsv : (stackOn [] T).SidesValid (Kt.strand (st.C.shore r)).dim ℓ := by
      refine CTree.sidesValid_of_dims st.ltr ℓ T hwf' ?_ fun n hn => hℓ n (inv.tree_legs hmem n hn)
      rw [hword']
      simp only [List.map_map, Function.comp_def]
    exact CTree.val_pushes (K := Kt.strand (st.C.shore r)) (laws.magic (st.C.shore r)) st.ltr hp hwf' hnd hfresh
      hdims _ κ ℓ hsv
  region := fun κ ℓ ℓ' hℓ => by
    have h := dat.region_value inv κ ℓ ℓ' fun n hn => hℓ n (by rw [cupNames_cupPairs] at hn; exact hn)
    rw [prod_joinVal_cupPairs] at h
    exact h

include inv in
/-- **A normal form of the root tree of a vertex, with fresh names, exists in the state**: its names avoid the legs of
the state and the legs of every fringe, carry the letters of the cups, and the new contour is read corner by corner
(`CupsIn.distrib_darts`). -/
theorem StateInv.exists_rootBare (hf : Supply st.ltr) (hv : st.verts = pre ++ ⟨r, ds, T⟩ :: post) :
    ∃ (chains : List CTree) (cups : List (Word × List ℕ × List ℕ)) (ci' : D → List Item)
      (cx : D → List (List ℕ × List ℕ)), Pushes [] T chains cups ∧ CupsLetters st.ltr cups ∧
      VertCupsData Kt letters decs st pre post r ds T (.copy (CForest.ofList chains)) ci' cx (cupPairs cups) ∧
      ∀ e, ∀ n ∈ intervalLegs (st.fringes e), n ∉ cupLegs cups := by
  have hmem : (⟨r, ds, T⟩ : VRec D) ∈ st.verts := by
    rw [hv]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨chains, cups, hp, hnd, havoid, hl⟩ := CTree.exists_pushes hf
    (st.legs ++ (Finset.univ : Finset D).toList.flatMap fun e => intervalLegs (st.fringes e)) T [] []
    List.nodup_nil
  obtain ⟨M, hM, hcups⟩ := hp.contour
  have hM' : (CTree.copy (CForest.ofList chains)).items = M := by
    simpa [CTree.items, CForest.items_ofList, stackA, stackB] using hM
  have hT : T.items = (ds.map st.cornerItems).flatten := inv.items _ hmem
  rw [hT] at hcups
  have hds : ds.Nodup := (List.nodup_cons.mp (inv.vert_nodup hmem)).2
  obtain ⟨ci', cx, hn, hc, hin, hoff⟩ := CupsIn.distrib_darts (black := st.black) (ci := st.cornerItems)
    (cn := st.cname) (fun x hx => by simp [OState.cornerItems, hx]) ds hds (inv.alt_darts hmem) hcups
  obtain ⟨hwf, hword, hdecs⟩ := inv.tree_ok _ hmem
  have hwf' : T.WF (Kt.strand (st.C.shore r)) letters := hwf
  have hread : T.NodesRead (Kt.strand (st.C.shore r)) st.ltr := (CTree.nodesRead_iff st.ltr T hwf').mp hword.symm
  have hch := hp.chains_ok st.ltr hl (fun x hx => by simp at hx) (fun x hx => by simp at hx) hwf' hread hdecs
  have hwfT : (CTree.copy (CForest.ofList chains)).WF (Kt.strand (st.C.shore r)) letters :=
    (CForest.WF_ofList _ chains).mpr fun c hc => (hch c hc).1
  refine ⟨chains, cups, ci', cx, hp, hl, ⟨hv, hM'.trans hn, hc, hin, hoff, ?_, ?_, ?_, ⟨hwfT, ?_, ?_⟩⟩, ?_⟩
  · intro p hp'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
    exact ⟨x.1, (hl x hx).1, (hl x hx).2⟩
  · rw [cupNames_cupPairs]
    simpa using hnd
  · intro n hn h
    rw [cupNames_cupPairs] at h
    exact havoid n (List.mem_append_left _ hn) h
  · exact ((CTree.nodesRead_iff st.ltr _ hwfT).mpr
      ((CForest.nodesRead_ofList st.ltr chains).mpr fun c hc => (hch c hc).2.1)).symm
  · exact (CForest.decsIn_ofList _ chains).mpr fun c hc => (hch c hc).2.2
  · intro e n hn h
    exact havoid n (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hn⟩)) h

end Step

end SymPlGH.Decision.Even.Open
