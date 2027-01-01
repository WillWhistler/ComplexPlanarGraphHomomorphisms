module

public import SymPlGH.Decision.Even.Open.TreePush

/-!
# The normal form of a root tree: one COPY vertex over strip chains

Section 14 (the COPY tree of a live vertex is rooted, and the strip of every internal edge is moved, from the
root outwards, through the branching below it onto the outgoing edges, in their cyclic order, and concatenated
there with their strips; afterwards every internal edge is bare and the tree, read through its bare edges,
gives one colour to all its legs up to their external strips), as one identity of tensors.

* `StripStack`, `stackOn`: a stack of strips (outermost first) above a tree.
* `stackLeft`, `stackRight`, `cupBlock`: at a gap between two consecutive children of a COPY vertex below a stack,
  the stack on the earlier child takes the names `u` as its second sides, the stack on the later child the names `g`
  (reversed) as its first sides, and the gap gains one cup block: its word is the words of the stack, deepest first,
  joining `u_p ⋯ u_1` to `g_p ⋯ g_1` (in the contour `u_p ⋯ u_1` then `g_1` reversed `⋯ g_p` reversed).
* `Pushes`: the derivation of the normal form: chains above the leaves, marks, decoders and empty COPY vertices, in
  contour order, with one cup block at each gap.
* `CTree.SidesValid`, `CTree.sidesValid_of_dims`: the strips of a tree read valid assignments, from the letters of
  its legs.
* `CTree.val_pushes`: the tree with the stack above it is the COPY vertex over the chains times the cups, summed over
  the indices of the names of the cups.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### The letters of a dual word -/

/-- The letters of the dual word are the reversed letters of the word. -/
theorem map_fst_dualWord : ∀ W : Word, (WordNode.dualWord W).map Prod.fst = (W.map Prod.fst).reverse
  | [] => rfl
  | x :: W => by
      have dual : WordNode.dualWord (x :: W) = WordNode.dualWord W ++ [(x.1, !x.2)] := by
        simp [WordNode.dualWord]
      rw [dual, List.map_append, map_fst_dualWord W]
      simp

/-! ### Stacks of strips -/

/-- **A stack of strips** above a tree, outermost first: the word, the first side and the second side of each. -/
abbrev StripStack := List (Word × List ℕ × List ℕ)

/-- The tree with a stack of strips above its root leg. -/
def stackOn : StripStack → CTree → CTree
  | [], t => t
  | x :: ps, t => .strip x.1 x.2.1 x.2.2 (stackOn ps t)

/-- The names of the sides of the strips of a stack. -/
def stackSides (ps : StripStack) : List ℕ := ps.flatMap fun x => x.2.1 ++ x.2.2

/-- The stack on the earlier of two consecutive children: the second side of each strip replaced by the names `u`. -/
def stackLeft : StripStack → List (List ℕ × List ℕ) → StripStack
  | x :: ps, gp :: gs => (x.1, x.2.1, gp.1) :: stackLeft ps gs
  | _, _ => []

/-- The stack on the later of two consecutive children: the first side of each strip replaced by the names `g`,
reversed. -/
def stackRight : StripStack → List (List ℕ × List ℕ) → StripStack
  | x :: ps, gp :: gs => (x.1, gp.2.reverse, x.2.2) :: stackRight ps gs
  | _, _ => []

/-- **The cup block of a gap** below the stack `ps`, from the names `(u, g)` of each strip at the gap: the word of
the stack deepest first, joining the names `u` (deepest first) to the names `g` (deepest first). -/
def cupBlock (ps : StripStack) (block : List (List ℕ × List ℕ)) : Word × List ℕ × List ℕ :=
  ((ps.map Prod.fst).reverse.flatten, (block.map Prod.fst).reverse.flatten, (block.map Prod.snd).reverse.flatten)

/-- The names of a list of cups. -/
def cupLegs (cups : List (Word × List ℕ × List ℕ)) : List ℕ := cups.flatMap fun x => x.2.1 ++ x.2.2

/-- The indicator of a list of cups. -/
def cupsVal (cups : List (Word × List ℕ × List ℕ)) (ℓ : ℕ → ℕ) : ℂ := (cups.map fun x => joinVal x.2.1 x.2.2 ℓ).prod

/-- **The normal form of a root tree** (Section 14): `Pushes ps t chains cups` says that the stack `ps` above `t`,
after every strip moved outward through every COPY vertex below it and every COPY child was flattened, is one COPY
vertex over `chains` (stacks above the leaves, marks, decoders and empty COPY vertices of `t`, in contour order), and
that the gaps between consecutive chains carry the cups `cups`, one block for each gap, in contour order. A COPY
vertex with several children is read as its first child beside the COPY vertex of the others. -/
inductive Pushes : StripStack → CTree → List CTree → List (Word × List ℕ × List ℕ) → Prop
  | leaf (ps : StripStack) (k : ℕ) : Pushes ps (.leaf k) [stackOn ps (.leaf k)] []
  | decoder (ps : StripStack) (d : ℕ) (a : List ℕ) : Pushes ps (.decoder d a) [stackOn ps (.decoder d a)] []
  | nil (ps : StripStack) : Pushes ps (.copy .nil) [stackOn ps (.copy .nil)] []
  | strip (ps : StripStack) (S : Word) (a b : List ℕ) (c : CTree) (chains : List CTree)
      (cups : List (Word × List ℕ × List ℕ)) :
      Pushes (ps ++ [(S, a, b)]) c chains cups → Pushes ps (.strip S a b c) chains cups
  | one (ps : StripStack) (c : CTree) (chains : List CTree) (cups : List (Word × List ℕ × List ℕ)) :
      Pushes ps c chains cups → Pushes ps (.copy (.cons c .nil)) chains cups
  | cons (ps : StripStack) (c c' : CTree) (cs : CForest) (block : List (List ℕ × List ℕ))
      (chains chains' : List CTree) (cups cups' : List (Word × List ℕ × List ℕ)) :
      List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
        gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block →
      Pushes (stackLeft ps block) c chains cups → Pushes (stackRight ps block) (.copy (.cons c' cs)) chains' cups' →
      Pushes ps (.copy (.cons c (.cons c' cs))) (chains ++ chains') (cups ++ cupBlock ps block :: cups')

/-! ### Valid sides -/

mutual
/-- **Every strip of the tree reads valid assignments** of its word on its two sides (the first side reversed). -/
def CTree.SidesValid (dim : ℕ → ℕ) (ℓ : ℕ → ℕ) : CTree → Prop
  | .copy cs => CForest.SidesValid dim ℓ cs
  | .strip W a b c => Valid dim W (a.map ℓ).reverse ∧ Valid dim W (b.map ℓ) ∧ CTree.SidesValid dim ℓ c
  | .decoder _ _ => True
  | .leaf _ => True

/-- Every strip of the forest reads valid assignments. -/
def CForest.SidesValid (dim : ℕ → ℕ) (ℓ : ℕ → ℕ) : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.SidesValid dim ℓ t ∧ CForest.SidesValid dim ℓ rest
end

/-- The strips of a stack read valid assignments. -/
def StackValid (dim : ℕ → ℕ) (ℓ : ℕ → ℕ) (ps : StripStack) : Prop :=
  ∀ x ∈ ps, Valid dim x.1 (x.2.1.map ℓ).reverse ∧ Valid dim x.1 (x.2.2.map ℓ)

mutual
/-- The validity of the sides reads only the legs. -/
theorem CTree.sidesValid_congr (dim : ℕ → ℕ) : ∀ (t : CTree) {ℓ₁ ℓ₂ : ℕ → ℕ}, (∀ n ∈ t.legs, ℓ₁ n = ℓ₂ n) →
    t.SidesValid dim ℓ₁ → t.SidesValid dim ℓ₂
  | .copy cs, _, _, h, hv => by
      simp only [CTree.SidesValid] at hv ⊢
      exact CForest.sidesValid_congr dim cs (by simpa only [CTree.legs] using h) hv
  | .strip W a b c, ℓ₁, ℓ₂, h, hv => by
      simp only [CTree.legs, List.mem_append] at h
      simp only [CTree.SidesValid] at hv ⊢
      have ha : a.map ℓ₁ = a.map ℓ₂ := List.map_congr_left fun n hn => h n (.inl hn)
      have hb : b.map ℓ₁ = b.map ℓ₂ := List.map_congr_left fun n hn => h n (.inr (.inr hn))
      rw [← ha, ← hb]
      exact ⟨hv.1, hv.2.1, CTree.sidesValid_congr dim c (fun n hn => h n (.inr (.inl hn))) hv.2.2⟩
  | .decoder _ _, _, _, _, _ => by simp only [CTree.SidesValid]
  | .leaf _, _, _, _, _ => by simp only [CTree.SidesValid]

/-- The validity of the sides of a forest depends only on the leg assignment at its legs. -/
theorem CForest.sidesValid_congr (dim : ℕ → ℕ) : ∀ (cs : CForest) {ℓ₁ ℓ₂ : ℕ → ℕ}, (∀ n ∈ cs.legs, ℓ₁ n = ℓ₂ n) →
    cs.SidesValid dim ℓ₁ → cs.SidesValid dim ℓ₂
  | .nil, _, _, _, _ => by simp only [CForest.SidesValid]
  | .cons t rest, _, _, h, hv => by
      simp only [CForest.legs, List.mem_append] at h
      simp only [CForest.SidesValid] at hv ⊢
      exact ⟨CTree.sidesValid_congr dim t (fun n hn => h n (.inl hn)) hv.1,
        CForest.sidesValid_congr dim rest (fun n hn => h n (.inr hn)) hv.2⟩
end

section Dims

variable {K : StrandKit} {letters : List ℕ} (ltr : ℕ → Letter) (ℓ : ℕ → ℕ)

mutual
/-- **The sides of the strips are valid** when the letters of the legs of the tree are the letters of its contour word
and the indices are in range. -/
theorem CTree.sidesValid_of_dims : ∀ t : CTree, t.WF K letters →
    t.legs.map (fun n => (ltr n).1) = (t.word K).map Prod.fst → (∀ n ∈ t.legs, ℓ n < K.dim (ltr n).1) →
      t.SidesValid K.dim ℓ
  | .copy cs, hw, hd, hr => by
      simp only [CTree.SidesValid]
      simp only [CTree.WF] at hw
      simp only [CTree.legs, CTree.word] at hd hr
      exact CForest.sidesValid_of_dims cs hw hd hr
  | .strip W a b c, hw, hd, hr => by
      simp only [CTree.WF] at hw
      obtain ⟨ha, hb, _, hc⟩ := hw
      simp only [CTree.legs, CTree.word, List.map_append] at hd
      simp only [CTree.legs, List.mem_append] at hr
      have hla : (a.map fun n => (ltr n).1).length = ((WordNode.dualWord W).map Prod.fst).length := by
        rw [map_fst_dualWord]; simp [ha]
      obtain ⟨da, hd'⟩ := List.append_inj hd hla
      have hlc : (c.legs.map fun n => (ltr n).1).length = ((c.word K).map Prod.fst).length := by
        simp [CTree.legs_length letters c hc]
      obtain ⟨dc, db⟩ := List.append_inj hd' hlc
      simp only [CTree.SidesValid]
      refine ⟨?_, ?_, CTree.sidesValid_of_dims c hc dc fun n hn => hr n (.inr (.inl hn))⟩
      · refine valid_reverse_of_dims K.dim ltr ℓ a W ?_ fun n hn => hr n (.inl hn)
        rw [da, map_fst_dualWord]
      · exact valid_of_dims K.dim ltr ℓ b W db fun n hn => hr n (.inr (.inr hn))
  | .decoder _ _, _, _, _ => by simp only [CTree.SidesValid]
  | .leaf _, _, _, _ => by simp only [CTree.SidesValid]

/-- A well-formed forest whose legs carry its word letters and colours below the dimensions has
    valid sides. -/
theorem CForest.sidesValid_of_dims : ∀ cs : CForest, cs.WF K letters →
    cs.legs.map (fun n => (ltr n).1) = (cs.word K).map Prod.fst → (∀ n ∈ cs.legs, ℓ n < K.dim (ltr n).1) →
      cs.SidesValid K.dim ℓ
  | .nil, _, _, _ => by simp only [CForest.SidesValid]
  | .cons t rest, hw, hd, hr => by
      simp only [CForest.WF] at hw
      simp only [CForest.legs, CForest.word, List.map_append] at hd
      simp only [CForest.legs, List.mem_append] at hr
      have hl : (t.legs.map fun n => (ltr n).1).length = ((t.word K).map Prod.fst).length := by
        simp [CTree.legs_length letters t hw.1]
      obtain ⟨dt, dr⟩ := List.append_inj hd hl
      simp only [CForest.SidesValid]
      exact ⟨CTree.sidesValid_of_dims t hw.1 dt fun n hn => hr n (.inl hn),
        CForest.sidesValid_of_dims rest hw.2 dr fun n hn => hr n (.inr hn)⟩
end

end Dims

/-! ### The legs, the well-formedness and the validity of a stack -/

/-- Stacking a concatenation of stacks is stacking one after the other. -/
theorem stackOn_append (ps qs : StripStack) (t : CTree) : stackOn (ps ++ qs) t = stackOn ps (stackOn qs t) := by
  induction ps with
  | nil => rfl
  | cons x ps ih => simp only [List.cons_append, stackOn, ih]

/-- The sides of a stack with a head are the sides of the head followed by the rest. -/
theorem stackSides_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) :
    stackSides (x :: ps) = x.2.1 ++ x.2.2 ++ stackSides ps := by
  simp only [stackSides, List.flatMap_cons]

/-- The legs of a stacked tree are the sides of the stack and the legs of the tree. -/
theorem mem_legs_stackOn (ps : StripStack) (t : CTree) (n : ℕ) :
    n ∈ (stackOn ps t).legs ↔ n ∈ stackSides ps ∨ n ∈ t.legs := by
  induction ps with
  | nil => simp [stackOn, stackSides]
  | cons x ps ih =>
      simp only [stackOn, CTree.legs, List.mem_append, ih, stackSides_cons]
      tauto

/-- The strips of a stack have sides as long as their words, on words of the listed letters. -/
def StackWF (letters : List ℕ) (ps : StripStack) : Prop :=
  ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length ∧ MagicBlocks.OnWord letters x.1

/-- A stacked tree is well formed exactly when the stack and the tree are. -/
theorem wf_stackOn {K : StrandKit} {letters : List ℕ} (ps : StripStack) (t : CTree) :
    (stackOn ps t).WF K letters ↔ StackWF letters ps ∧ t.WF K letters := by
  induction ps with
  | nil => simp [stackOn, StackWF]
  | cons x ps ih =>
      simp only [stackOn, CTree.WF, ih, StackWF, List.mem_cons, forall_eq_or_imp]
      tauto

/-- The sides of a stacked tree are valid exactly when the stack and the tree are. -/
theorem sidesValid_stackOn (dim : ℕ → ℕ) (ℓ : ℕ → ℕ) (ps : StripStack) (t : CTree) :
    (stackOn ps t).SidesValid dim ℓ ↔ StackValid dim ℓ ps ∧ t.SidesValid dim ℓ := by
  induction ps with
  | nil => simp [stackOn, StackValid]
  | cons x ps ih =>
      simp only [stackOn, CTree.SidesValid, ih, StackValid, List.mem_cons, forall_eq_or_imp]
      tauto

/-! ### The value of a stack -/

/-- **The tensor of a stack of strips** above a tensor `F` of the colour of its lowest leg. -/
def stackVal (K : StrandKit) : StripStack → (ℕ → ℂ) → ℕ → (ℕ → ℕ) → ℂ
  | [], F, p, _ => F p
  | x :: ps, F, p, ℓ =>
      ∑ i : Fin K.q, wordBlock K.q K.pass x.1 p i.val (x.2.1.map ℓ).reverse (x.2.2.map ℓ) * stackVal K ps F i.val ℓ

/-- The value of a stacked tree is the stack value applied to the values of the tree. -/
theorem val_stackOn {K : StrandKit} (ps : StripStack) (t : CTree) (κ ℓ : ℕ → ℕ) :
    ∀ p, (stackOn ps t).val K p κ ℓ = stackVal K ps (fun i => t.val K i κ ℓ) p ℓ := by
  induction ps with
  | nil => intro p; rfl
  | cons x ps ih => intro p; simp only [stackOn, CTree.val, stackVal, ih]

/-- The value of a stack depends only on the leg assignment at its sides. -/
theorem stackVal_congr_legs {K : StrandKit} (F : ℕ → ℂ) : ∀ (ps : StripStack) (p : ℕ) {ℓ₁ ℓ₂ : ℕ → ℕ},
    (∀ n ∈ stackSides ps, ℓ₁ n = ℓ₂ n) → stackVal K ps F p ℓ₁ = stackVal K ps F p ℓ₂
  | [], _, _, _, _ => rfl
  | x :: ps, p, ℓ₁, ℓ₂, h => by
      simp only [stackSides_cons, List.mem_append] at h
      simp only [stackVal]
      have ha : x.2.1.map ℓ₁ = x.2.1.map ℓ₂ := List.map_congr_left fun n hn => h n (.inl (.inl hn))
      have hb : x.2.2.map ℓ₁ = x.2.2.map ℓ₂ := List.map_congr_left fun n hn => h n (.inl (.inr hn))
      rw [ha, hb]
      exact Finset.sum_congr rfl fun i _ => by
        rw [stackVal_congr_legs F ps i.val fun n hn => h n (.inr hn)]

/-! ### The two stacks at a gap -/

section Gap

variable {R : (Word × List ℕ × List ℕ) → (List ℕ × List ℕ) → Prop}

/-- The left part of a stack with a new top is the top with its first cup names followed by the
    left part of the rest. -/
theorem stackLeft_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) (gp : List ℕ × List ℕ)
    (gs : List (List ℕ × List ℕ)) : stackLeft (x :: ps) (gp :: gs) = (x.1, x.2.1, gp.1) :: stackLeft ps gs := rfl

/-- The right part of a stack with a new top is the top with its reversed second cup names followed
    by the right part of the rest. -/
theorem stackRight_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) (gp : List ℕ × List ℕ)
    (gs : List (List ℕ × List ℕ)) :
    stackRight (x :: ps) (gp :: gs) = (x.1, gp.2.reverse, x.2.2) :: stackRight ps gs := rfl

/-- The sides of the left stack are sides of the stack or gap legs. -/
theorem mem_stackSides_left {ps : StripStack} {block : List (List ℕ × List ℕ)} (h : List.Forall₂ R ps block)
    {n : ℕ} (hn : n ∈ stackSides (stackLeft ps block)) : n ∈ stackSides ps ∨ n ∈ gapLegs block := by
  induction h with
  | nil => simp [stackLeft, stackSides] at hn
  | @cons x gp ps gs _ _ ih =>
      rw [stackLeft_cons, stackSides_cons] at hn
      simp only [List.mem_append] at hn
      rw [stackSides_cons, gapLegs_cons]
      simp only [List.mem_append]
      rcases hn with (hn | hn) | hn
      · exact .inl (.inl (.inl hn))
      · exact .inr (.inl hn)
      · rcases ih hn with h' | h'
        · exact .inl (.inr h')
        · exact .inr (.inr (.inr h'))

/-- The sides of the right stack are sides of the stack or gap legs. -/
theorem mem_stackSides_right {ps : StripStack} {block : List (List ℕ × List ℕ)} (h : List.Forall₂ R ps block)
    {n : ℕ} (hn : n ∈ stackSides (stackRight ps block)) : n ∈ stackSides ps ∨ n ∈ gapLegs block := by
  induction h with
  | nil => simp [stackRight, stackSides] at hn
  | @cons x gp ps gs _ _ ih =>
      rw [stackRight_cons, stackSides_cons] at hn
      simp only [List.mem_append, List.mem_reverse] at hn
      rw [stackSides_cons, gapLegs_cons]
      simp only [List.mem_append]
      rcases hn with (hn | hn) | hn
      · exact .inr (.inr (.inl hn))
      · exact .inl (.inl (.inr hn))
      · rcases ih hn with h' | h'
        · exact .inl (.inr h')
        · exact .inr (.inr (.inr h'))

/-- A well-formed stack with matching cup names has well-formed left and right parts. -/
theorem stackWF_left_right {letters : List ℕ} {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps block) (hw : StackWF letters ps) :
    StackWF letters (stackLeft ps block) ∧ StackWF letters (stackRight ps block) := by
  induction h with
  | nil => simp [stackLeft, stackRight, StackWF]
  | @cons x gp ps gs hx _ ih =>
      have hx' := hw x List.mem_cons_self
      have ih' := ih fun y hy => hw y (List.mem_cons_of_mem x hy)
      rw [stackLeft_cons, stackRight_cons]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hx'.1, hx.1, hx'.2.2⟩
        · exact ih'.1 y hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨by simp [hx.2], hx'.2.1, hx'.2.2⟩
        · exact ih'.2 y hy

/-- Valid gaps matching a valid stack give valid left and right stacks. -/
theorem stackValid_left_right (dim : ℕ → ℕ) (ltr : ℕ → Letter) {ℓ ℓ₁ : ℕ → ℕ} {ps : StripStack}
    {block : List (List ℕ × List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map (fun n => (ltr n).1) = x.1.map Prod.fst ∧ gp.2.map (fun n => (ltr n).1) = x.1.map Prod.fst) ps block)
    (hv : StackValid dim ℓ ps) (hr : ∀ n ∈ gapLegs block, ℓ₁ n < dim (ltr n).1)
    (he : ∀ n ∈ stackSides ps, ℓ₁ n = ℓ n) :
    StackValid dim ℓ₁ (stackLeft ps block) ∧ StackValid dim ℓ₁ (stackRight ps block) := by
  induction h with
  | nil => simp [stackLeft, stackRight, StackValid]
  | @cons x gp ps gs hx _ ih =>
      have hx' := hv x List.mem_cons_self
      have ha : x.2.1.map ℓ₁ = x.2.1.map ℓ := List.map_congr_left fun n hn =>
        he n (by rw [stackSides_cons]; exact List.mem_append_left _ (List.mem_append_left _ hn))
      have hb : x.2.2.map ℓ₁ = x.2.2.map ℓ := List.map_congr_left fun n hn =>
        he n (by rw [stackSides_cons]; exact List.mem_append_left _ (List.mem_append_right _ hn))
      have hu : Valid dim x.1 (gp.1.map ℓ₁) := valid_of_dims dim ltr ℓ₁ gp.1 x.1 hx.1 fun n hn =>
        hr n (by rw [gapLegs_cons]; exact List.mem_append_left _ hn)
      have hg : Valid dim x.1 (gp.2.map ℓ₁) := valid_of_dims dim ltr ℓ₁ gp.2 x.1 hx.2 fun n hn =>
        hr n (by rw [gapLegs_cons]; exact List.mem_append_right _ (List.mem_append_left _ hn))
      have ih' := ih (fun y hy => hv y (List.mem_cons_of_mem x hy))
        (fun n hn => hr n (by rw [gapLegs_cons]; exact List.mem_append_right _ (List.mem_append_right _ hn)))
        (fun n hn => he n (by rw [stackSides_cons]; exact List.mem_append_right _ hn))
      rw [stackLeft_cons, stackRight_cons]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨by rw [ha]; exact hx'.1, hu⟩
        · exact ih'.1 y hy
      · rcases List.mem_cons.mp hy with rfl | hy
        · refine ⟨?_, by rw [hb]; exact hx'.2⟩
          simp only [List.map_reverse, List.reverse_reverse]
          exact hg
        · exact ih'.2 y hy

end Gap

/-! ### A stack of strips above two factors -/

section PushPair

variable {K : StrandKit} {letters : List ℕ} (M : MagicBlocks K.dim letters K.q K.pass) (ltr : ℕ → Letter)

include M in
/-- **A stack of strips above two factors of a COPY vertex** (Section 14, strip after strip from the deepest): the stack
`ps` above `X(i) Y(i)` is the stack with second sides `u` above `X` beside the stack with first sides `g` above `Y`,
summed over the indices of the names of the gap against the cups joining `u` to `g`. -/
theorem stackVal_push_pair {ps : StripStack} {block : List (List ℕ × List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map (fun n => (ltr n).1) = x.1.map Prod.fst ∧ gp.2.map (fun n => (ltr n).1) = x.1.map Prod.fst) ps block) :
    (∀ x ∈ ps, MagicBlocks.OnWord letters x.1) → (gapLegs block).Nodup → (∀ n ∈ gapLegs block, n ∉ stackSides ps) →
    ∀ (X Y : ℕ → ℂ) (p : ℕ) (ℓ : ℕ → ℕ), StackValid K.dim ℓ ps →
      stackVal K ps (fun i => X i * Y i) p ℓ =
        sumVars (fun n => K.dim (ltr n).1) (gapLegs block)
          (fun ℓ' => stackVal K (stackLeft ps block) X p ℓ' * stackVal K (stackRight ps block) Y p ℓ' *
            gapCups block ℓ') ℓ := by
  induction h with
  | nil =>
      intro _ _ _ X Y p ℓ _
      simp [stackVal, stackLeft, stackRight, gapLegs, gapCups, sumVars]
  | @cons x gp ps gs hx hgs ih =>
      intro hold hnd hfresh X Y p ℓ hv
      obtain ⟨S, a, b⟩ := x
      obtain ⟨u, g⟩ := gp
      simp only at hx
      -- the names
      have hnd' : (u ++ (g ++ gapLegs gs)).Nodup := by simpa only [gapLegs_cons] using hnd
      have ndu : u.Nodup := (List.nodup_append.mp hnd').1
      have ndg : g.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).1
      have ndr : (gapLegs gs).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).2.1
      have dug : ∀ n ∈ u, n ∉ g := fun n hn hn' =>
        (List.nodup_append.mp hnd').2.2 n hn n (List.mem_append_left _ hn') rfl
      have dur : ∀ n ∈ u, n ∉ gapLegs gs := fun n hn hn' =>
        (List.nodup_append.mp hnd').2.2 n hn n (List.mem_append_right _ hn') rfl
      have dgr : ∀ n ∈ g, n ∉ gapLegs gs := fun n hn hn' =>
        (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).2.2 n hn n hn' rfl
      have memu : ∀ n ∈ u, n ∈ gapLegs ((u, g) :: gs) := fun n hn => by
        rw [gapLegs_cons]; exact List.mem_append_left _ hn
      have memg : ∀ n ∈ g, n ∈ gapLegs ((u, g) :: gs) := fun n hn => by
        rw [gapLegs_cons]; exact List.mem_append_right _ (List.mem_append_left _ hn)
      have memr : ∀ n ∈ gapLegs gs, n ∈ gapLegs ((u, g) :: gs) := fun n hn => by
        rw [gapLegs_cons]; exact List.mem_append_right _ (List.mem_append_right _ hn)
      have sidesOut : ∀ n ∈ stackSides ((S, a, b) :: ps), n ∉ u ∧ n ∉ g ∧ n ∉ gapLegs gs := fun n hn =>
        ⟨fun h' => hfresh n (memu n h') hn, fun h' => hfresh n (memg n h') hn, fun h' => hfresh n (memr n h') hn⟩
      have memA : ∀ n ∈ a, n ∈ stackSides ((S, a, b) :: ps) := fun n hn => by
        rw [stackSides_cons]; exact List.mem_append_left _ (List.mem_append_left _ hn)
      have memB : ∀ n ∈ b, n ∈ stackSides ((S, a, b) :: ps) := fun n hn => by
        rw [stackSides_cons]; exact List.mem_append_left _ (List.mem_append_right _ hn)
      have memP : ∀ n ∈ stackSides ps, n ∈ stackSides ((S, a, b) :: ps) := fun n hn => by
        rw [stackSides_cons]; exact List.mem_append_right _ hn
      have lu : u.length = S.length := length_eq_of_dims ltr hx.1
      have lg : g.length = S.length := length_eq_of_dims ltr hx.2
      have hS : MagicBlocks.OnWord letters S := hold (S, a, b) List.mem_cons_self
      have vA : Valid K.dim S (a.map ℓ).reverse := (hv (S, a, b) List.mem_cons_self).1
      have vB : Valid K.dim S (b.map ℓ) := (hv (S, a, b) List.mem_cons_self).2
      -- the sides of the later stacks avoid the names of the first gap
      have sideL : ∀ n ∈ stackSides (stackLeft ps gs), n ∉ u ∧ n ∉ g := fun n hn => by
        rcases mem_stackSides_left hgs hn with h' | h'
        · exact ⟨(sidesOut n (memP n h')).1, (sidesOut n (memP n h')).2.1⟩
        · exact ⟨fun hu => dur n hu h', fun hg => dgr n hg h'⟩
      have sideR : ∀ n ∈ stackSides (stackRight ps gs), n ∉ u ∧ n ∉ g := fun n hn => by
        rcases mem_stackSides_right hgs hn with h' | h'
        · exact ⟨(sidesOut n (memP n h')).1, (sidesOut n (memP n h')).2.1⟩
        · exact ⟨fun hu => dur n hu h', fun hg => dgr n hg h'⟩
      have ih' := ih (fun y hy => hold y (List.mem_cons_of_mem _ hy)) ndr
        (fun n hn hn' => hfresh n (memr n hn) (memP n hn'))
      -- the left side, the inner stacks summed first
      have lhs : stackVal K ((S, a, b) :: ps) (fun i => X i * Y i) p ℓ =
          sumVars (fun n => K.dim (ltr n).1) (gapLegs gs) (fun ℓ₁ =>
            ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val (a.map ℓ).reverse (b.map ℓ) *
              (stackVal K (stackLeft ps gs) X i.val ℓ₁ * stackVal K (stackRight ps gs) Y i.val ℓ₁ *
                gapCups gs ℓ₁)) ℓ := by
        simp only [stackVal]
        rw [sumVars_fin_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih' X Y i.val ℓ fun y hy => hv y (List.mem_cons_of_mem _ hy), sumVars_mul_left]
      -- the right side, the names of the later gaps summed first
      have hperm : (gapLegs ((u, g) :: gs)).Perm (gapLegs gs ++ (u ++ g)) := by
        rw [gapLegs_cons, ← List.append_assoc]; exact List.perm_append_comm
      rw [lhs, sumVars_perm _ hperm hnd, sumVars_append]
      refine sumVars_congr_on _ (gapLegs gs) _ _ ℓ fun ℓ₁ hv₁ => ?_
      -- at the indices `ℓ₁` of the later gaps
      have e₁ : ∀ n, n ∉ gapLegs gs → ℓ₁ n = ℓ n := hv₁.2
      have hA₁ : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ u → n ∉ g → ℓ' n = ℓ₁ n) → a.map ℓ' = a.map ℓ := fun ℓ' h' =>
        List.map_congr_left fun n hn => (h' n (sidesOut n (memA n hn)).1 (sidesOut n (memA n hn)).2.1).trans
          (e₁ n (sidesOut n (memA n hn)).2.2)
      have hB₁ : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ u → n ∉ g → ℓ' n = ℓ₁ n) → b.map ℓ' = b.map ℓ := fun ℓ' h' =>
        List.map_congr_left fun n hn => (h' n (sidesOut n (memB n hn)).1 (sidesOut n (memB n hn)).2.1).trans
          (e₁ n (sidesOut n (memB n hn)).2.2)
      have hX₁ : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ u → n ∉ g → ℓ' n = ℓ₁ n) → ∀ i,
          stackVal K (stackLeft ps gs) X i ℓ' = stackVal K (stackLeft ps gs) X i ℓ₁ := fun ℓ' h' i =>
        stackVal_congr_legs X _ i fun n hn => h' n (sideL n hn).1 (sideL n hn).2
      have hY₁ : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ u → n ∉ g → ℓ' n = ℓ₁ n) → ∀ i,
          stackVal K (stackRight ps gs) Y i ℓ' = stackVal K (stackRight ps gs) Y i ℓ₁ := fun ℓ' h' i =>
        stackVal_congr_legs Y _ i fun n hn => h' n (sideR n hn).1 (sideR n hn).2
      have hC₁ : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ u → n ∉ g → ℓ' n = ℓ₁ n) → gapCups gs ℓ' = gapCups gs ℓ₁ := fun ℓ' h' =>
        gapCups_congr gs fun n hn => h' n (fun hu => dur n hu hn) (fun hg => dgr n hg hn)
      -- the left side at `ℓ₁`: the strip of `S` above the two factors
      have left₁ : ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val (a.map ℓ).reverse (b.map ℓ) *
          (stackVal K (stackLeft ps gs) X i.val ℓ₁ * stackVal K (stackRight ps gs) Y i.val ℓ₁ * gapCups gs ℓ₁) =
          gapCups gs ℓ₁ * sumOver K.dim S (fun m =>
            (∑ i : Fin K.q, wordBlock K.q K.pass S p i.val (a.map ℓ).reverse m *
              stackVal K (stackLeft ps gs) X i.val ℓ₁) *
            ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val m (b.map ℓ) *
              stackVal K (stackRight ps gs) Y i.val ℓ₁) := by
        rw [← sum_push_pair M S hS p _ _ vA vB (fun i => stackVal K (stackLeft ps gs) X i ℓ₁)
          (fun i => stackVal K (stackRight ps gs) Y i ℓ₁), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [left₁]
      -- the right side at `ℓ₁`: the two sums over the names of the first gap
      rw [sumVars_append]
      have inner : ∀ ℓ₂ : ℕ → ℕ, Visits (fun n => K.dim (ltr n).1) u ℓ₁ ℓ₂ →
          sumVars (fun n => K.dim (ltr n).1) g (fun ℓ' =>
            stackVal K (stackLeft ((S, a, b) :: ps) ((u, g) :: gs)) X p ℓ' *
              stackVal K (stackRight ((S, a, b) :: ps) ((u, g) :: gs)) Y p ℓ' *
                gapCups ((u, g) :: gs) ℓ') ℓ₂ =
            gapCups gs ℓ₁ *
              ((∑ i : Fin K.q, wordBlock K.q K.pass S p i.val (a.map ℓ).reverse (u.map ℓ₂) *
                stackVal K (stackLeft ps gs) X i.val ℓ₁) *
              ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val (u.map ℓ₂) (b.map ℓ) *
                stackVal K (stackRight ps gs) Y i.val ℓ₁) := by
        intro ℓ₂ hv₂
        rw [sumVars_eq_sumOver K.dim ltr g, sumOver_eq_of_fst K.dim (g.map ltr) S
          (by rw [List.map_map]; exact hx.2)]
        have key : ∀ l, Valid K.dim S l →
            stackVal K (stackLeft ((S, a, b) :: ps) ((u, g) :: gs)) X p (assign ℓ₂ g l) *
              stackVal K (stackRight ((S, a, b) :: ps) ((u, g) :: gs)) Y p (assign ℓ₂ g l) *
                gapCups ((u, g) :: gs) (assign ℓ₂ g l) =
            (if u.map ℓ₂ = l then 1 else 0) * (gapCups gs ℓ₁ *
              ((∑ i : Fin K.q, wordBlock K.q K.pass S p i.val (a.map ℓ).reverse (u.map ℓ₂) *
                stackVal K (stackLeft ps gs) X i.val ℓ₁) *
              ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val l (b.map ℓ) *
                stackVal K (stackRight ps gs) Y i.val ℓ₁)) := by
          intro l vl
          have hl : l.length = g.length := by rw [← vl.length_eq, lg]
          set ℓ₃ := assign ℓ₂ g l with hℓ₃
          have h₃ : ∀ n, n ∉ u → n ∉ g → ℓ₃ n = ℓ₁ n := fun n hu hg =>
            (assign_of_not_mem ℓ₂ g l hg).trans (hv₂.2 n hu)
          have hgl : g.map ℓ₃ = l := map_assign ℓ₂ g l ndg hl
          have hul : u.map ℓ₃ = u.map ℓ₂ := List.map_congr_left fun n hn => assign_of_not_mem ℓ₂ g l (dug n hn)
          rw [stackLeft_cons, stackRight_cons, gapCups_cons]
          simp only [stackVal, List.map_reverse, List.reverse_reverse]
          rw [hA₁ ℓ₃ h₃, hB₁ ℓ₃ h₃, hC₁ ℓ₃ h₃, hul, hgl]
          simp only [hX₁ ℓ₃ h₃, hY₁ ℓ₃ h₃, joinVal, hul, hgl]
          split_ifs <;> ring
        rw [sumOver_congr K.dim S key]
        rw [MagicBlocks.sumOver_delta K.dim S (u.map ℓ₂) (valid_of_dims K.dim ltr ℓ₂ u S hx.1 hv₂.1)]
      rw [sumVars_congr_on _ u _ _ ℓ₁ inner]
      rw [sumVars_eq_sumOver K.dim ltr u, sumOver_eq_of_fst K.dim (u.map ltr) S (by rw [List.map_map]; exact hx.1),
        ← sumOver_mul_left]
      refine sumOver_congr K.dim S fun m vm => ?_
      have hm : m.length = u.length := by rw [← vm.length_eq, lu]
      rw [map_assign ℓ₁ u m ndu hm]

end PushPair

/-! ### The cup block of a gap -/

/-- The cup block of a stack with a new top adds the cups of the top. -/
theorem cupBlock_cons (x : Word × List ℕ × List ℕ) (ps : StripStack) (gp : List ℕ × List ℕ)
    (gs : List (List ℕ × List ℕ)) :
    cupBlock (x :: ps) (gp :: gs) =
      ((cupBlock ps gs).1 ++ x.1, (cupBlock ps gs).2.1 ++ gp.1, (cupBlock ps gs).2.2 ++ gp.2) := by
  simp [cupBlock, List.flatten_append]

/-- The count of a name in the gap legs is its count in the first and second sides. -/
theorem count_gapLegs (gs : List (List ℕ × List ℕ)) (n : ℕ) :
    (gapLegs gs).count n = ((gs.map Prod.fst).reverse.flatten).count n + ((gs.map Prod.snd).reverse.flatten).count n := by
  induction gs with
  | nil => simp [gapLegs]
  | cons gp gs ih =>
      rw [gapLegs_cons]
      simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.count_append, ih]
      ring

/-- The names of the gap are the names of its cup block. -/
theorem perm_gapLegs_cupBlock (ps : StripStack) (gs : List (List ℕ × List ℕ)) :
    (gapLegs gs).Perm ((cupBlock ps gs).2.1 ++ (cupBlock ps gs).2.2) := by
  rw [List.perm_iff_count]
  intro n
  rw [count_gapLegs, List.count_append]
  rfl


/-- The two sides of a cup block have the length of its word. -/
theorem cupBlock_lengths {ps : StripStack} {gs : List (List ℕ × List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps gs) :
    (cupBlock ps gs).2.1.length = (cupBlock ps gs).1.length ∧ (cupBlock ps gs).2.2.length = (cupBlock ps gs).1.length := by
  induction h with
  | nil => simp [cupBlock]
  | @cons x gp ps gs hx _ ih =>
      rw [cupBlock_cons]
      simp only [List.length_append]
      exact ⟨by rw [ih.1, hx.1], by rw [ih.2, hx.2]⟩

/-- **The cups of a gap are the one cup of its block.** -/
theorem gapCups_eq_cupBlock {ps : StripStack} {gs : List (List ℕ × List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps gs) (ℓ : ℕ → ℕ) :
    gapCups gs ℓ = joinVal (cupBlock ps gs).2.1 (cupBlock ps gs).2.2 ℓ := by
  induction h with
  | nil => simp [gapCups, cupBlock, joinVal]
  | @cons x gp ps gs hx hgs ih =>
      rw [gapCups_cons, ih, cupBlock_cons]
      have hl := cupBlock_lengths hgs
      have hl' : ((cupBlock ps gs).2.1.map ℓ).length = ((cupBlock ps gs).2.2.map ℓ).length := by
        simp [hl.1, hl.2]
      simp only [joinVal, List.map_append]
      by_cases e₁ : gp.1.map ℓ = gp.2.map ℓ
      · by_cases e₂ : (cupBlock ps gs).2.1.map ℓ = (cupBlock ps gs).2.2.map ℓ
        · simp [e₁, e₂]
        · have : ¬((cupBlock ps gs).2.1.map ℓ ++ gp.1.map ℓ = (cupBlock ps gs).2.2.map ℓ ++ gp.2.map ℓ) :=
            fun e => e₂ (List.append_inj e hl').1
          simp [e₂, this]
      · have : ¬((cupBlock ps gs).2.1.map ℓ ++ gp.1.map ℓ = (cupBlock ps gs).2.2.map ℓ ++ gp.2.map ℓ) :=
          fun e => e₁ (List.append_inj e hl').2
        simp [e₁, this]

/-- **The letters of a cup block give the letters of each strip of the gap.** -/
theorem dims_of_cupBlock (ltr : ℕ → Letter) {ps : StripStack} {gs : List (List ℕ × List ℕ)}
    (h : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps gs)
    (hu : (cupBlock ps gs).2.1.map (fun n => (ltr n).1) = (cupBlock ps gs).1.map Prod.fst)
    (hg : (cupBlock ps gs).2.2.map (fun n => (ltr n).1) = (cupBlock ps gs).1.map Prod.fst) :
    List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.map (fun n => (ltr n).1) = x.1.map Prod.fst ∧ gp.2.map (fun n => (ltr n).1) = x.1.map Prod.fst) ps gs := by
  induction h with
  | nil => exact .nil
  | @cons x gp ps gs hx hgs ih =>
      rw [cupBlock_cons] at hu hg
      simp only [List.map_append] at hu hg
      have hl := cupBlock_lengths hgs
      obtain ⟨u₁, u₂⟩ := List.append_inj hu (by simp [hl.1])
      obtain ⟨g₁, g₂⟩ := List.append_inj hg (by simp [hl.2])
      exact .cons ⟨u₂, g₂⟩ (ih u₁ g₁)

/-! ### Sums over two disjoint lists of names -/

/-- A sum does not depend on the base outside the names that the integrand reads. -/
theorem sumVars_base_congr (rng : ℕ → ℕ) (Z : List ℕ) (G : (ℕ → ℕ) → ℂ)
    (hG : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ Z → ℓ₁ n = ℓ₂ n) → G ℓ₁ = G ℓ₂) :
    ∀ (N : List ℕ) (b₁ b₂ : ℕ → ℕ), (∀ n ∈ N, n ∉ Z) → (∀ n, n ∉ Z → b₁ n = b₂ n) →
      sumVars rng N G b₁ = sumVars rng N G b₂
  | [], b₁, b₂, _, hb => hG b₁ b₂ hb
  | n :: N, b₁, b₂, hN, hb => by
      simp only [sumVars]
      refine Finset.sum_congr rfl fun a _ => sumVars_base_congr rng Z G hG N _ _
        (fun m hm => hN m (List.mem_cons_of_mem n hm)) fun m hm => ?_
      by_cases e : m = n
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hb m hm

/-- **The product of two sums over disjoint names** is one sum over both. -/
theorem sumVars_mul_sumVars (rng : ℕ → ℕ) (N₁ N₂ : List ℕ) (F G : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hd : ∀ n ∈ N₂, n ∉ N₁)
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ N₂ → ℓ₁ n = ℓ₂ n) → F ℓ₁ = F ℓ₂)
    (hG : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ N₁ → ℓ₁ n = ℓ₂ n) → G ℓ₁ = G ℓ₂) :
    sumVars rng N₁ F ℓ * sumVars rng N₂ G ℓ = sumVars rng (N₁ ++ N₂) (fun ℓ' => F ℓ' * G ℓ') ℓ := by
  rw [sumVars_append, ← sumVars_mul_right]
  refine sumVars_congr_on rng N₁ _ _ ℓ fun ℓ₁ hv => ?_
  rw [sumVars_factor rng N₂ F G ℓ₁ fun ℓ' h' => hF ℓ' ℓ₁ h']
  congr 1
  exact sumVars_base_congr rng N₁ G hG N₂ ℓ ℓ₁ hd fun n hn => (hv.2 n hn).symm

/-! ### The legs of the normal form -/

/-- The legs of the pushed chains are legs of the stacked tree or cup legs. -/
theorem Pushes.legs_sub {ps : StripStack} {t : CTree} {chains : List CTree} {cups : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps t chains cups) :
    ∀ n ∈ (CForest.ofList chains).legs, n ∈ (stackOn ps t).legs ∨ n ∈ cupLegs cups := by
  induction h with
  | leaf ps k => intro n hn; exact .inl (by simpa [CForest.ofList, CForest.legs] using hn)
  | decoder ps d a => intro n hn; exact .inl (by simpa [CForest.ofList, CForest.legs] using hn)
  | nil ps => intro n hn; exact .inl (by simpa [CForest.ofList, CForest.legs] using hn)
  | strip ps S a b c chains cups _ ih =>
      intro n hn
      have e : stackOn (ps ++ [(S, a, b)]) c = stackOn ps (.strip S a b c) := by rw [stackOn_append]; rfl
      rw [← e]; exact ih n hn
  | one ps c chains cups _ ih =>
      intro n hn
      rcases ih n hn with h' | h'
      · left
        rw [mem_legs_stackOn] at h' ⊢
        rcases h' with h' | h'
        · exact .inl h'
        · right; simp [CTree.legs, CForest.legs, h']
      · exact .inr h'
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ihc ihr =>
      intro n hn
      rw [CForest.legs_ofList, List.flatMap_append, List.mem_append, ← CForest.legs_ofList,
        ← CForest.legs_ofList] at hn
      have big : ∀ m, m ∈ stackSides ps ∨ m ∈ c.legs ∨ m ∈ (CTree.copy (.cons c' cs)).legs →
          m ∈ (stackOn ps (.copy (.cons c (.cons c' cs)))).legs := by
        intro m hm
        rw [mem_legs_stackOn]
        rcases hm with hm | hm | hm
        · exact .inl hm
        · right; simp only [CTree.legs, CForest.legs, List.mem_append]; exact .inl hm
        · right; simpa only [CTree.legs, CForest.legs, List.mem_append] using Or.inr hm
      have blockIn : ∀ m ∈ gapLegs block, m ∈ cupLegs (cups ++ cupBlock ps block :: cups') := by
        intro m hm
        have hm' := (perm_gapLegs_cupBlock ps block).subset hm
        simp only [cupLegs, List.flatMap_append, List.flatMap_cons, List.mem_append]
        exact .inr (.inl (List.mem_append.mp hm'))
      have cupsIn : ∀ m ∈ cupLegs cups, m ∈ cupLegs (cups ++ cupBlock ps block :: cups') := by
        intro m hm
        simp only [cupLegs, List.flatMap_append, List.mem_append] at hm ⊢
        exact .inl hm
      have cupsIn' : ∀ m ∈ cupLegs cups', m ∈ cupLegs (cups ++ cupBlock ps block :: cups') := by
        intro m hm
        simp only [cupLegs, List.flatMap_append, List.flatMap_cons, List.mem_append] at hm ⊢
        exact .inr (.inr hm)
      rcases hn with hn | hn
      · rcases ihc n hn with h' | h'
        · rw [mem_legs_stackOn] at h'
          rcases h' with h' | h'
          · rcases mem_stackSides_left hb h' with h'' | h''
            · exact .inl (big n (.inl h''))
            · exact .inr (blockIn n h'')
          · exact .inl (big n (.inr (.inl h')))
        · exact .inr (cupsIn n h')
      · rcases ihr n hn with h' | h'
        · rw [mem_legs_stackOn] at h'
          rcases h' with h' | h'
          · rcases mem_stackSides_right hb h' with h'' | h''
            · exact .inl (big n (.inl h''))
            · exact .inr (blockIn n h'')
          · exact .inl (big n (.inr (.inr h')))
        · exact .inr (cupsIn' n h')

/-! ### The normal form keeps the tensor -/

/-- The cup legs of `cups ++ x :: cups'` are those of `cups`, then the legs of `x`, then those of
    `cups'`. -/
theorem cupLegs_append_cons (cups cups' : List (Word × List ℕ × List ℕ)) (x : Word × List ℕ × List ℕ) :
    cupLegs (cups ++ x :: cups') = cupLegs cups ++ ((x.2.1 ++ x.2.2) ++ cupLegs cups') := by
  simp only [cupLegs, List.flatMap_append, List.flatMap_cons]

/-- The value of cups around one more cup is the product of the parts. -/
theorem cupsVal_append_cons (cups cups' : List (Word × List ℕ × List ℕ)) (x : Word × List ℕ × List ℕ)
    (ℓ : ℕ → ℕ) : cupsVal (cups ++ x :: cups') ℓ = cupsVal cups ℓ * joinVal x.2.1 x.2.2 ℓ * cupsVal cups' ℓ := by
  simp only [cupsVal, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  ring

/-- The cups read only their names. -/
theorem cupsVal_congr (cups : List (Word × List ℕ × List ℕ)) {ℓ₁ ℓ₂ : ℕ → ℕ}
    (h : ∀ n ∈ cupLegs cups, ℓ₁ n = ℓ₂ n) : cupsVal cups ℓ₁ = cupsVal cups ℓ₂ := by
  simp only [cupsVal]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  have h1 : x.2.1.map ℓ₁ = x.2.1.map ℓ₂ := List.map_congr_left fun n hn =>
    h n (List.mem_flatMap.mpr ⟨x, hx, List.mem_append_left _ hn⟩)
  have h2 : x.2.2.map ℓ₁ = x.2.2.map ℓ₂ := List.map_congr_left fun n hn =>
    h n (List.mem_flatMap.mpr ⟨x, hx, List.mem_append_right _ hn⟩)
  simp only [joinVal, h1, h2]

section Main

variable {K : StrandKit} {letters : List ℕ} (M : MagicBlocks K.dim letters K.q K.pass) (ltr : ℕ → Letter)

include M in
/-- **The normal form keeps the tensor** (Section 14): the stack `ps` above `t` is the COPY vertex over the chains of
the normal form times the cups of its gaps, summed over the indices of the names of the cups. The names of the cups
are distinct and fresh, and carry the dimensions of the letters of their words. -/
theorem CTree.val_pushes {ps : StripStack} {t : CTree} {chains : List CTree}
    {cups : List (Word × List ℕ × List ℕ)} (h : Pushes ps t chains cups) :
    (stackOn ps t).WF K letters → (cupLegs cups).Nodup → (∀ n ∈ cupLegs cups, n ∉ (stackOn ps t).legs) →
    (∀ x ∈ cups, x.2.1.map (fun n => (ltr n).1) = x.1.map Prod.fst ∧
      x.2.2.map (fun n => (ltr n).1) = x.1.map Prod.fst) →
    ∀ (p : ℕ) (κ ℓ : ℕ → ℕ), (stackOn ps t).SidesValid K.dim ℓ →
      (stackOn ps t).val K p κ ℓ =
        sumVars (fun n => K.dim (ltr n).1) (cupLegs cups)
          (fun ℓ' => (CTree.copy (CForest.ofList chains)).val K p κ ℓ' * cupsVal cups ℓ') ℓ := by
  induction h with
  | leaf ps k =>
      intro _ _ _ _ p κ ℓ _
      simp [cupLegs, cupsVal, sumVars, CForest.ofList, CTree.val, CForest.val]
  | decoder ps d a =>
      intro _ _ _ _ p κ ℓ _
      simp [cupLegs, cupsVal, sumVars, CForest.ofList, CTree.val, CForest.val]
  | nil ps =>
      intro _ _ _ _ p κ ℓ _
      simp [cupLegs, cupsVal, sumVars, CForest.ofList, CTree.val, CForest.val]
  | strip ps S a b c chains cups _ ih =>
      intro hw hnd hfresh hdims p κ ℓ hv
      have e : stackOn (ps ++ [(S, a, b)]) c = stackOn ps (.strip S a b c) := by rw [stackOn_append]; rfl
      rw [← e] at hw hfresh hv ⊢
      exact ih hw hnd hfresh hdims p κ ℓ hv
  | one ps c chains cups _ ih =>
      intro hw hnd hfresh hdims p κ ℓ hv
      have hval : (stackOn ps (.copy (.cons c .nil))).val K p κ ℓ = (stackOn ps c).val K p κ ℓ := by
        rw [val_stackOn, val_stackOn]
        congr 1
        funext i
        simp only [CTree.val, CForest.val, mul_one]
      have hw' : (stackOn ps c).WF K letters := by
        rw [wf_stackOn] at hw ⊢
        exact ⟨hw.1, by simpa [CTree.WF, CForest.WF] using hw.2⟩
      have hfresh' : ∀ n ∈ cupLegs cups, n ∉ (stackOn ps c).legs := fun n hn hm => hfresh n hn (by
        rw [mem_legs_stackOn] at hm ⊢
        rcases hm with hm | hm
        · exact .inl hm
        · right; simp [CTree.legs, CForest.legs, hm])
      have hv' : (stackOn ps c).SidesValid K.dim ℓ := by
        rw [sidesValid_stackOn] at hv ⊢
        exact ⟨hv.1, by simpa [CTree.SidesValid, CForest.SidesValid] using hv.2⟩
      rw [hval]
      exact ih hw' hnd hfresh' hdims p κ ℓ hv'
  | cons ps c c' cs block chains chains' cups cups' hb hc hr ihc ihr =>
      intro hw hnd hfresh hdims p κ ℓ hv
      set rng : ℕ → ℕ := fun n => K.dim (ltr n).1 with hrng
      set cb := cupBlock ps block with hcb
      -- the names of the cups
      have hnd₁ : (cupLegs cups ++ ((cb.2.1 ++ cb.2.2) ++ cupLegs cups')).Nodup := by
        rw [← cupLegs_append_cons]; exact hnd
      have ndc : (cupLegs cups).Nodup := (List.nodup_append.mp hnd₁).1
      have ndc' : (cupLegs cups').Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd₁).2.1).2.1
      have ndb : (cb.2.1 ++ cb.2.2).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd₁).2.1).1
      have hpb := perm_gapLegs_cupBlock ps block
      have ndG : (gapLegs block).Nodup := hpb.nodup_iff.mpr ndb
      have dcb : ∀ n ∈ cupLegs cups, n ∉ gapLegs block := fun n hn hm =>
        (List.nodup_append.mp hnd₁).2.2 n hn n (List.mem_append_left _ (hpb.subset hm)) rfl
      have dcc' : ∀ n ∈ cupLegs cups, n ∉ cupLegs cups' := fun n hn hm =>
        (List.nodup_append.mp hnd₁).2.2 n hn n (List.mem_append_right _ hm) rfl
      have dbc' : ∀ n ∈ gapLegs block, n ∉ cupLegs cups' := fun n hn hm =>
        (List.nodup_append.mp (List.nodup_append.mp hnd₁).2.1).2.2 n (hpb.subset hn) n hm rfl
      have in_all : ∀ n, n ∈ cupLegs cups ∨ n ∈ gapLegs block ∨ n ∈ cupLegs cups' →
          n ∈ cupLegs (cups ++ cb :: cups') := by
        intro n hn
        rw [cupLegs_append_cons]
        simp only [List.mem_append]
        rcases hn with hn | hn | hn
        · exact .inl hn
        · exact .inr (.inl (List.mem_append.mp (hpb.subset hn)))
        · exact .inr (.inr hn)
      -- the letters
      have hdb : cb.2.1.map (fun n => (ltr n).1) = cb.1.map Prod.fst ∧
          cb.2.2.map (fun n => (ltr n).1) = cb.1.map Prod.fst := hdims cb (by simp)
      have hdims₂ := dims_of_cupBlock ltr hb hdb.1 hdb.2
      have hdc : ∀ x ∈ cups, x.2.1.map (fun n => (ltr n).1) = x.1.map Prod.fst ∧
          x.2.2.map (fun n => (ltr n).1) = x.1.map Prod.fst := fun x hx => hdims x (by simp [hx])
      have hdc' : ∀ x ∈ cups', x.2.1.map (fun n => (ltr n).1) = x.1.map Prod.fst ∧
          x.2.2.map (fun n => (ltr n).1) = x.1.map Prod.fst := fun x hx => hdims x (by simp [hx])
      -- the tree below the stack
      rw [wf_stackOn] at hw
      rw [sidesValid_stackOn] at hv
      have hwc : c.WF K letters := by simpa [CTree.WF, CForest.WF] using hw.2.1
      have hwr : (CTree.copy (.cons c' cs)).WF K letters := by simpa [CTree.WF, CForest.WF] using hw.2.2
      have hvc : c.SidesValid K.dim ℓ := by simpa [CTree.SidesValid, CForest.SidesValid] using hv.2.1
      have hvr : (CTree.copy (.cons c' cs)).SidesValid K.dim ℓ := by
        simpa [CTree.SidesValid, CForest.SidesValid] using hv.2.2
      have inT : ∀ n, n ∈ stackSides ps ∨ n ∈ c.legs ∨ n ∈ (CTree.copy (.cons c' cs)).legs →
          n ∈ (stackOn ps (.copy (.cons c (.cons c' cs)))).legs := by
        intro n hn
        rw [mem_legs_stackOn]
        rcases hn with hn | hn | hn
        · exact .inl hn
        · right; simp only [CTree.legs, CForest.legs, List.mem_append]; exact .inl hn
        · right; simpa only [CTree.legs, CForest.legs, List.mem_append] using Or.inr hn
      have freshT : ∀ n, n ∈ cupLegs cups ∨ n ∈ gapLegs block ∨ n ∈ cupLegs cups' →
          n ∉ stackSides ps ∧ n ∉ c.legs ∧ n ∉ (CTree.copy (.cons c' cs)).legs := fun n hn =>
        ⟨fun hm => hfresh n (in_all n hn) (inT n (.inl hm)),
          fun hm => hfresh n (in_all n hn) (inT n (.inr (.inl hm))),
          fun hm => hfresh n (in_all n hn) (inT n (.inr (.inr hm)))⟩
      -- the stack above the two parts
      have step₀ : (stackOn ps (.copy (.cons c (.cons c' cs)))).val K p κ ℓ =
          sumVars rng (gapLegs block) (fun ℓ₁ =>
            stackVal K (stackLeft ps block) (fun i => c.val K i κ ℓ) p ℓ₁ *
              stackVal K (stackRight ps block) (fun i => (CTree.copy (.cons c' cs)).val K i κ ℓ) p ℓ₁ *
                gapCups block ℓ₁) ℓ := by
        rw [val_stackOn]
        have e : (fun i => (CTree.copy (.cons c (.cons c' cs))).val K i κ ℓ) =
            fun i => c.val K i κ ℓ * (CTree.copy (.cons c' cs)).val K i κ ℓ := by
          funext i; simp only [CTree.val, CForest.val]
        rw [e]
        exact stackVal_push_pair M ltr hdims₂ (fun x hx => (hw.1 x hx).2.2) ndG
          (fun n hn => (freshT n (.inr (.inl hn))).1) _ _ p ℓ hv.1
      -- the part of the first child does not read the names of the cups of the others, and conversely
      have readL : ∀ ℓ₂ ℓ₃ : ℕ → ℕ, (∀ n, n ∉ cupLegs cups' → ℓ₂ n = ℓ₃ n) →
          (CTree.copy (CForest.ofList chains)).val K p κ ℓ₂ * cupsVal cups ℓ₂ =
            (CTree.copy (CForest.ofList chains)).val K p κ ℓ₃ * cupsVal cups ℓ₃ := by
        intro ℓ₂ ℓ₃ hm
        congr 1
        · refine CForest.val_congr_legs _ _ _ fun n hn => hm n fun hc' => ?_
          rcases Pushes.legs_sub hc n hn with hq | hq
          · rw [mem_legs_stackOn] at hq
            rcases hq with hq | hq
            · rcases mem_stackSides_left hb hq with hq2 | hq2
              · exact (freshT n (.inr (.inr hc'))).1 hq2
              · exact dbc' n hq2 hc'
            · exact (freshT n (.inr (.inr hc'))).2.1 hq
          · exact dcc' n hq hc'
        · exact cupsVal_congr cups fun n hn => hm n fun hc' => dcc' n hn hc'
      have readR : ∀ ℓ₂ ℓ₃ : ℕ → ℕ, (∀ n, n ∉ cupLegs cups → ℓ₂ n = ℓ₃ n) →
          (CTree.copy (CForest.ofList chains')).val K p κ ℓ₂ * cupsVal cups' ℓ₂ =
            (CTree.copy (CForest.ofList chains')).val K p κ ℓ₃ * cupsVal cups' ℓ₃ := by
        intro ℓ₂ ℓ₃ hm
        congr 1
        · refine CForest.val_congr_legs _ _ _ fun n hn => hm n fun hc' => ?_
          rcases Pushes.legs_sub hr n hn with hq | hq
          · rw [mem_legs_stackOn] at hq
            rcases hq with hq | hq
            · rcases mem_stackSides_right hb hq with hq2 | hq2
              · exact (freshT n (.inl hc')).1 hq2
              · exact dcb n hc' hq2
            · exact (freshT n (.inl hc')).2.2 hq
          · exact dcc' n hc' hq
        · exact cupsVal_congr cups' fun n hn => hm n fun hc' => dcc' n hc' hn
      -- at the indices of the names of the gap
      have step₁ : ∀ ℓ₁ : ℕ → ℕ, Visits rng (gapLegs block) ℓ ℓ₁ →
          stackVal K (stackLeft ps block) (fun i => c.val K i κ ℓ) p ℓ₁ *
              stackVal K (stackRight ps block) (fun i => (CTree.copy (.cons c' cs)).val K i κ ℓ) p ℓ₁ *
                gapCups block ℓ₁ =
            sumVars rng (cupLegs cups ++ cupLegs cups') (fun ℓ₂ =>
              ((CTree.copy (CForest.ofList chains)).val K p κ ℓ₂ * cupsVal cups ℓ₂) *
                ((CTree.copy (CForest.ofList chains')).val K p κ ℓ₂ * cupsVal cups' ℓ₂) *
                  joinVal cb.2.1 cb.2.2 ℓ₂) ℓ₁ := by
        intro ℓ₁ hv₁
        have he : ∀ n ∈ stackSides ps, ℓ₁ n = ℓ n := fun n hn =>
          hv₁.2 n fun hm => (freshT n (.inr (.inl hm))).1 hn
        have hlr := stackValid_left_right K.dim ltr hdims₂ hv.1 hv₁.1 he
        have hwlr := stackWF_left_right hb hw.1
        -- the left part
        have hcl : stackVal K (stackLeft ps block) (fun i => c.val K i κ ℓ) p ℓ₁ =
            (stackOn (stackLeft ps block) c).val K p κ ℓ₁ := by
          rw [val_stackOn]
          congr 1
          funext i
          exact CTree.val_congr_legs c i κ fun n hn =>
            (hv₁.2 n fun hm => (freshT n (.inr (.inl hm))).2.1 hn).symm
        have ihc' := ihc (by rw [wf_stackOn]; exact ⟨hwlr.1, hwc⟩) ndc
          (fun n hn hm => by
            rw [mem_legs_stackOn] at hm
            rcases hm with hm | hm
            · rcases mem_stackSides_left hb hm with hq | hq
              · exact (freshT n (.inl hn)).1 hq
              · exact dcb n hn hq
            · exact (freshT n (.inl hn)).2.1 hm)
          hdc p κ ℓ₁
          (by rw [sidesValid_stackOn]
              exact ⟨hlr.1, CTree.sidesValid_congr K.dim c (fun n hn =>
                (hv₁.2 n fun hm => (freshT n (.inr (.inl hm))).2.1 hn).symm) hvc⟩)
        -- the right part
        have hrl : stackVal K (stackRight ps block) (fun i => (CTree.copy (.cons c' cs)).val K i κ ℓ) p ℓ₁ =
            (stackOn (stackRight ps block) (.copy (.cons c' cs))).val K p κ ℓ₁ := by
          rw [val_stackOn]
          congr 1
          funext i
          exact CTree.val_congr_legs _ i κ fun n hn =>
            (hv₁.2 n fun hm => (freshT n (.inr (.inl hm))).2.2 hn).symm
        have ihr' := ihr (by rw [wf_stackOn]; exact ⟨hwlr.2, hwr⟩) ndc'
          (fun n hn hm => by
            rw [mem_legs_stackOn] at hm
            rcases hm with hm | hm
            · rcases mem_stackSides_right hb hm with hq | hq
              · exact (freshT n (.inr (.inr hn))).1 hq
              · exact dbc' n hq hn
            · exact (freshT n (.inr (.inr hn))).2.2 hm)
          hdc' p κ ℓ₁
          (by rw [sidesValid_stackOn]
              exact ⟨hlr.2, CTree.sidesValid_congr K.dim _ (fun n hn =>
                (hv₁.2 n fun hm => (freshT n (.inr (.inl hm))).2.2 hn).symm) hvr⟩)
        rw [hcl, hrl, ihc', ihr', gapCups_eq_cupBlock hb]
        -- the two sums are one sum over both lists of names
        rw [sumVars_mul_sumVars rng (cupLegs cups) (cupLegs cups') _ _ ℓ₁ (fun n hn hn' => dcc' n hn' hn)
          readL readR, ← sumVars_mul_right]
        refine sumVars_congr_on rng _ _ _ ℓ₁ fun ℓ₂ hv₂ => ?_
        have hjoin : joinVal cb.2.1 cb.2.2 ℓ₂ = joinVal cb.2.1 cb.2.2 ℓ₁ := by
          have out : ∀ n ∈ cb.2.1 ++ cb.2.2, ℓ₂ n = ℓ₁ n := fun n hn => hv₂.2 n (by
            rw [List.mem_append, not_or]
            exact ⟨fun hm => dcb n hm (hpb.symm.subset hn), fun hm => dbc' n (hpb.symm.subset hn) hm⟩)
          simp only [joinVal]
          rw [List.map_congr_left fun n hn => out n (List.mem_append_left _ hn),
            List.map_congr_left fun n hn => out n (List.mem_append_right _ hn)]
        rw [hjoin]
      rw [step₀, sumVars_congr_on rng _ _ _ ℓ step₁, ← sumVars_append]
      have hperm : (gapLegs block ++ (cupLegs cups ++ cupLegs cups')).Perm (cupLegs (cups ++ cb :: cups')) := by
        rw [cupLegs_append_cons]
        refine List.perm_append_comm.trans ?_
        rw [List.append_assoc]
        refine List.Perm.append_left _ ?_
        exact List.perm_append_comm.trans (List.Perm.append_right _ hpb)
      rw [sumVars_perm rng hperm (hperm.nodup_iff.mpr hnd)]
      refine sumVars_congr rng _ _ _ ℓ fun ℓ' => ?_
      rw [cupsVal_append_cons]
      simp only [CTree.val, CForest.val_ofList, List.map_append, List.prod_append]
      ring

end Main

end SymPlGH.Decision.Even.Open
