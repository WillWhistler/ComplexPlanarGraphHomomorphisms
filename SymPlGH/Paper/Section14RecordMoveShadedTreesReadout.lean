module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesParts

/-!
# The readout leaves of the hanging trees of the shaded bigon (Lemma 14.9, proof of Lemma 14.23)

A hanging tree of the record matching a well-formed hanging tree of the state whose contour word is read on its
legs, with fitting readout leaves whose strings are read on their legs (`Denotes.readoutWords`), reads the string of
the node of every readout leaf (`FrMatch.readoutWords`), and the hanging tree of the state has one leg for each letter
(`legs_length_of_WF`): the inputs `readout` and `wf` of `SBGraftIn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## One leg for each letter -/

mutual
/-- **The sides and decoders of a tree have one leg for each letter.** -/
def LegsOneEach (K : StrandKit) : CTree → Prop
  | .copy cs => LegsOneEachF K cs
  | .strip W a b c => a.length = W.length ∧ b.length = W.length ∧ LegsOneEach K c
  | .decoder d a => a.length = (K.decWord d).length
  | .leaf _ => True

/-- The trees of a forest have one leg for each letter. -/
def LegsOneEachF (K : StrandKit) : CForest → Prop
  | .nil => True
  | .cons t rest => LegsOneEach K t ∧ LegsOneEachF K rest
end

mutual
theorem LegsOneEach.length (K : StrandKit) : ∀ t : CTree, LegsOneEach K t → t.legs.length = (t.word K).length
  | .copy cs, h => LegsOneEachF.length K cs h
  | .strip W a b c, h => by
    simp only [LegsOneEach] at h
    simp only [CTree.legs, CTree.word, List.length_append, dualWord_length, LegsOneEach.length K c h.2.2,
      h.1, h.2.1]
  | .decoder _ _, h => h
  | .leaf _, _ => rfl

theorem LegsOneEachF.length (K : StrandKit) : ∀ cs : CForest, LegsOneEachF K cs → cs.legs.length = (cs.word K).length
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.legs, CForest.word, List.length_append, LegsOneEach.length K t h.1,
      LegsOneEachF.length K rest h.2]
end

mutual
theorem LegsOneEach.of_WF (K : StrandKit) (letters : List ℕ) : ∀ t : CTree, t.WF K letters → LegsOneEach K t
  | .copy cs, h => LegsOneEachF.of_WF K letters cs h
  | .strip _ _ _ c, h => ⟨h.1, h.2.1, LegsOneEach.of_WF K letters c h.2.2.2⟩
  | .decoder _ _, h => h
  | .leaf _, _ => trivial

theorem LegsOneEachF.of_WF (K : StrandKit) (letters : List ℕ) : ∀ cs : CForest, cs.WF K letters → LegsOneEachF K cs
  | .nil, _ => trivial
  | .cons t rest, h => ⟨LegsOneEach.of_WF K letters t h.1, LegsOneEachF.of_WF K letters rest h.2⟩
end

theorem stack_lengths_sb : ∀ ps : StripStack, SidesOK ps →
    (stackA ps).length = (stackWord ps).length ∧ (stackB ps).length = (stackWord ps).length
  | [], _ => ⟨rfl, rfl⟩
  | (W, a, b) :: ps, h => by
    obtain ⟨ih₁, ih₂⟩ := stack_lengths_sb ps fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h₀, h₀'⟩ := h (W, a, b) List.mem_cons_self
    simp only at h₀ h₀'
    simp only [stackA, stackB, stackWord, List.length_append]
    exact ⟨by omega, by omega⟩

theorem LegsOneEach.stackOn (K : StrandKit) (C : CTree) : ∀ ps : StripStack, LegsOneEach K (stackOn ps C) →
    LegsOneEach K C
  | [], h => h
  | (_, _, _) :: ps, h => LegsOneEach.stackOn K C ps h.2.2

theorem LegsOneEachF.forestApp (K : StrandKit) : ∀ (xs ys : CForest), LegsOneEachF K xs → LegsOneEachF K ys →
    LegsOneEachF K (forestApp xs ys)
  | .nil, _, _, h => h
  | .cons _ rest, ys, hx, hy => ⟨hx.1, LegsOneEachF.forestApp K rest ys hx.2 hy⟩

mutual
/-- **A record tree with the structure of a state tree with one leg for each letter has one leg for each
letter.** -/
theorem CTree.Merged.legsOneEach (K : StrandKit) : ∀ {t T : CTree}, CTree.Merged t T → LegsOneEach K T →
    LegsOneEach K t
  | _, _, .leaf _, _ => trivial
  | _, _, .decoder _ _, h => h
  | _, _, .strip ps c C _ hs hm, h => by
    have hl := stack_lengths_sb ps hs
    exact ⟨hl.1, hl.2, CTree.Merged.legsOneEach K hm (LegsOneEach.stackOn K C ps h)⟩
  | _, _, .copy _ _ hm, h => CForest.MergedF.legsOneEach K hm h

theorem CForest.MergedF.legsOneEach (K : StrandKit) : ∀ {cs CS : CForest}, CForest.MergedF cs CS →
    LegsOneEachF K CS → LegsOneEachF K cs
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ _ h hs, ha => ⟨CTree.Merged.legsOneEach K h ha.1, CForest.MergedF.legsOneEach K hs ha.2⟩
  | _, _, .splice _ inner rest _ h, ha =>
    CForest.MergedF.legsOneEach K h (LegsOneEachF.forestApp K inner rest ha.1 ha.2)
end

theorem map_split_sb {l₁ l₂ : List ℕ} {w₁ w₂ : Word} (ltr : ℕ → Letter) (hl : l₁.length = w₁.length)
    (h : w₁ ++ w₂ = (l₁ ++ l₂).map ltr) : w₁ = l₁.map ltr ∧ w₂ = l₂.map ltr := by
  rw [List.map_append] at h
  exact List.append_inj h (by simp [hl])

theorem names_cat_sb (nm : Naming) (key side a b c : ℕ) :
    names nm key side a b ++ names nm key side (a + b) c = names nm key side a (b + c) := by
  simp only [names, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp [Nat.add_assoc]

/-- The legs of the tree of a readout leaf are the names of its letters, when its absorbed strings fit. -/
theorem readoutC_legs_sb (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), Fits Xs len →
      (readoutC nm key k Xs start len).legs = names nm key readSide start len
  | [], start, len, _ => by simp [readoutC, CTree.legs]
  | X :: Xs, start, len, h => by
    obtain ⟨h₁, h₂⟩ := h
    simp only [readoutC, CTree.legs, readoutC_legs_sb nm key k Xs _ _ h₂]
    rw [← List.append_assoc, names_cat_sb,
      show start + (len - X.length) = start + (X.length + (len - 2 * X.length)) by omega, names_cat_sb]
    congr 1
    omega

mutual
/-- **The readout leaves of a tree read the strings of their nodes** when its tree of the diagram has one leg for
each letter, its contour word is read on its legs, its readout leaves fit, and the string of every readout leaf is
read on its legs. -/
theorem RTree.readoutWords_of_letters (K : StrandKit) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ t : RTree, LegsOneEach K (t.toCTree ws nm) → (t.toCTree ws nm).word K = (t.toCTree ws nm).legs.map ltr →
      t.ReadoutsFit ws →
      (∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
      t.ReadoutWords K ws nm
  | .equality cs, ha, hw, hf, hr => by
    simp only [RTree.toCTree, LegsOneEach, CTree.word, CTree.legs] at ha hw
    exact RForest.readoutWords_of_letters K ws nm ltr cs ha hw hf hr
  | .crossing key p inv c, ha, hw, hf, hr => by
    simp only [RTree.toCTree, LegsOneEach, CTree.word, CTree.legs] at ha hw
    obtain ⟨h₁, h₂, h₃⟩ := ha
    have s₁ := map_split_sb ltr (by rw [h₁, dualWord_length]) hw
    have s₂ := map_split_sb ltr (LegsOneEach.length K _ h₃) s₁.2
    exact RTree.readoutWords_of_letters K ws nm ltr c h₃ s₂.1 hf hr
  | .readout key k p d, _, hw, hf, hr => by
    show (RTree.toCTree ws nm (.readout key k p d)).word K = ws.word p
    rw [hw]
    simp only [RTree.toCTree]
    rw [readoutC_legs_sb nm key k _ 0 _ hf]
    exact hr (key, k, p, d) (by simp [RTree.readoutLeaves])
  | .corner _, _, _, _, _ => trivial

theorem RForest.readoutWords_of_letters (K : StrandKit) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ cs : RForest, LegsOneEachF K (cs.toCForest ws nm) →
      (cs.toCForest ws nm).word K = (cs.toCForest ws nm).legs.map ltr →
      RTree.ReadoutsFit.RForest.ReadoutsFit ws cs →
      (∀ o ∈ cs.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
      RForest.ReadoutWords K ws nm cs
  | .nil, _, _, _, _ => trivial
  | .cons t rest, ha, hw, hf, hr => by
    simp only [RForest.toCForest, LegsOneEachF, CForest.word, CForest.legs] at ha hw
    have s := map_split_sb ltr (LegsOneEach.length K _ ha.1) hw
    simp only [RForest.readoutLeaves, List.mem_append] at hr
    exact ⟨RTree.readoutWords_of_letters K ws nm ltr t ha.1 s.1 hf.1 fun o ho => hr o (Or.inl ho),
      RForest.readoutWords_of_letters K ws nm ltr rest ha.2 s.2 hf.2 fun o ho => hr o (Or.inr ho)⟩
end

/-- **The hanging trees of the record read the strings of their readout leaves**, when they match well-formed
hanging trees of the state whose contour words are read on their legs, their readout leaves fit, and the strings of
their readout leaves are read on their legs. -/
theorem FrMatch.readoutWords {Kt : OpenKit} {ws : WordProgram} {nm : Naming} {letters : List ℕ} {ltr : ℕ → Letter} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    (∀ f ∈ Fs, f.2.WF (Kt.strand f.1) letters ∧ f.2.word (Kt.strand f.1) = f.2.legs.map ltr) →
    (∀ g ∈ fs, g.2.ReadoutsFit ws) →
    (∀ g ∈ fs, ∀ o ∈ g.2.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) →
    ∀ g ∈ fs, g.2.ReadoutWords (Kt.strand g.1) ws nm
  | [], [], .nil, _, _, _, g, hg => by simp at hg
  | F :: _, g' :: _, .cons h hr, hw, hf, hrd, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · have hM := h.2
      rw [← h.1]
      have ha : LegsOneEach (Kt.strand F.1) (g.2.toCTree ws nm) :=
        hM.2.legsOneEach (Kt.strand F.1) (LegsOneEach.of_WF _ letters _
          (CTree.WF_clean (Kt.strand F.1) letters F.2 (hw F List.mem_cons_self).1))
      have hw' : (g.2.toCTree ws nm).word (Kt.strand F.1) = (g.2.toCTree ws nm).legs.map ltr := by
        rw [← hM.1.2.1, ← hM.1.legs_eq, (hw F List.mem_cons_self).2]
      exact RTree.readoutWords_of_letters _ ws nm ltr g.2 ha hw' (hf g List.mem_cons_self) (hrd g List.mem_cons_self)
    · exact FrMatch.readoutWords hr (fun f hf' => hw f (List.mem_cons_of_mem _ hf'))
        (fun g hg' => hf g (List.mem_cons_of_mem _ hg')) (fun g hg' => hrd g (List.mem_cons_of_mem _ hg')) g hg

/-- A well-formed hanging tree of the state has one leg for each letter. -/
theorem legs_length_of_WF {Kt : OpenKit} {letters : List ℕ} {Fs : List (Bool × CTree)}
    (h : ∀ f ∈ Fs, f.2.WF (Kt.strand f.1) letters) :
    ∀ f ∈ Fs, f.2.legs.length = (f.2.word (Kt.strand f.1)).length :=
  fun f hf => CTree.legs_length letters f.2 (h f hf)

end SymPlGH.Paper.Section14Record
