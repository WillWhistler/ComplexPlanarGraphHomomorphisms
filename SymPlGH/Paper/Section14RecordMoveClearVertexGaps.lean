module

public import SymPlGH.Paper.Section14RecordMoveClearVertexTrees
public import SymPlGH.Paper.Section14RecordMoveClearVertexChains

/-!
# The strings of the cups of a cleared tree (proof of Theorem 14.10, `Clearing`)

In the normal form of a tree of the state the cup at a gap between two consecutive chains joins them along the string
of their common stack. These strings depend only on the tree (`CTree.cupWords`, `pushes_cupWords`), they are the same
for a tree of a record and a tree of the state with its structure (`CTree.Merged.cupWords`), and in the clearing of a
tree of a record they are the strings of the nodes at its gaps (`RTree.bareGaps_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

mutual
/-- **The strings of the gaps of a tree** below a stack with the string `w`: at each gap between two consecutive
leaves, the string of the strips above their common COPY vertex. -/
def CTree.cupWords (w : Word) : CTree → List Word
  | .copy cs => CForest.cupWords w cs
  | .strip S _ _ c => CTree.cupWords (S ++ w) c
  | .decoder _ _ => []
  | .leaf _ => []

/-- The strings of the gaps of the children of a COPY vertex. -/
def CForest.cupWords (w : Word) : CForest → List Word
  | .nil => []
  | .cons c .nil => CTree.cupWords w c
  | .cons c (.cons c' cs) => CTree.cupWords w c ++ w :: CForest.cupWords w (.cons c' cs)
end

theorem stackWord_eq_flatten : ∀ ps : StripStack, stackWord ps = (ps.map Prod.fst).reverse.flatten
  | [] => rfl
  | (W, a, b) :: ps => by simp [stackWord, stackWord_eq_flatten ps]

/-- **The cups of a normal form have the strings of the gaps of the tree.** -/
theorem pushes_cupWords : ∀ {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps X ch cu → cu.map Prod.fst = CTree.cupWords (stackWord ps) X := by
  intro ps X ch cu h
  induction h with
  | leaf => rfl
  | decoder => rfl
  | nil => rfl
  | strip ps S a b c chains cups _ ih =>
    rw [ih, stackWord_append']
    simp [stackWord, CTree.cupWords]
  | one ps c chains cups _ ih => rw [ih]; rfl
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
    have hl : ps.length = block.length := hb.length_eq
    rw [stackWord_left _ _ hl] at ih₁
    rw [stackWord_right _ _ hl] at ih₂
    simp only [List.map_append, List.map_cons, ih₁, ih₂]
    show _ = CTree.cupWords (stackWord ps) c ++ stackWord ps :: CForest.cupWords (stackWord ps) (.cons c' cs)
    congr 2
    simp [cupBlock, stackWord_eq_flatten]

theorem cupWords_stackOn : ∀ (ps : StripStack) (w : Word) (C : CTree),
    CTree.cupWords w (stackOn ps C) = CTree.cupWords (stackWord ps ++ w) C
  | [], w, C => rfl
  | (W, a, b) :: ps, w, C => by
    show CTree.cupWords (W ++ w) (stackOn ps C) = _
    rw [cupWords_stackOn ps (W ++ w) C]
    simp [stackWord, List.append_assoc]

theorem forestApp_ne_nil {a b : CForest} (h : a ≠ .nil) : forestApp a b ≠ .nil := by
  cases a with
  | nil => exact absurd rfl h
  | cons _ _ => simp [forestApp]

theorem cupWords_forestApp (w : Word) : ∀ (a b : CForest), a ≠ .nil → b ≠ .nil →
    CForest.cupWords w (forestApp a b) = CForest.cupWords w a ++ w :: CForest.cupWords w b
  | .nil, _, h, _ => absurd rfl h
  | .cons t .nil, b, _, hb => by
    cases b with
    | nil => exact absurd rfl hb
    | cons u us => simp [forestApp, CForest.cupWords]
  | .cons t (.cons t' rest), b, _, hb => by
    have ih := cupWords_forestApp w (.cons t' rest) b (by simp) hb
    simp only [forestApp] at ih ⊢
    simp only [CForest.cupWords, ih, List.append_assoc, List.cons_append]

theorem mergedF_ne_nil' {cs CS : CForest} (h : CForest.MergedF cs CS) (hne : cs ≠ .nil) : CS ≠ .nil := by
  rintro rfl
  exact hne (mergedF_nil_right h)

mutual
/-- **A tree of a record and a tree of the state with its structure have the strings of the same gaps.** -/
theorem CTree.Merged.cupWords : ∀ {x T : CTree}, CTree.Merged x T → ∀ w : Word,
    CTree.cupWords w x = CTree.cupWords w T
  | _, _, .leaf _, _ => rfl
  | _, _, .decoder _ _, _ => rfl
  | _, _, .strip ps c C _ _ hm, w => by
    show CTree.cupWords (stackWord ps ++ w) c = _
    rw [CTree.Merged.cupWords hm (stackWord ps ++ w), cupWords_stackOn]
  | _, _, .copy cs CS hF, w => CForest.MergedF.cupWords hF w

theorem CForest.MergedF.cupWords : ∀ {cs CS : CForest}, CForest.MergedF cs CS → ∀ w : Word,
    CForest.cupWords w cs = CForest.cupWords w CS
  | _, _, .nil, _ => rfl
  | _, _, .cons t T ts TS hT hTS, w => by
    have e₁ := CTree.Merged.cupWords hT w
    have e₂ := CForest.MergedF.cupWords hTS w
    cases ts with
    | nil =>
      rw [mergedF_nil_left hTS]
      exact e₁
    | cons t' ts' =>
      obtain ⟨U, US, rfl⟩ : ∃ U US, TS = .cons U US := by
        cases TS with
        | nil => exact absurd rfl (mergedF_ne_nil' hTS (by simp))
        | cons U US => exact ⟨U, US, rfl⟩
      show CTree.cupWords w t ++ w :: CForest.cupWords w (.cons t' ts') =
        CTree.cupWords w T ++ w :: CForest.cupWords w (.cons U US)
      rw [e₁, e₂]
  | _, _, .splice cs inner rest hne h', w => by
    rw [CForest.MergedF.cupWords h' w]
    cases rest with
    | nil => rw [forestApp_nil]; rfl
    | cons r rs =>
      rw [cupWords_forestApp w inner _ hne (by simp)]
      rfl
end


/-! ## The gaps of the clearing of a tree of a record -/

/-- The string of the node at a gap (empty without a stack). -/
def gapWord (ws : WordProgram) : Option ℕ → Word
  | none => []
  | some P => ws.word P

theorem readoutC_cupWords (nm : Naming) (key k : ℕ) (w : Word) :
    ∀ (Xs : List Word) (start len : ℕ), CTree.cupWords w (readoutC nm key k Xs start len) = []
  | [], _, _ => rfl
  | X :: Xs, start, len => by
    simp only [readoutC, CTree.cupWords]
    exact readoutC_cupWords nm key k _ Xs _ _

theorem gapWord_append {ws more : WordProgram} {o : Option ℕ} (h : ∀ P, o = some P → P < ws.length) :
    gapWord (ws ++ more) o = gapWord ws o := by
  cases o with
  | none => rfl
  | some P => exact WordProgram.word_append ws more (h P rfl)

theorem gapWord_eq_accWord {ws : WordProgram} {o : Option ℕ} : gapWord ws o = accWord ws o := by
  cases o <;> rfl

mutual
/-- **The gaps of the clearing of a tree of a record carry the strings of the gaps of its tree of the diagram.** -/
theorem RTree.bareGaps_words : ∀ (t : RTree) (acc : Option ℕ) (s : BState), Backward s.1 →
    t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) → ∀ g : Naming,
      (t.bareGaps acc s).map (gapWord (t.bare acc s).2.1) = CTree.cupWords (accWord s.1 acc) (t.toCTree s.1 g) ∧
        ∀ o ∈ t.bareGaps acc s, ∀ P, o = some P → P < (t.bare acc s).2.1.length
  | .equality .nil, _, _, _, _, _, _ => ⟨rfl, by simp [RTree.bareGaps]⟩
  | .equality (.cons t rest), acc, s, hB, hn, hacc, g => by
    have := RForest.bareGaps_words (.cons t rest) acc s hB hn hacc g
    simp only [RTree.bareGaps, RTree.bare_equality_cons, RTree.toCTree, CTree.cupWords]
    exact this
  | .crossing _ p inv c, acc, s, hB, hn, hacc, g => by
    obtain ⟨⟨more, hmore⟩, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hmore]; simp
    obtain ⟨ih₁, ih₂⟩ := RTree.bareGaps_words c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
      hB₁ (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt) g
    have hc : c.toCTree (pushNode s.1 acc p inv).2 g = c.toCTree s.1 g := by
      rw [hmore]; exact RTree.toCTree_append s.1 more hB g g c hn.2 fun _ _ _ _ => rfl
    simp only [RTree.bareGaps, RTree.bare_crossing]
    refine ⟨?_, ih₂⟩
    rw [ih₁, hc]
    simp only [accWord, hw, RTree.toCTree, CTree.cupWords]
  | .readout key k z d, acc, s, _, _, _, g => by
    refine ⟨?_, by simp [RTree.bareGaps]⟩
    simp only [RTree.bareGaps, List.map_nil, RTree.toCTree]
    rw [readoutC_cupWords]
  | .corner _, _, _, _, _, _, _ => ⟨rfl, by simp [RTree.bareGaps]⟩

theorem RForest.bareGaps_words : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) → ∀ g : Naming,
      (cs.bareGaps acc s).map (gapWord (cs.bare acc s).2.1) =
          CForest.cupWords (accWord s.1 acc) (cs.toCForest s.1 g) ∧
        ∀ o ∈ cs.bareGaps acc s, ∀ P, o = some P → P < (cs.bare acc s).2.1.length
  | .nil, _, _, _, _, _, _ => ⟨rfl, by simp [RForest.bareGaps]⟩
  | .cons t .nil, acc, s, hB, hn, hacc, g => by
    have := RTree.bareGaps_words t acc s hB hn.1 hacc g
    simp only [RForest.bareGaps, RForest.bare_cons, RForest.bare, List.append_nil, RForest.toCForest,
      CForest.cupWords]
    exact this
  | .cons t (.cons t' rest), acc, s, hB, hn, hacc, g => by
    obtain ⟨hB₁, ⟨m₁, hm₁⟩, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    obtain ⟨a₁, a₂⟩ := RTree.bareGaps_words t acc s hB hn.1 hacc g
    obtain ⟨b₁, b₂⟩ := RForest.bareGaps_words (.cons t' rest) acc (t.bare acc s).2 hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) g
    obtain ⟨-, ⟨m₂, hm₂⟩, -⟩ := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega)
    have hr : (RForest.cons t' rest).toCForest (t.bare acc s).2.1 g = (RForest.cons t' rest).toCForest s.1 g := by
      rw [hm₁]; exact RForest.toCForest_append s.1 m₁ hB g g _ hn.2 fun _ _ _ _ => rfl
    have hacc' : accWord (t.bare acc s).2.1 acc = accWord s.1 acc := by
      rw [← gapWord_eq_accWord, ← gapWord_eq_accWord, hm₁, gapWord_append hacc]
    rw [hacc', hr] at b₁
    have hfin : (RForest.bare acc (.cons t (.cons t' rest)) s).2.1 =
        (RForest.bare acc (.cons t' rest) (t.bare acc s).2).2.1 := by rw [RForest.bare_cons]
    simp only [RForest.bareGaps, hfin, RForest.toCForest, CForest.cupWords]
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.map_cons, b₁, hm₂]
      have e₁ : (t.bareGaps acc s).map (gapWord ((t.bare acc s).2.1 ++ m₂)) =
          (t.bareGaps acc s).map (gapWord (t.bare acc s).2.1) :=
        List.map_congr_left fun o ho => gapWord_append (a₂ o ho)
      rw [e₁, a₁, gapWord_append (fun P hP => by have := hacc P hP; omega), hm₁, gapWord_append hacc,
        gapWord_eq_accWord]
      rfl
    · intro o ho P hP
      rcases List.mem_append.mp ho with ho | ho
      · have := a₂ o ho P hP
        rw [hm₂]; simp only [List.length_append]; omega
      · rcases List.mem_cons.mp ho with rfl | ho
        · have := hacc P hP
          rw [hm₂, hm₁]; simp only [List.length_append]; omega
        · exact b₂ o ho P hP
end


/-! ## The cups at the ends of the chains -/

/-- **The cups lie at the ends of consecutive chains**: the cup between two chains joins the last legs of the first
(its first side) to the first legs of the next (its second side reversed). -/
def CupBounds : List CTree → List (Word × List ℕ × List ℕ) → Prop
  | [_], [] => True
  | c :: c' :: cs, x :: xs => x.2.1.map Sum.inl <:+ c.items ∧ x.2.2.reverse.map Sum.inl <+: c'.items ∧
      CupBounds (c' :: cs) xs
  | _, _ => False

theorem CupBounds.append : ∀ {A B : List CTree} {cuA cuB : List (Word × List ℕ × List ℕ)}
    {x : Word × List ℕ × List ℕ} {a b : CTree}, CupBounds (A ++ [a]) cuA → CupBounds (b :: B) cuB →
    x.2.1.map Sum.inl <:+ a.items → x.2.2.reverse.map Sum.inl <+: b.items →
    CupBounds (A ++ a :: b :: B) (cuA ++ x :: cuB)
  | [], _, [], _, _, _, _, _, hB, h₁, h₂ => ⟨h₁, h₂, hB⟩
  | [], _, _ :: _, _, _, _, _, hA, _, _, _ => by simp [CupBounds] at hA
  | [u], B, [], cuB, x, a, b, hA, _, _, _ => by simp [CupBounds] at hA
  | [u], B, y :: cuA, cuB, x, a, b, hA, hB, h₁, h₂ => by
    obtain ⟨y₁, y₂, hA'⟩ := hA
    exact ⟨y₁, y₂, CupBounds.append (A := []) hA' hB h₁ h₂⟩
  | u :: v :: A, B, [], cuB, x, a, b, hA, _, _, _ => by simp [CupBounds] at hA
  | u :: v :: A, B, y :: cuA, cuB, x, a, b, hA, hB, h₁, h₂ => by
    obtain ⟨y₁, y₂, hA'⟩ := hA
    exact ⟨y₁, y₂, CupBounds.append (A := v :: A) hA' hB h₁ h₂⟩

theorem stackLeft_B {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    Decision.Even.Open.stackB (stackLeft ps block) = (cupBlock ps block).2.1.map Sum.inl := by
  induction hb with
  | nil => rfl
  | cons _ _ ih =>
    simp only [stackLeft, Decision.Even.Open.stackB, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append] at ih ⊢
    rw [ih]
    simp [cupBlock]

theorem stackRight_A {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    Decision.Even.Open.stackA (stackRight ps block) = (cupBlock ps block).2.2.reverse.map Sum.inl := by
  induction hb with
  | nil => rfl
  | cons _ _ ih =>
    simp only [stackRight, Decision.Even.Open.stackA, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    simp [cupBlock, List.reverse_flatten, List.map_reverse]

theorem stackLeft_A {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    Decision.Even.Open.stackA (stackLeft ps block) = Decision.Even.Open.stackA ps := by
  induction hb with
  | nil => rfl
  | cons _ _ ih =>
    simp only [stackLeft, Decision.Even.Open.stackA, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]

theorem stackRight_B {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    Decision.Even.Open.stackB (stackRight ps block) = Decision.Even.Open.stackB ps := by
  induction hb with
  | nil => rfl
  | cons _ _ ih =>
    simp only [stackRight, Decision.Even.Open.stackB, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append] at ih ⊢
    rw [ih]

theorem stackA_snoc_items (ps : StripStack) (x : Word × List ℕ × List ℕ) :
    Decision.Even.Open.stackA (ps ++ [x]) = Decision.Even.Open.stackA ps ++ x.2.1.map Sum.inl := by
  simp [Decision.Even.Open.stackA, List.flatMap_append]

theorem stackB_snoc_items (ps : StripStack) (x : Word × List ℕ × List ℕ) :
    Decision.Even.Open.stackB (ps ++ [x]) = x.2.2.map Sum.inl ++ Decision.Even.Open.stackB ps := by
  simp [Decision.Even.Open.stackB, List.flatMap_append]

/-- **The chains and cups of a normal form**: at least one chain, one cup fewer than chains, the first chain
starting with the first sides of the stack, the last ending with its second sides, and the cups at the ends of
consecutive chains. -/
theorem pushes_bounds : ∀ {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps X ch cu → (∃ c rest, ch = c :: rest ∧ Decision.Even.Open.stackA ps <+: c.items) ∧
      (∃ init l, ch = init ++ [l] ∧ Decision.Even.Open.stackB ps <:+ l.items) ∧ CupBounds ch cu := by
  intro ps X ch cu h
  induction h with
  | leaf ps k =>
    refine ⟨⟨_, [], rfl, ?_⟩, ⟨[], _, rfl, ?_⟩, trivial⟩ <;> rw [items_stackOn]
    · exact List.prefix_append_of_prefix (List.prefix_append _ _)
    · exact List.suffix_append _ _
  | decoder ps d a =>
    refine ⟨⟨_, [], rfl, ?_⟩, ⟨[], _, rfl, ?_⟩, trivial⟩ <;> rw [items_stackOn]
    · exact List.prefix_append_of_prefix (List.prefix_append _ _)
    · exact List.suffix_append _ _
  | nil ps =>
    refine ⟨⟨_, [], rfl, ?_⟩, ⟨[], _, rfl, ?_⟩, trivial⟩ <;> rw [items_stackOn]
    · exact List.prefix_append_of_prefix (List.prefix_append _ _)
    · exact List.suffix_append _ _
  | strip ps S a b c chains cups _ ih =>
    obtain ⟨⟨c₀, r₀, e₀, h₀⟩, ⟨i₀, l₀, e₁, h₁⟩, h₂⟩ := ih
    rw [stackA_snoc_items] at h₀
    rw [stackB_snoc_items] at h₁
    exact ⟨⟨c₀, r₀, e₀, (List.prefix_append _ _).trans h₀⟩, ⟨i₀, l₀, e₁, (List.suffix_append _ _).trans h₁⟩, h₂⟩
  | one ps c chains cups _ ih => exact ih
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
    obtain ⟨⟨c₀, r₀, e₀, h₀⟩, ⟨i₀, l₀, e₁, h₁⟩, h₂⟩ := ih₁
    obtain ⟨⟨c₁, r₁, e₂, h₃⟩, ⟨i₁, l₁, e₃, h₄⟩, h₅⟩ := ih₂
    rw [stackLeft_A hb] at h₀
    rw [stackLeft_B hb] at h₁
    rw [stackRight_A hb] at h₃
    rw [stackRight_B hb] at h₄
    refine ⟨⟨c₀, r₀ ++ chains', by rw [e₀]; rfl, h₀⟩, ⟨chains ++ i₁, l₁, by rw [e₃, List.append_assoc], h₄⟩, ?_⟩
    rw [e₁] at h₂ ⊢
    rw [e₂] at h₅ ⊢
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using CupBounds.append h₂ h₅ h₁ h₃


/-! ## The old contour from the chains -/

/-- **The chains joined at their cups**: the contour of the chains with the legs of every cup cut out (the last legs
of the chain before it and the first legs of the chain after it), the first `k` legs and the last `j` legs cut too. -/
def joinFT (k j : ℕ) : List CTree → List (Word × List ℕ × List ℕ) → List Decision.Even.Open.Item
  | [c], [] => (c.items.drop k).take ((c.items.drop k).length - j)
  | c :: c' :: cs, x :: xs => (c.items.drop k).take ((c.items.drop k).length - x.2.1.length) ++
      joinFT x.2.2.length j (c' :: cs) xs
  | _, _ => []

theorem joinFT_append : ∀ (k j : ℕ) (A B : List CTree) (cuA cuB : List (Word × List ℕ × List ℕ))
    (x : Word × List ℕ × List ℕ), A ≠ [] → B ≠ [] → cuA.length + 1 = A.length → cuB.length + 1 = B.length →
    joinFT k j (A ++ B) (cuA ++ x :: cuB) = joinFT k x.2.1.length A cuA ++ joinFT x.2.2.length j B cuB
  | _, _, [], _, _, _, _, h, _, _, _ => absurd rfl h
  | k, j, [a], b :: B, [], cuB, x, _, _, _, _ => by
    simp only [List.singleton_append, List.nil_append, joinFT]
  | k, j, [a], B, _ :: _, _, _, _, _, hA, _ => by simp at hA
  | k, j, a :: a' :: A, B, [], cuB, x, _, _, hA, _ => by simp at hA
  | k, j, a :: a' :: A, B, y :: cuA, cuB, x, _, hB, hA, hB' => by
    have ih := joinFT_append y.2.2.length j (a' :: A) B cuA cuB x (by simp) hB (by simpa using hA) hB'
    simp only [List.cons_append, List.cons_append] at ih ⊢
    rw [joinFT, joinFT, ih, List.append_assoc]

theorem pushes_length : ∀ {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps X ch cu → cu.length + 1 = ch.length := by
  intro ps X ch cu h
  induction h with
  | leaf | decoder | nil => rfl
  | strip _ _ _ _ _ _ _ _ ih => exact ih
  | one _ _ _ _ _ ih => exact ih
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [List.length_append, List.length_cons]
    omega

theorem pushes_ne_nil {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (h : Pushes ps X ch cu) : ch ≠ [] := by
  have := pushes_length h
  intro e; rw [e] at this; simp at this

theorem length_stackA_right {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    (Decision.Even.Open.stackA (stackRight ps block)).length = (cupBlock ps block).2.2.length := by
  rw [stackRight_A hb]; simp

theorem length_stackB_left {ps : StripStack} {block : List (List ℕ × List ℕ)} (hb : BlockOK ps block) :
    (Decision.Even.Open.stackB (stackLeft ps block)).length = (cupBlock ps block).2.1.length := by
  rw [stackLeft_B hb]; simp

theorem drop_take_mid {α : Type} (A M B : List α) (k j : ℕ) (hk : k ≤ A.length) (hj : j ≤ B.length) :
    ((A ++ M ++ B).drop k).take (((A ++ M ++ B).drop k).length - j) = A.drop k ++ M ++ B.take (B.length - j) := by
  rw [List.append_assoc, List.drop_append_of_le_length hk]
  have hl : (A.drop k ++ (M ++ B)).length - j = (A.drop k ++ M).length + (B.length - j) := by
    simp only [List.length_append, List.length_drop]; omega
  rw [hl, ← List.append_assoc, List.take_length_add_append]

/-- **The chains of a normal form joined at their cups are the contour of the tree** inside its stack. -/
theorem pushes_join : ∀ {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps X ch cu → ∀ k j, k ≤ (Decision.Even.Open.stackA ps).length →
      j ≤ (Decision.Even.Open.stackB ps).length →
      joinFT k j ch cu = (Decision.Even.Open.stackA ps).drop k ++ X.items ++
        (Decision.Even.Open.stackB ps).take ((Decision.Even.Open.stackB ps).length - j) := by
  intro ps X ch cu h
  induction h with
  | leaf ps k =>
    intro k' j hk hj
    simp only [joinFT, items_stackOn]
    exact drop_take_mid _ _ _ k' j hk hj
  | decoder ps d a =>
    intro k' j hk hj
    simp only [joinFT, items_stackOn]
    exact drop_take_mid _ _ _ k' j hk hj
  | nil ps =>
    intro k' j hk hj
    simp only [joinFT, items_stackOn]
    exact drop_take_mid _ _ _ k' j hk hj
  | strip ps S a b c chains cups _ ih =>
    intro k j hk hj
    have hk' : k ≤ (Decision.Even.Open.stackA (ps ++ [(S, a, b)])).length := by
      rw [stackA_snoc_items]; simp only [List.length_append]; omega
    have hj' : j ≤ (Decision.Even.Open.stackB (ps ++ [(S, a, b)])).length := by
      rw [stackB_snoc_items]; simp only [List.length_append]; omega
    rw [ih k j hk' hj', stackA_snoc_items, stackB_snoc_items, List.drop_append_of_le_length hk]
    have e : (b.map Sum.inl ++ Decision.Even.Open.stackB ps).take
        ((b.map Sum.inl ++ Decision.Even.Open.stackB ps).length - j) =
        b.map Sum.inl ++ (Decision.Even.Open.stackB ps).take ((Decision.Even.Open.stackB ps).length - j) := by
      have hl : (b.map Sum.inl ++ Decision.Even.Open.stackB ps).length - j =
          (b.map (Sum.inl : ℕ → Decision.Even.Open.Item)).length +
            ((Decision.Even.Open.stackB ps).length - j) := by
        simp only [List.length_append]; omega
      rw [hl, List.take_length_add_append]
    rw [e]
    simp only [CTree.items, List.append_assoc]
  | one ps c chains cups _ ih =>
    intro k j hk hj
    rw [ih k j hk hj]
    simp [CTree.items, CForest.items]
  | cons ps c c' cs block chains chains' cups cups' hb h₁ h₂ ih₁ ih₂ =>
    intro k j hk hj
    rw [joinFT_append k j chains chains' cups cups' _ (pushes_ne_nil h₁) (pushes_ne_nil h₂) (pushes_length h₁)
      (pushes_length h₂)]
    have a₁ := ih₁ k (cupBlock ps block).2.1.length (by rw [stackLeft_A hb]; exact hk)
      (by rw [length_stackB_left hb])
    have a₂ := ih₂ (cupBlock ps block).2.2.length j (by rw [length_stackA_right hb])
      (by rw [stackRight_B hb]; exact hj)
    rw [a₁, a₂, stackLeft_A hb, stackRight_B hb, length_stackB_left hb, ← length_stackA_right hb]
    simp only [Nat.sub_self, List.take_zero, List.drop_length, List.append_nil, List.nil_append]
    simp only [CTree.items, CForest.items, List.append_assoc]


/-! ## The chains cut at their cups -/

/-- **The chains cut at their cups**: each chain is the second side of the cup before it (reversed; `k` for the first
chain), its middle part, and the first side of the cup after it (`j` for the last chain). -/
def ChainSplit : List Decision.Even.Open.Item → List Decision.Even.Open.Item → List CTree →
    List (Word × List ℕ × List ℕ) → List (List Decision.Even.Open.Item) → Prop
  | k, j, [c], [], [m] => c.items = k ++ m ++ j
  | k, j, c :: c' :: cs, x :: xs, m :: ms => c.items = k ++ m ++ x.2.1.map Sum.inl ∧
      ChainSplit (x.2.2.reverse.map Sum.inl) j (c' :: cs) xs ms
  | _, _, _, _, _ => False

theorem ChainSplit.append : ∀ {k j y : List Decision.Even.Open.Item} {A B : List CTree}
    {cuA cuB : List (Word × List ℕ × List ℕ)} {mA mB : List (List Decision.Even.Open.Item)}
    (x : Word × List ℕ × List ℕ), ChainSplit k (x.2.1.map Sum.inl) A cuA mA →
    ChainSplit (x.2.2.reverse.map Sum.inl) j B cuB mB → ChainSplit k j (A ++ B) (cuA ++ x :: cuB) (mA ++ mB)
  | k, j, y, [], _, _, _, _, _, _, hA, _ => by simp [ChainSplit] at hA
  | k, j, y, [a], B, [], cuB, [m], mB, x, hA, hB => by
    cases B with
    | nil => cases mB <;> cases cuB <;> simp [ChainSplit] at hB
    | cons b B => exact ⟨hA, hB⟩
  | k, j, y, [a], B, [], cuB, [], mB, x, hA, _ => by simp [ChainSplit] at hA
  | k, j, y, [a], B, [], cuB, _ :: _ :: _, mB, x, hA, _ => by simp [ChainSplit] at hA
  | k, j, y, [a], B, _ :: _, cuB, _, mB, x, hA, _ => by simp [ChainSplit] at hA
  | k, j, y, a :: a' :: A, B, [], cuB, _, mB, x, hA, _ => by simp [ChainSplit] at hA
  | k, j, y, a :: a' :: A, B, z :: cuA, cuB, [], mB, x, hA, _ => by simp [ChainSplit] at hA
  | k, j, y, a :: a' :: A, B, z :: cuA, cuB, m :: mA, mB, x, hA, hB =>
    ⟨hA.1, ChainSplit.append (y := y) (A := a' :: A) x hA.2 hB⟩

theorem ChainSplit.first {k j : List Decision.Even.Open.Item} :
    ∀ {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)} {ms : List (List Decision.Even.Open.Item)},
    ChainSplit k j ch cu ms → ∀ (k' : List Decision.Even.Open.Item) (a : List Decision.Even.Open.Item),
      k = k' ++ a → ∃ ms', ChainSplit k' j ch cu ms' ∧ ms'.flatten = a ++ ms.flatten
  | [c], [], [m], h, k', a, e => ⟨[a ++ m], by simp only [ChainSplit] at h ⊢; rw [h, e]; simp, by simp⟩
  | c :: c' :: cs, x :: xs, m :: ms, h, k', a, e =>
    ⟨(a ++ m) :: ms, ⟨by rw [h.1, e]; simp, h.2⟩, by simp⟩
  | [], _, _, h, _, _, _ => by simp [ChainSplit] at h
  | [_], _ :: _, _, h, _, _, _ => by simp [ChainSplit] at h
  | [_], [], [], h, _, _, _ => by simp [ChainSplit] at h
  | [_], [], _ :: _ :: _, h, _, _, _ => by simp [ChainSplit] at h
  | _ :: _ :: _, [], _, h, _, _, _ => by simp [ChainSplit] at h
  | _ :: _ :: _, _ :: _, [], h, _, _, _ => by simp [ChainSplit] at h

theorem ChainSplit.last : ∀ {k j : List Decision.Even.Open.Item}
    {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)} {ms : List (List Decision.Even.Open.Item)},
    ChainSplit k j ch cu ms → ∀ (j' : List Decision.Even.Open.Item) (b : List Decision.Even.Open.Item),
      j = b ++ j' → ∃ ms', ChainSplit k j' ch cu ms' ∧ ms'.flatten = ms.flatten ++ b
  | k, j, [c], [], [m], h, j', b, e => ⟨[m ++ b], by simp only [ChainSplit] at h ⊢; rw [h, e]; simp, by simp⟩
  | k, j, c :: c' :: cs, x :: xs, m :: ms, h, j', b, e => by
    obtain ⟨ms', h₁, h₂⟩ := ChainSplit.last h.2 j' b e
    exact ⟨m :: ms', ⟨h.1, h₁⟩, by simp [h₂]⟩
  | _, _, [], _, _, h, _, _, _ => by simp [ChainSplit] at h
  | _, _, [_], _ :: _, _, h, _, _, _ => by simp [ChainSplit] at h
  | _, _, [_], [], [], h, _, _, _ => by simp [ChainSplit] at h
  | _, _, [_], [], _ :: _ :: _, h, _, _, _ => by simp [ChainSplit] at h
  | _, _, _ :: _ :: _, [], _, h, _, _, _ => by simp [ChainSplit] at h
  | _, _, _ :: _ :: _, _ :: _, [], h, _, _, _ => by simp [ChainSplit] at h

/-- **The chains of a normal form cut at their cups**: the middle parts make the contour of the tree. -/
theorem pushes_split : ∀ {ps : StripStack} {X : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps X ch cu → ∃ ms, ChainSplit (Decision.Even.Open.stackA ps) (Decision.Even.Open.stackB ps) ch cu ms ∧
      ms.flatten = X.items := by
  intro ps X ch cu h
  induction h with
  | leaf ps k => exact ⟨[[Sum.inr k]], by simp [ChainSplit, items_stackOn, CTree.items], by simp [CTree.items]⟩
  | decoder ps d a => exact ⟨[(CTree.decoder d a).items], by simp [ChainSplit, items_stackOn], by simp⟩
  | nil ps => exact ⟨[(CTree.copy .nil).items], by simp [ChainSplit, items_stackOn], by simp⟩
  | strip ps S a b c chains cups _ ih =>
    obtain ⟨ms, h₁, h₂⟩ := ih
    rw [stackA_snoc_items, stackB_snoc_items] at h₁
    obtain ⟨ms₁, h₃, h₄⟩ := h₁.first _ _ rfl
    obtain ⟨ms₂, h₅, h₆⟩ := h₃.last _ _ rfl
    refine ⟨ms₂, h₅, ?_⟩
    rw [h₆, h₄, h₂]
    simp [CTree.items]
  | one ps c chains cups _ ih =>
    obtain ⟨ms, h₁, h₂⟩ := ih
    exact ⟨ms, h₁, by rw [h₂]; simp [CTree.items, CForest.items]⟩
  | cons ps c c' cs block chains chains' cups cups' hb _ _ ih₁ ih₂ =>
    obtain ⟨m₁, a₁, a₂⟩ := ih₁
    obtain ⟨m₂, b₁, b₂⟩ := ih₂
    rw [stackLeft_A hb, stackLeft_B hb] at a₁
    rw [stackRight_A hb, stackRight_B hb] at b₁
    refine ⟨m₁ ++ m₂, ChainSplit.append (y := []) _ a₁ b₁, ?_⟩
    rw [List.flatten_append, a₂, b₂]
    simp [CTree.items, CForest.items]

end SymPlGH.Paper.Section14Record
