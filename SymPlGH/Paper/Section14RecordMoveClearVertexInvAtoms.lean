module

public import SymPlGH.Paper.Section14RecordMoveClearVertexChains

/-!
# The contour of a cleared tree read on the old contour (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

Clearing a tree moves every crossing down to the leaves (`RTree.bare`). The contour of the cleared tree, with the
gaps between its chains (`chainToks`), reads the old contour with the cups inserted: every item of a chain spells a
run of *atoms* (`CAtom`): items of the old tree (with the passage of their crossing), and the two halves of the cup of
a gap. Between two chains below a stack whose string is the node `P`, the first half of the cup of `P` ends the last
item of the first chain and the second half starts the first item of the next.

* `RTree.midA`: the atoms of the clearing of a tree below a stack (the cups at the gaps between its chains);
* `TA`: a contour of the cleared tree spells a list of atoms, item by item (corners and gaps in place);
* `RTree.bare_TA`: the contour of the cleared tree spells the atoms of the tree between the atoms of the two sides of
  the stack;
* `RTree.clean_midA`: without the cups and the gaps, the atoms are the old contour (`RTree.oatoms`);
* `RTree.cupped_midA`: the cups stand at the gaps (`Cupped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Atoms -/

/-- **An atom of the contour of a cleared tree**: an item of the old tree with the passage of its crossing, the first
or the second half of the cup of a node of the program, a gap between chains, or a corner leaf. -/
inductive CAtom
  | old (it : RItem) (inv : Bool)
  | cupA (P : ℕ)
  | cupB (P : ℕ)
  | gapM (g : Option ℕ)
  | corner (c : ℕ)

/-- The string of an item of a tree, with the passage `inv` of its crossing. -/
def itemWordS (ws : WordProgram) (it : RItem) (inv : Bool) : Word :=
  match it.side with
  | some false => WordNode.dualWord (crossWord ws it.node inv)
  | some true => crossWord ws it.node inv
  | none => ws.word it.node

/-- The letters of an atom: the string of an old item, the string of the node of a cup and its dual. -/
def CAtom.word (ws : WordProgram) : CAtom → Word
  | .old it inv => itemWordS ws it inv
  | .cupA P => ws.word P
  | .cupB P => WordNode.dualWord (ws.word P)
  | .gapM _ => []
  | .corner _ => []

/-- The letters of a list of atoms. -/
def atomsWord (ws : WordProgram) (A : List CAtom) : Word := A.flatMap (CAtom.word ws)

/-- An atom that spells letters of an item: an old item or a half of a cup. -/
def CAtom.IsLetter : CAtom → Prop
  | .old _ _ => True
  | .cupA _ => True
  | .cupB _ => True
  | _ => False

/-- An atom kept by `cleanA`: an old item or a corner. -/
def CAtom.kept : CAtom → Bool
  | .old _ _ => true
  | .corner _ => true
  | _ => false

/-- The atoms without the cups and the gaps. -/
def cleanA (A : List CAtom) : List CAtom := A.filter CAtom.kept

/-- **A contour spells a list of atoms**: every item its run of letter atoms (with the letters of its string, the
passages of new crossings being the passage), every corner the corner, every gap the gap. -/
inductive TA (ws : WordProgram) : List CTok → List CAtom → Prop
  | nil : TA ws [] []
  | item (it : RItem) (ch : List CAtom) (T : List CTok) (A : List CAtom) :
      itemWordS ws it false = atomsWord ws ch → (∀ a ∈ ch, a.IsLetter) → TA ws T A →
      TA ws (.item it :: T) (ch ++ A)
  | corner (c : ℕ) (T : List CTok) (A : List CAtom) : TA ws T A → TA ws (.corner c :: T) (.corner c :: A)
  | gap (g : Option ℕ) (T : List CTok) (A : List CAtom) : TA ws T A → TA ws (.gap g :: T) (.gapM g :: A)

theorem TA.append {ws : WordProgram} : ∀ {T₁ T₂ : List CTok} {A₁ A₂ : List CAtom}, TA ws T₁ A₁ → TA ws T₂ A₂ →
    TA ws (T₁ ++ T₂) (A₁ ++ A₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .item it ch T A hw hl h₁, h => by
    rw [List.cons_append, List.append_assoc]; exact .item it ch _ _ hw hl (h₁.append h)
  | _, _, _, _, .corner c T A h₁, h => .corner c _ _ (h₁.append h)
  | _, _, _, _, .gap g T A h₁, h => .gap g _ _ (h₁.append h)

/-- **The cups stand at the gaps**: the atoms are old items and corners, gaps without a node, and gaps with the node
`P` between the two halves of the cup of `P`. -/
inductive Cupped : List CAtom → Prop
  | nil : Cupped []
  | old (it : RItem) (inv : Bool) (A : List CAtom) : Cupped A → Cupped (.old it inv :: A)
  | corner (c : ℕ) (A : List CAtom) : Cupped A → Cupped (.corner c :: A)
  | gapNone (A : List CAtom) : Cupped A → Cupped (.gapM none :: A)
  | cup (P : ℕ) (A : List CAtom) : Cupped A → Cupped (.cupA P :: .gapM (some P) :: .cupB P :: A)

theorem Cupped.append : ∀ {A B : List CAtom}, Cupped A → Cupped B → Cupped (A ++ B)
  | _, _, .nil, h => h
  | _, _, .old it inv A h₁, h => .old it inv _ (h₁.append h)
  | _, _, .corner c A h₁, h => .corner c _ (h₁.append h)
  | _, _, .gapNone A h₁, h => .gapNone _ (h₁.append h)
  | _, _, .cup P A h₁, h => .cup P _ (h₁.append h)

/-! ## The atoms of a tree -/

mutual
/-- **The old contour of a tree as atoms**: its items with the passages of their crossings, and its corners. -/
def RTree.oatoms : RTree → List CAtom
  | .equality cs => cs.oatoms
  | .crossing key p inv c => .old ⟨key, some false, p⟩ inv :: (c.oatoms ++ [.old ⟨key, some true, p⟩ inv])
  | .readout key _ p _ => [.old ⟨key, none, p⟩ false]
  | .corner c => [.corner c]

/-- The old contour of a forest as atoms. -/
def RForest.oatoms : RForest → List CAtom
  | .nil => []
  | .cons t rest => t.oatoms ++ rest.oatoms
end

/-- The atoms between two chains below a stack: the cup of its node at a gap, or a bare gap. -/
def junction : Option ℕ → List CAtom
  | some P => [.cupA P, .gapM (some P), .cupB P]
  | none => [.gapM none]

mutual
/-- **The atoms of the clearing of a tree below a stack** whose string is the node `acc`: the old contour with the
junction of the stack between the chains of consecutive further legs of an equality tensor. -/
def RTree.midA : Option ℕ → RTree → BState → List CAtom
  | _, .equality .nil, _ => []
  | acc, .equality (.cons t rest), s => RForest.midA acc (.cons t rest) s
  | acc, .crossing key p inv c, s =>
    .old ⟨key, some false, p⟩ inv ::
      (RTree.midA (some (pushNode s.1 acc p inv).1) c ((pushNode s.1 acc p inv).2, s.2) ++
        [.old ⟨key, some true, p⟩ inv])
  | _, .readout key _ z _, _ => [.old ⟨key, none, z⟩ false]
  | _, .corner c, _ => [.corner c]

/-- The atoms of the clearing of a forest below a stack. -/
def RForest.midA : Option ℕ → RForest → BState → List CAtom
  | _, .nil, _ => []
  | acc, .cons t .nil, s => RTree.midA acc t s
  | acc, .cons t (.cons t' rest), s =>
    RTree.midA acc t s ++ junction acc ++ RForest.midA acc (.cons t' rest) (RTree.bare acc t s).2
end

/-! ## Without the cups: the old contour -/

theorem cleanA_append (A B : List CAtom) : cleanA (A ++ B) = cleanA A ++ cleanA B := List.filter_append ..

theorem cleanA_junction (acc : Option ℕ) : cleanA (junction acc) = [] := by
  cases acc <;> rfl

mutual
theorem RTree.clean_midA : ∀ (acc : Option ℕ) (t : RTree) (s : BState), cleanA (t.midA acc s) = t.oatoms
  | _, .equality .nil, _ => rfl
  | acc, .equality (.cons t rest), s => by
    rw [RTree.midA, RTree.oatoms]; exact RForest.clean_midA acc (.cons t rest) s
  | acc, .crossing key p inv c, s => by
    rw [RTree.midA, RTree.oatoms, cleanA, List.filter_cons]
    simp only [CAtom.kept, ite_true]
    rw [← cleanA, cleanA_append, RTree.clean_midA]
    rfl
  | _, .readout _ _ _ _, _ => rfl
  | _, .corner _, _ => rfl

theorem RForest.clean_midA : ∀ (acc : Option ℕ) (cs : RForest) (s : BState), cleanA (cs.midA acc s) = cs.oatoms
  | _, .nil, _ => rfl
  | acc, .cons t .nil, s => by
    rw [RForest.midA, RForest.oatoms, RForest.oatoms, List.append_nil]; exact RTree.clean_midA acc t s
  | acc, .cons t (.cons t' rest), s => by
    rw [RForest.midA, cleanA_append, cleanA_append, cleanA_junction, RTree.clean_midA, RForest.clean_midA]
    simp [RForest.oatoms]
end

mutual
theorem RTree.cupped_midA : ∀ (acc : Option ℕ) (t : RTree) (s : BState), Cupped (t.midA acc s)
  | _, .equality .nil, _ => .nil
  | acc, .equality (.cons t rest), s => by rw [RTree.midA]; exact RForest.cupped_midA acc (.cons t rest) s
  | acc, .crossing key p inv c, s => by
    rw [RTree.midA]
    exact .old _ _ _ ((RTree.cupped_midA _ c _).append (.old _ _ _ .nil))
  | _, .readout _ _ _ _, _ => .old _ _ _ .nil
  | _, .corner _, _ => .corner _ _ .nil

theorem RForest.cupped_midA : ∀ (acc : Option ℕ) (cs : RForest) (s : BState), Cupped (cs.midA acc s)
  | _, .nil, _ => .nil
  | acc, .cons t .nil, s => by rw [RForest.midA]; exact RTree.cupped_midA acc t s
  | acc, .cons t (.cons t' rest), s => by
    rw [RForest.midA]
    refine ((RTree.cupped_midA acc t s).append ?_).append (RForest.cupped_midA acc _ _)
    cases acc with
    | none => exact .gapNone _ .nil
    | some P => exact .cup P _ .nil
end

/-! ## The contour of the cleared tree spells the atoms -/

mutual
theorem RTree.bareGaps_length : ∀ (t : RTree) (acc : Option ℕ) (s : BState),
    (t.bareGaps acc s).length + 1 = (t.bare acc s).1.length
  | .equality .nil, none, _ => rfl
  | .equality .nil, some _, _ => rfl
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]; exact RForest.bareGaps_length (.cons t rest) acc s (fun h => by cases h)
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]; exact RTree.bareGaps_length c _ _
  | .readout _ _ _ _, none, _ => rfl
  | .readout _ _ _ _, some _, _ => rfl
  | .corner _, none, _ => rfl
  | .corner _, some _, _ => rfl

theorem RForest.bareGaps_length : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), cs ≠ .nil →
    (cs.bareGaps acc s).length + 1 = (cs.bare acc s).1.length
  | .nil, _, _, h => absurd rfl h
  | .cons t .nil, acc, s, _ => by
    rw [RForest.bare_cons]
    simp only [RForest.bareGaps, RForest.bare, List.append_nil]
    exact RTree.bareGaps_length t acc s
  | .cons t (.cons t' rest), acc, s, _ => by
    rw [RForest.bare_cons]
    simp only [RForest.bareGaps, List.length_append, List.length_cons]
    have h₁ := RTree.bareGaps_length t acc s
    have h₂ := RForest.bareGaps_length (.cons t' rest) acc (t.bare acc s).2 (fun h => by cases h)
    omega
end

theorem chainToks_append : ∀ (A B : List RTree) (gA gB : List (Option ℕ)) (g : Option ℕ), A ≠ [] → B ≠ [] →
    gA.length + 1 = A.length → chainToks (A ++ B) (gA ++ g :: gB) = chainToks A gA ++ CTok.gap g :: chainToks B gB
  | [], _, _, _, _, h, _, _ => absurd rfl h
  | [c], b :: bs, [], gB, g, _, _, _ => by simp [chainToks]
  | [_], [], _, _, _, _, h, _ => absurd rfl h
  | [_], _, _ :: _, _, _, _, _, h => by simp at h
  | c :: c' :: cs, B, g₀ :: gs, gB, g, _, hB, hl => by
    have ih := chainToks_append (c' :: cs) B gs gB g (List.cons_ne_nil _ _) hB (by simp at hl ⊢; omega)
    simp only [List.cons_append, chainToks] at ih ⊢
    rw [ih]
    simp
  | _ :: _ :: _, _, [], _, _, _, _, h => by simp at h

theorem atomsWord_append (ws : WordProgram) (A B : List CAtom) :
    atomsWord ws (A ++ B) = atomsWord ws A ++ atomsWord ws B := by
  simp [atomsWord]

theorem RTree.bare_ne_nil : ∀ (t : RTree) (acc : Option ℕ) (s : BState), (t.bare acc s).1 ≠ [] := by
  intro t acc s h
  have := RTree.bareGaps_length t acc s
  rw [h] at this
  simp at this

theorem RForest.bare_ne_nil (cs : RForest) (acc : Option ℕ) (s : BState) (h : cs ≠ .nil) : (cs.bare acc s).1 ≠ [] := by
  intro h'
  have := RForest.bareGaps_length cs acc s h
  rw [h'] at this
  simp at this

theorem word_ext {W V : WordProgram} (h : ∃ more, W = V ++ more) {p : ℕ} (hp : p < V.length) :
    W.word p = V.word p := by
  obtain ⟨more, rfl⟩ := h; exact WordProgram.word_append V more hp

theorem ext_trans {W V U : WordProgram} (h₁ : ∃ more, W = V ++ more) (h₂ : ∃ more, V = U ++ more) :
    ∃ more, W = U ++ more := by
  obtain ⟨m₁, rfl⟩ := h₁; obtain ⟨m₂, rfl⟩ := h₂; exact ⟨m₂ ++ m₁, by simp⟩

theorem accWord_ext {W V : WordProgram} (h : ∃ more, W = V ++ more) {acc : Option ℕ}
    (hacc : ∀ P, acc = some P → P < V.length) : accWord W acc = accWord V acc := by
  cases acc with
  | none => rfl
  | some P => exact word_ext h (hacc P rfl)

mutual
/-- **The contour of the cleared tree spells its atoms**, between atoms of the two sides of the stack (the letters
of its string, dual first), in every program that extends the program of the clearing. -/
theorem RTree.bare_TA : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (W : WordProgram) (L R : List CAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    (∀ a ∈ L, a.IsLetter) → (∀ a ∈ R, a.IsLetter) →
    atomsWord W L = WordNode.dualWord (accWord W acc) → atomsWord W R = accWord W acc →
    TA W (chainToks (t.bare acc s).1 (t.bareGaps acc s)) (L ++ t.midA acc s ++ R)
  | .equality .nil, none, s, W, L, R, _, _, _, _, hLR, _, _, _, _ => by
    obtain ⟨rfl, rfl⟩ := hLR rfl
    exact .nil
  | .equality .nil, some P, s, W, L, R, _, _, _, _, _, hL, hR, wL, wR => by
    simp only [RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RForest.toks, RTree.midA, List.append_nil,
      List.nil_append]
    have := TA.item (ws := W) ⟨s.2, some false, P⟩ L _ _ (by simp [itemWordS, crossWord, wL, accWord]) hL
      (TA.item (ws := W) ⟨s.2, some true, P⟩ R [] [] (by simp [itemWordS, crossWord, wR, accWord]) hR .nil)
    simpa using this
  | .equality (.cons t rest), acc, s, W, L, R, hB, hn, hacc, hW, hLR, hL, hR, wL, wR => by
    have := RForest.bare_TA (.cons t rest) acc s W L R (fun h => by cases h) hB hn hacc
      (by rw [← RTree.bare_equality_cons]; exact hW) hLR hL hR wL wR
    rw [RTree.bare_equality_cons]
    simpa only [RTree.bareGaps, RTree.midA] using this
  | .crossing key p inv c, acc, s, W, L, R, hB, hn, hacc, hW, _, hL, hR, wL, wR => by
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW ⊢
    have hc := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hc.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : W.word (pushNode s.1 acc p inv).1 = crossWord W p inv ++ accWord W acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    have ih := RTree.bare_TA c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) W
      (L ++ [.old ⟨key, some false, p⟩ inv]) ([.old ⟨key, some true, p⟩ inv] ++ R) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt) hW (fun h => by cases h)
      (by intro a ha; simp only [List.mem_append, List.mem_singleton] at ha; rcases ha with ha | rfl
          · exact hL a ha
          · trivial)
      (by intro a ha; simp only [List.mem_append, List.mem_singleton] at ha; rcases ha with rfl | ha
          · trivial
          · exact hR a ha)
      (by rw [atomsWord_append, wL]; simp [atomsWord, CAtom.word, itemWordS, accWord, ePn])
      (by rw [atomsWord_append, wR]; simp [atomsWord, CAtom.word, itemWordS, accWord, ePn])
    simp only [RTree.bareGaps, RTree.midA]
    simpa [List.append_assoc] using ih
  | .readout key k z d, none, s, W, L, R, _, _, _, _, hLR, _, _, _, _ => by
    obtain ⟨rfl, rfl⟩ := hLR rfl
    simp only [RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RTree.midA, List.nil_append, List.append_nil]
    have := TA.item (ws := W) ⟨key, none, z⟩ [.old ⟨key, none, z⟩ false] [] [] (by simp [atomsWord, CAtom.word, itemWordS])
      (by simp [CAtom.IsLetter]) .nil
    simpa using this
  | .readout key k z d, some P, s, W, L, R, hB, hn, hacc, hW, _, hL, hR, wL, wR => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    simp only [RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RTree.midA] at hW ⊢
    have hw := word_absorbNodes s.1 P z false hP hz
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hW ⟨absorbNodes s.1 P z false, rfl⟩
    have e : W.word (s.1.length + 2) = WordNode.dualWord (W.word P) ++ W.word z ++ W.word P := by
      rw [word_ext hW (by simp [absorbNodes]), hw, word_ext hW₀ hP, word_ext hW₀ hz]
      simp [crossWord]
    have := TA.item (ws := W) ⟨s.2, none, s.1.length + 2⟩ (L ++ [.old ⟨key, none, z⟩ false] ++ R) [] []
      (by
        rw [atomsWord_append, atomsWord_append, wL, wR]
        simp [itemWordS, atomsWord, CAtom.word, e, accWord])
      (by
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (ha | rfl) | ha
        · exact hL a ha
        · trivial
        · exact hR a ha) .nil
    simpa using this
  | .corner c, none, s, W, L, R, _, _, _, _, hLR, _, _, _, _ => by
    obtain ⟨rfl, rfl⟩ := hLR rfl
    simp only [RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RTree.midA, List.nil_append, List.append_nil]
    exact .corner c _ _ .nil
  | .corner c, some P, s, W, L, R, _, _, _, _, _, hL, hR, wL, wR => by
    simp only [RTree.bare, RTree.bareGaps, chainToks, RTree.toks, RTree.midA]
    have := TA.item (ws := W) ⟨s.2, some false, P⟩ L _ _ (by simp [itemWordS, crossWord, wL, accWord]) hL
      (TA.corner (ws := W) c _ _ (TA.item (ws := W) ⟨s.2, some true, P⟩ R [] [] (by simp [itemWordS, crossWord, wR, accWord]) hR .nil))
    simpa using this

/-- The contour of a cleared forest spells its atoms. -/
theorem RForest.bare_TA : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (W : WordProgram) (L R : List CAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    (∀ a ∈ L, a.IsLetter) → (∀ a ∈ R, a.IsLetter) →
    atomsWord W L = WordNode.dualWord (accWord W acc) → atomsWord W R = accWord W acc →
    TA W (chainToks (cs.bare acc s).1 (cs.bareGaps acc s)) (L ++ cs.midA acc s ++ R)
  | .nil, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, W, L, R, _, hB, hn, hacc, hW, hLR, hL, hR, wL, wR => by
    rw [RForest.bare_cons] at hW ⊢
    simp only [RForest.bare, List.append_nil] at hW ⊢
    simp only [RForest.bareGaps, RForest.midA]
    exact RTree.bare_TA t acc s W L R hB hn.1 hacc hW hLR hL hR wL wR
  | .cons t (.cons t' rest), acc, s, W, L, R, _, hB, hn, hacc, hW, hLR, hL, hR, wL, wR => by
    rw [RForest.bare_cons] at hW ⊢
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, W = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hWt hm₁
    have hJ : ∃ J₁ J₂ : List CAtom, junction acc = J₁ ++ .gapM acc :: J₂ ∧ (acc = none → J₁ = [] ∧ J₂ = []) ∧
        (∀ a ∈ J₁, a.IsLetter) ∧ (∀ a ∈ J₂, a.IsLetter) ∧ atomsWord W J₁ = accWord W acc ∧
        atomsWord W J₂ = WordNode.dualWord (accWord W acc) := by
      cases acc with
      | none => exact ⟨[], [], rfl, fun _ => ⟨rfl, rfl⟩, by simp, by simp, rfl, rfl⟩
      | some P =>
        exact ⟨[.cupA P], [.cupB P], rfl, (fun h => by cases h), (by simp [CAtom.IsLetter]),
          (by simp [CAtom.IsLetter]), (by simp [atomsWord, CAtom.word, accWord]),
          (by simp [atomsWord, CAtom.word, accWord])⟩
    obtain ⟨J₁, J₂, hJe, hJn, hJ₁, hJ₂, wJ₁, wJ₂⟩ := hJ
    have ih₁ := RTree.bare_TA t acc s W L J₁ hB hn.1 hacc hWt
      (fun h => ⟨(hLR h).1, (hJn h).1⟩) hL hJ₁ wL wJ₁
    have ih₂ := RForest.bare_TA (.cons t' rest) acc (t.bare acc s).2 W J₂ R (fun h => by cases h) hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW
      (fun h => ⟨(hJn h).2, (hLR h).2⟩) hJ₂ hR
      wJ₂ wR
    simp only [RForest.bareGaps, RForest.midA]
    rw [chainToks_append _ _ _ _ _ (RTree.bare_ne_nil t acc s)
      (RForest.bare_ne_nil _ acc _ (fun h => by cases h)) (RTree.bareGaps_length t acc s), hJe]
    have := ih₁.append (TA.gap acc _ _ ih₂)
    simpa [List.append_assoc] using this
end

end SymPlGH.Paper.Section14Record
