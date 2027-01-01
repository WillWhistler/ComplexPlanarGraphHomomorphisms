module

public import SymPlGH.Paper.Section14RecordMoveShaded

/-!
# The pieces of a written string (proof of Lemma 14.23, `Boxes`)

The string of a list of items is written on the program from its last item (`pushAll`): a dual is written for each
item read against its node. The **piece** of an item is the node of the program that reads the string of the item
inside the written string: the node itself for an item read along its node, and for an item read against its node
the dual written for it (`pushAllPieces`, `pushAllPieces_spec`). The pieces of the strings of the trees of the left
side are those of each string, written one after the other (`leftPieces`, `leftPieces_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The pieces of the string of a list of items** written by `pushAll`: for each item its node, or the dual written
for it when it is read against its node. -/
def pushAllPieces (ws : WordProgram) : List (ℕ × Bool) → List ℕ
  | [] => []
  | x :: xs => (if x.2 then (pushAll ws xs).2.length else x.1) :: pushAllPieces ws xs

theorem pushAllPieces_nil (ws : WordProgram) : pushAllPieces ws [] = [] := rfl

theorem pushAllPieces_cons (ws : WordProgram) (x : ℕ × Bool) (xs : List (ℕ × Bool)) :
    pushAllPieces ws (x :: xs) = (if x.2 then (pushAll ws xs).2.length else x.1) :: pushAllPieces ws xs := rfl

theorem length_pushAllPieces (ws : WordProgram) : ∀ l : List (ℕ × Bool), (pushAllPieces ws l).length = l.length
  | [] => rfl
  | _ :: xs => by simp [pushAllPieces, length_pushAllPieces ws xs]

/-- The written program extends the old one. -/
theorem pushAll_extends' (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
    obtain ⟨m, hm⟩ := pushAll_extends' ws xs
    have h : ∃ m', (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2 = (pushAll ws xs).2 ++ m' := by
      rcases (pushAll ws xs).1 with _ | P <;> cases x.2 <;> simp only [pushNodeS] <;>
        first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ := h
    exact ⟨m ++ m', by simp only [pushAll]; rw [hm', hm, List.append_assoc]⟩

/-- **The piece of each item of a written string** (proof of Lemma 14.23, `Boxes`): an item read along its node is
its own piece; for an item read against its node the piece is the dual of its node written by `pushAll`, a new node
of the program; in both cases the piece reads the string of the item. -/
theorem pushAllPieces_spec {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) →
      (pushAllPieces ws l).length = l.length ∧
      ∀ j < l.length,
        ((l.getD j (0, false)).2 = false → (pushAllPieces ws l).getD j 0 = (l.getD j (0, false)).1) ∧
        ((l.getD j (0, false)).2 = true → ws.length ≤ (pushAllPieces ws l).getD j 0 ∧
          (pushAllPieces ws l).getD j 0 < (pushAll ws l).2.length ∧
          (pushAll ws l).2.getD ((pushAllPieces ws l).getD j 0) .empty = .dual (l.getD j (0, false)).1) ∧
        (pushAllPieces ws l).getD j 0 < (pushAll ws l).2.length ∧
        (pushAll ws l).2.word ((pushAllPieces ws l).getD j 0) =
          crossWord ws (l.getD j (0, false)).1 (l.getD j (0, false)).2
  | [], _ => ⟨rfl, fun j hj => absurd hj (by simp)⟩
  | x :: xs, hl => by
    refine ⟨length_pushAllPieces ws _, ?_⟩
    have hxs : ∀ y ∈ xs, y.1 < ws.length := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨⟨m, hm⟩, hB', hacc, -, -⟩ := pushAll_spec hB xs hxs
    have hx : x.1 < ws.length := hl x List.mem_cons_self
    set ws' := (pushAll ws xs).2 with hws'
    obtain ⟨⟨m', hm'⟩, -, -, -, -⟩ := pushNodeS_spec hB' (pushAll ws xs).1 x.2
      (show x.1 < ws'.length by rw [hm, List.length_append]; omega) hacc
    have hfin : (pushAll ws (x :: xs)).2 = ws' ++ m' := by
      show (pushNodeS ws' (pushAll ws xs).1 x.1 x.2).2 = _
      exact hm'
    have hlen' : ws.length ≤ ws'.length := by rw [hm, List.length_append]; omega
    have hword : ∀ q < ws'.length, (pushAll ws (x :: xs)).2.word q = ws'.word q := fun q hq => by
      rw [hfin]; exact WordProgram.word_append _ _ hq
    have hgetD : ∀ q < ws'.length, (pushAll ws (x :: xs)).2.getD q .empty = ws'.getD q .empty := fun q hq => by
      rw [hfin, List.getD_append _ _ _ _ hq]
    have hold : ∀ q < ws.length, ws'.word q = ws.word q := fun q hq => by
      rw [hm]; exact WordProgram.word_append _ _ hq
    intro j hj
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, pushAllPieces, ← hws']
      cases hb : x.2
      · simp only [Bool.false_eq_true, ite_false, true_implies, false_implies, and_true, true_and]
        have hlt : x.1 < ws'.length := by omega
        refine ⟨by rw [hfin, List.length_append]; omega, ?_⟩
        rw [hword _ hlt, hold _ hx]; simp [crossWord]
      · simp only [ite_true, Bool.true_eq_false, false_implies, true_implies, true_and]
        have hfin2 : ∃ m'', (pushAll ws (x :: xs)).2 = (ws' ++ [.dual x.1]) ++ m'' := by
          show ∃ m'', (pushNodeS ws' (pushAll ws xs).1 x.1 x.2).2 = _
          rw [hb]
          rcases (pushAll ws xs).1 with _ | P
          · exact ⟨[], by simp [pushNodeS]⟩
          · exact ⟨[.cat ws'.length P], by simp [pushNodeS]⟩
        obtain ⟨m'', hm''⟩ := hfin2
        have hlt : ws'.length < (ws' ++ [WordNode.dual x.1]).length := by simp
        have hlt2 : ws'.length < (pushAll ws (x :: xs)).2.length := by
          rw [hm'', List.length_append]; omega
        have hw : (pushAll ws (x :: xs)).2.word ws'.length = WordNode.dualWord (ws.word x.1) := by
          rw [hm'', WordProgram.word_append _ _ hlt, word_snoc]
          show WordNode.dualWord (ws'.word x.1) = _
          rw [hold _ hx]
        refine ⟨⟨hlen', hlt2, ?_⟩, hlt2, by rw [hw]; simp [crossWord]⟩
        rw [hm'', List.getD_append _ _ _ _ hlt]
        simp
    | succ k =>
      have hk : k < xs.length := by simpa using hj
      obtain ⟨_, ih⟩ := pushAllPieces_spec hB xs hxs
      obtain ⟨i₁, i₂, i₃, i₄⟩ := ih k hk
      simp only [List.getD_cons_succ, pushAllPieces]
      simp only [← hws'] at i₂ i₃ i₄ ⊢
      refine ⟨i₁, fun h => ?_, ?_, ?_⟩
      · obtain ⟨a, b, c⟩ := i₂ h
        exact ⟨a, by rw [hfin, List.length_append]; omega, by rw [hgetD _ b]; exact c⟩
      · rw [hfin, List.length_append]; omega
      · rw [hword _ i₃]; exact i₄

/-- **The string of the pieces** is the string of the items, read on every program that extends the written one,
and every piece is a node of the written program. -/
theorem pushAllPieces_word {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → ∀ {ws' : WordProgram},
      (∃ more, ws' = (pushAll ws l).2 ++ more) →
      (∀ p ∈ pushAllPieces ws l, p < (pushAll ws l).2.length) ∧
        (pushAllPieces ws l).flatMap ws'.word = itemsString ws l
  | [], _, _, _ => ⟨by simp [pushAllPieces], by simp [pushAllPieces, itemsString]⟩
  | x :: xs, hl, ws', ⟨more, hws'⟩ => by
    have hxs : ∀ y ∈ xs, y.1 < ws.length := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨-, h⟩ := pushAllPieces_spec hB (x :: xs) hl
    obtain ⟨-, -, h₃, h₄⟩ := h 0 (by simp)
    have hstep : ∃ m', (pushAll ws (x :: xs)).2 = (pushAll ws xs).2 ++ m' := by
      show ∃ m', (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2 = _
      rcases (pushAll ws xs).1 with _ | P <;> cases x.2 <;> simp only [pushNodeS] <;>
        first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ := hstep
    obtain ⟨r₁, r₂⟩ := pushAllPieces_word hB xs hxs (ws' := ws') ⟨m' ++ more, by rw [hws', hm', List.append_assoc]⟩
    have hlen : (pushAll ws xs).2.length ≤ (pushAll ws (x :: xs)).2.length := by
      rw [hm', List.length_append]; omega
    simp only [List.getD_cons_zero] at h₃ h₄
    rw [pushAllPieces_cons, List.getD_cons_zero] at h₃ h₄
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [pushAllPieces_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h₃
      · have := r₁ p hp; omega
    · rw [pushAllPieces_cons, List.flatMap_cons, r₂, hws', WordProgram.word_append _ _ h₃, h₄]
      simp [itemsString]

/-- **Each piece reads the string of its item**, on every program that extends the written one. -/
theorem pushAllPieces_forall₂ {ws : WordProgram} (hB : Backward ws) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → ∀ {ws' : WordProgram},
      (∃ more, ws' = (pushAll ws l).2 ++ more) →
      List.Forall₂ (fun p x => p < ws'.length ∧ ws'.word p = crossWord ws' x.1 x.2) (pushAllPieces ws l) l
  | [], _, _, _ => .nil
  | x :: xs, hl, ws', ⟨more, hws'⟩ => by
    have hxs : ∀ y ∈ xs, y.1 < ws.length := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨-, h⟩ := pushAllPieces_spec hB (x :: xs) hl
    obtain ⟨-, -, h₃, h₄⟩ := h 0 (by simp)
    simp only [pushAllPieces_cons, List.getD_cons_zero] at h₃ h₄
    have hstep : ∃ m', (pushAll ws (x :: xs)).2 = (pushAll ws xs).2 ++ m' := by
      show ∃ m', (pushNodeS (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2).2 = _
      rcases (pushAll ws xs).1 with _ | P <;> cases x.2 <;> simp only [pushNodeS] <;>
        first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ := hstep
    obtain ⟨m, hm⟩ := pushAll_extends' ws (x :: xs)
    rw [pushAllPieces_cons]
    refine .cons ⟨?_, ?_⟩ (pushAllPieces_forall₂ hB xs hxs ⟨m' ++ more, by rw [hws', hm', List.append_assoc]⟩)
    · rw [hws', List.length_append]; omega
    · have hx : x.1 < ws.length := hl x List.mem_cons_self
      have hc : crossWord ws' x.1 x.2 = crossWord ws x.1 x.2 := by
        unfold crossWord
        rw [hws', hm, List.append_assoc, WordProgram.word_append _ _ hx]
      rw [hc, hws', WordProgram.word_append _ _ h₃, h₄]

/-- **Pieces that read the strings of the items** read the string of the items, and are nodes of the program. -/
theorem flatMap_word_of_forall₂ {ws : WordProgram} : ∀ {pn : List ℕ} {l : List (ℕ × Bool)},
    List.Forall₂ (fun p x => p < ws.length ∧ ws.word p = crossWord ws x.1 x.2) pn l →
    pn.flatMap ws.word = itemsString ws l ∧ ∀ q ∈ pn, q < ws.length
  | [], [], .nil => ⟨rfl, by simp⟩
  | q :: pn, x :: l, .cons h hs => by
    obtain ⟨e, hq⟩ := flatMap_word_of_forall₂ hs
    refine ⟨?_, fun q' hq' => ?_⟩
    · rw [List.flatMap_cons, e, h.2]; simp [itemsString]
    · rcases List.mem_cons.mp hq' with rfl | hq'
      · exact h.1
      · exact hq q' hq'

/-! ## The pieces of the strings of the trees of the left side -/

/-- **The pieces of the strings of the trees of the left side**, written one after the other by `leftNodes`: for
each tree of the left side the pieces of its string, written on the program left by the earlier trees. -/
def leftPieces : WordProgram → List (Bool × RTree) → List ℕ
  | _, [] => []
  | ws, f :: fs =>
    if f.1 then leftPieces ws fs
    else pushAllPieces ws f.2.contour ++ leftPieces (pushAll ws f.2.contour).2 fs

theorem leftPieces_nil (ws : WordProgram) : leftPieces ws [] = [] := rfl

theorem leftPieces_cons_shaded (ws : WordProgram) (f : Bool × RTree) (fs : List (Bool × RTree)) (h : f.1 = true) :
    leftPieces ws (f :: fs) = leftPieces ws fs := by
  simp [leftPieces, h]

theorem leftPieces_cons_left (ws : WordProgram) (f : Bool × RTree) (fs : List (Bool × RTree)) (h : f.1 = false) :
    leftPieces ws (f :: fs) = pushAllPieces ws f.2.contour ++ leftPieces (pushAll ws f.2.contour).2 fs := by
  simp [leftPieces, h]

theorem length_leftPieces : ∀ (ws : WordProgram) (fs : List (Bool × RTree)),
    (leftPieces ws fs).length = (stretchContour (fs.filter fun f => !f.1)).length
  | _, [] => rfl
  | ws, f :: fs => by
    by_cases h : f.1
    · rw [leftPieces_cons_shaded _ _ _ h, length_leftPieces]; simp [List.filter_cons, h]
    · rw [leftPieces_cons_left _ _ _ (by simpa using h), List.length_append, length_pushAllPieces,
        length_leftPieces]
      simp [List.filter_cons, h, stretchContour]

theorem leftNodes_extends (ws : WordProgram) : ∀ fs : List (Bool × RTree), ∃ more, (leftNodes ws fs).2 = ws ++ more
  | [] => ⟨[], by simp [leftNodes]⟩
  | f :: fs => by
    unfold leftNodes
    by_cases h : f.1
    · simp only [h, ite_true]; exact leftNodes_extends ws fs
    · simp only [h, Bool.false_eq_true, ite_false]
      obtain ⟨m, hm⟩ := pushAll_extends' ws f.2.contour
      obtain ⟨m', hm'⟩ := leftNodes_extends (stringNode ws f.2.contour).2 fs
      exact ⟨m ++ m', by rw [hm', stringNode, hm, List.append_assoc]⟩

/-- **The pieces of the strings of the trees of the left side** are nodes of the program written by `leftNodes`,
and their string, read on every program that extends it, is the string of the contours of these trees. -/
theorem leftPieces_word : ∀ {ws : WordProgram} (fs : List (Bool × RTree)), Backward ws →
    (∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < ws.length) →
    ∀ {ws' : WordProgram}, (∃ more, ws' = (leftNodes ws fs).2 ++ more) →
      (∀ p ∈ leftPieces ws fs, p < (leftNodes ws fs).2.length) ∧
        (leftPieces ws fs).flatMap ws'.word = itemsString ws (stretchContour (fs.filter fun f => !f.1))
  | ws, [], _, _, _, _ => ⟨by simp [leftPieces], by simp [leftPieces, stretchContour, itemsString]⟩
  | ws, f :: fs, hB, hl, ws', hext => by
    by_cases h : f.1
    · have hl' : ∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < ws.length := by
        simpa [List.filter_cons, h] using hl
      have hext' : ∃ more, ws' = (leftNodes ws fs).2 ++ more := by
        simpa [leftNodes, h] using hext
      have := leftPieces_word fs hB hl' hext'
      simpa [leftPieces, leftNodes, h, List.filter_cons] using this
    · have hc : stretchContour ((f :: fs).filter fun f => !f.1) =
          f.2.contour ++ stretchContour (fs.filter fun f => !f.1) := by
        simp [List.filter_cons, h, stretchContour]
      rw [hc] at hl ⊢
      have hl₁ : ∀ x ∈ f.2.contour, x.1 < ws.length := fun x hx => hl x (List.mem_append_left _ hx)
      obtain ⟨⟨m, hm⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour hl₁
      set ws₁ := (pushAll ws f.2.contour).2 with hws₁
      have hws₁' : ws₁ = ws ++ m := hm
      have hl₂ : ∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < ws₁.length := fun x hx => by
        have := hl x (List.mem_append_right _ hx); rw [hws₁', List.length_append]; omega
      have hnodes : (leftNodes ws (f :: fs)).2 = (leftNodes ws₁ fs).2 := by simp [leftNodes, h, hws₁, stringNode]
      rw [hnodes] at hext ⊢
      obtain ⟨r₁, r₂⟩ := leftPieces_word fs hB₁ hl₂ hext
      obtain ⟨more, rfl⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_extends ws₁ fs
      have hext₁ : ∃ more', (leftNodes ws₁ fs).2 ++ more = (pushAll ws f.2.contour).2 ++ more' :=
        ⟨m₂ ++ more, by rw [hm₂, List.append_assoc]⟩
      obtain ⟨p₁, p₂⟩ := pushAllPieces_word hB f.2.contour hl₁ hext₁
      have hlen : (pushAll ws f.2.contour).2.length ≤ (leftNodes ws₁ fs).2.length := by
        rw [hm₂, List.length_append]; show ws₁.length ≤ _; omega
      refine ⟨fun p hp => ?_, ?_⟩
      · rw [leftPieces_cons_left _ _ _ (by simpa using h), List.mem_append] at hp
        rcases hp with hp | hp
        · have := p₁ p hp; omega
        · exact r₁ p hp
      · rw [leftPieces_cons_left _ _ _ (by simpa using h), List.flatMap_append, p₂, r₂]
        have hold : itemsString ws₁ (stretchContour (fs.filter fun f => !f.1)) =
            itemsString ws (stretchContour (fs.filter fun f => !f.1)) := by
          unfold itemsString
          apply List.flatMap_congr
          intro x hx
          simp only [crossWord]
          rw [hws₁', WordProgram.word_append _ _ (hl x (List.mem_append_right _ hx))]
        rw [hold]
        simp [itemsString]

/-- **Each piece of the strings of the trees of the left side reads the string of its item**, on every program that
extends the program written by `leftNodes`. -/
theorem leftPieces_forall₂ : ∀ {ws : WordProgram} (fs : List (Bool × RTree)), Backward ws →
    (∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < ws.length) →
    ∀ {ws' : WordProgram}, (∃ more, ws' = (leftNodes ws fs).2 ++ more) →
      List.Forall₂ (fun p x => p < ws'.length ∧ ws'.word p = crossWord ws' x.1 x.2) (leftPieces ws fs)
        (stretchContour (fs.filter fun f => !f.1))
  | ws, [], _, _, _, _ => by simp [leftPieces, stretchContour]
  | ws, f :: fs, hB, hl, ws', hext => by
    by_cases h : f.1
    · have hl' : ∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < ws.length := by
        simpa [List.filter_cons, h] using hl
      have hext' : ∃ more, ws' = (leftNodes ws fs).2 ++ more := by
        simpa [leftNodes, h] using hext
      have := leftPieces_forall₂ fs hB hl' hext'
      simpa [leftPieces, h, List.filter_cons] using this
    · have hc : stretchContour ((f :: fs).filter fun f => !f.1) =
          f.2.contour ++ stretchContour (fs.filter fun f => !f.1) := by
        simp [List.filter_cons, h, stretchContour]
      rw [hc] at hl ⊢
      have hl₁ : ∀ x ∈ f.2.contour, x.1 < ws.length := fun x hx => hl x (List.mem_append_left _ hx)
      obtain ⟨⟨m, hm⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour hl₁
      have hl₂ : ∀ x ∈ stretchContour (fs.filter fun f => !f.1), x.1 < (pushAll ws f.2.contour).2.length :=
        fun x hx => by have := hl x (List.mem_append_right _ hx); rw [hm, List.length_append]; omega
      have hnodes : (leftNodes ws (f :: fs)).2 = (leftNodes (pushAll ws f.2.contour).2 fs).2 := by
        simp [leftNodes, h, stringNode]
      rw [hnodes] at hext
      have r := leftPieces_forall₂ fs hB₁ hl₂ hext
      obtain ⟨more, rfl⟩ := hext
      obtain ⟨m₂, hm₂⟩ := leftNodes_extends (pushAll ws f.2.contour).2 fs
      have p := pushAllPieces_forall₂ hB f.2.contour hl₁ (ws' := (leftNodes (pushAll ws f.2.contour).2 fs).2 ++ more)
        ⟨m₂ ++ more, by rw [hm₂, List.append_assoc]⟩
      rw [leftPieces_cons_left _ _ _ (by simpa using h)]
      exact List.rel_append p r

end SymPlGH.Paper.Section14Record
