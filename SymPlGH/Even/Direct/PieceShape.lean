module

public import SymPlGH.Even.Direct.Compile.CompileCuts
public import SymPlGH.Even.Direct.DecoProgramDepth

/-!
# Cuts on programs of one shape

Lemma 14.34 (at a cut the new pieces get fresh addresses; in its proof a cut descends one path of the current
program and writes the two pieces at each node of it). A cut reads, along its path,
only the kinds of the nodes, the order of their children and the lengths of their words. So on two programs whose nodes
at the cut are of one shape (`ShapeRel`: the same kinds of nodes, the children read below their nodes together and of
one shape, the letters arbitrary), a piece writes the same number of nodes and ends at nodes of one shape, both new at
the same offset or both old (`piece_shape`); so does a cut at a strand start (`cutStart_shape`). The words of nodes of
one shape have one length (`ShapeRel.len`), and nodes of one shape keep their shape in extensions of both programs
(`ShapeRel.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

namespace DecoProgram

/-- **Two nodes of one shape** in two decorated programs: the same kind of node, the children read below their nodes
together and of one shape; the letters may differ. -/
inductive ShapeRel (ps ps' : DecoProgram) : ℕ → ℕ → Prop
  | empty {a b : ℕ} : ps.node a = .empty → ps'.node b = .empty → ShapeRel ps ps' a b
  | letter {a b : ℕ} {x y : Letter × (ℕ × ℕ)} : ps.node a = .letter x → ps'.node b = .letter y → ShapeRel ps ps' a b
  | cat {a b l r l' r' : ℕ} : ps.node a = .cat l r → ps'.node b = .cat l' r' → (l < a ↔ l' < b) → (r < a ↔ r' < b) →
      (l < a → ShapeRel ps ps' l l') → (r < a → ShapeRel ps ps' r r') → ShapeRel ps ps' a b
  | dual {a b x x' : ℕ} : ps.node a = .dual x → ps'.node b = .dual x' → (x < a ↔ x' < b) →
      (x < a → ShapeRel ps ps' x x') → ShapeRel ps ps' a b

/-- The length at an address is the length of its node read on the earlier words. -/
theorem len_eq_node (ps : DecoProgram) (a : ℕ) :
    len ps a = ((ps.node a).read fun j => if j < a then word ps j else []).length := by
  rw [len, word_eq_node]

/-- **Nodes of one shape read words of one length.** -/
theorem ShapeRel.len {ps ps' : DecoProgram} {a b : ℕ} (h : ShapeRel ps ps' a b) :
    DecoProgram.len ps a = DecoProgram.len ps' b := by
  induction h with
  | empty ha hb => rw [len_eq_node, len_eq_node, ha, hb]; rfl
  | letter ha hb => rw [len_eq_node, len_eq_node, ha, hb]; rfl
  | @cat a b l r l' r' ha hb hl hr _ _ ihl ihr =>
      rw [len_eq_node, len_eq_node, ha, hb]
      simp only [DecoNode.read, List.length_append]
      congr 1
      · by_cases h : l < a
        · rw [ite_eq_left h, ite_eq_left (hl.mp h)]
          exact ihl h
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hl.mpr h'))]
      · by_cases h : r < a
        · rw [ite_eq_left h, ite_eq_left (hr.mp h)]
          exact ihr h
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hr.mpr h'))]
  | @dual a b x x' ha hb hx _ ihx =>
      rw [len_eq_node, len_eq_node, ha, hb]
      simp only [DecoNode.read, List.length_map, List.length_reverse]
      by_cases h : x < a
      · rw [ite_eq_left h, ite_eq_left (hx.mp h)]
        exact ihx h
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hx.mpr h'))]

/-- An extension keeps the nodes at old addresses. -/
theorem node_ext {ps qs : DecoProgram} (h : ∃ extra, qs = ps ++ extra) {j : ℕ} (hj : j < ps.length) :
    qs.node j = ps.node j := by
  obtain ⟨extra, rfl⟩ := h
  unfold node
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]

/-- The node at the old length after pushing `n` is `n`. -/
theorem node_push_self (ps : DecoProgram) (n : DecoNode) : (push ps n).1.node ps.length = n := by
  unfold node push
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- **Nodes of one shape keep their shape in extensions of both programs.** -/
theorem ShapeRel.mono {ps ps' : DecoProgram} {a b : ℕ} (h : ShapeRel ps ps' a b) {qs qs' : DecoProgram}
    (hq : ∃ extra, qs = ps ++ extra) (hq' : ∃ extra, qs' = ps' ++ extra) (ha : a < ps.length) (hb : b < ps'.length) :
    ShapeRel qs qs' a b := by
  induction h with
  | empty h1 h2 => exact .empty (by rw [node_ext hq ha, h1]) (by rw [node_ext hq' hb, h2])
  | letter h1 h2 => exact .letter (by rw [node_ext hq ha, h1]) (by rw [node_ext hq' hb, h2])
  | @cat a b l r l' r' h1 h2 hl hr _ _ ihl ihr =>
      exact .cat (by rw [node_ext hq ha, h1]) (by rw [node_ext hq' hb, h2]) hl hr
        (fun h => ihl h (by omega) (by have := hl.mp h; omega))
        (fun h => ihr h (by omega) (by have := hr.mp h; omega))
  | @dual a b x x' h1 h2 hx _ ihx =>
      exact .dual (by rw [node_ext hq ha, h1]) (by rw [node_ext hq' hb, h2]) hx
        (fun h => ihx h (by omega) (by have := hx.mp h; omega))

/-! ## Pieces on programs of one shape -/

/-- **The results of a piece on two programs of one shape**: the same number of nodes written, results of one shape
inside their programs, both new at the same offset or both old. -/
def PieceSim (ps ps' : DecoProgram) (q q' : DecoProgram × ℕ) : Prop :=
  q.1.length + ps'.length = q'.1.length + ps.length ∧ ShapeRel q.1 q'.1 q.2 q'.2 ∧ q.2 < q.1.length ∧
    q'.2 < q'.1.length ∧ (ps.length ≤ q.2 ↔ ps'.length ≤ q'.2) ∧
    (ps.length ≤ q.2 → q.2 + ps'.length = q'.2 + ps.length)

/-- Related old addresses give similar pieces. -/
theorem sim_old {ps ps' : DecoProgram} {i i' : ℕ} (h : ShapeRel ps ps' i i') (hi : i < ps.length)
    (hi' : i' < ps'.length) : PieceSim ps ps' (ps, i) (ps', i') :=
  ⟨by simp only; omega, h, hi, hi', by simp only; omega, fun h => by simp only at h; omega⟩

/-- Pushing a node extends the program. -/
theorem ext_push (ps : DecoProgram) (n : DecoNode) : ∃ extra, (push ps n).1 = ps ++ extra := ⟨[n], rfl⟩

/-- Pushing related nodes keeps pieces similar. -/
theorem sim_push {ps ps' : DecoProgram} {q q' : DecoProgram × ℕ} (h : PieceSim ps ps' q q')
    (he : ∃ extra, q.1 = ps ++ extra) (he' : ∃ extra, q'.1 = ps' ++ extra) {n n' : DecoNode}
    (hn : ShapeRel (push q.1 n).1 (push q'.1 n').1 q.1.length q'.1.length) :
    PieceSim ps ps' (push q.1 n) (push q'.1 n') := by
  obtain ⟨e1, -, -, -, -, -⟩ := h
  obtain ⟨x, hx⟩ := he
  obtain ⟨x', hx'⟩ := he'
  have l1 : ps.length ≤ q.1.length := by rw [hx]; simp
  have l2 : ps'.length ≤ q'.1.length := by rw [hx']; simp
  refine ⟨?_, hn, ?_, ?_, ?_, ?_⟩
  · rw [length_push, length_push]; omega
  · show q.1.length < (push q.1 n).1.length
    rw [length_push]; omega
  · show q'.1.length < (push q'.1 n').1.length
    rw [length_push]; omega
  · show ps.length ≤ q.1.length ↔ ps'.length ≤ q'.1.length
    omega
  · intro _
    show q.1.length + ps'.length = q'.1.length + ps.length
    omega

/-- Pushing empty nodes keeps pieces similar. -/
theorem sim_pushEmpty (ps ps' : DecoProgram) : PieceSim ps ps' (push ps .empty) (push ps' .empty) := by
  refine ⟨?_, .empty (node_push_self _ _) (node_push_self _ _), ?_, ?_, ?_, ?_⟩
  · rw [length_push, length_push]; omega
  · show ps.length < (push ps .empty).1.length
    rw [length_push]; omega
  · show ps'.length < (push ps' .empty).1.length
    rw [length_push]; omega
  · show ps.length ≤ ps.length ↔ ps'.length ≤ ps'.length
    omega
  · intro _
    show ps.length + ps'.length = ps'.length + ps.length
    omega

/-- Pushing a node keeps an extension. -/
theorem ext_push_of {ps : DecoProgram} {q : DecoProgram × ℕ} (h : ∃ extra, q.1 = ps ++ extra) (n : DecoNode) :
    ∃ extra, (push q.1 n).1 = ps ++ extra := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x ++ [n], by simp [push, hx]⟩

/-- **A piece on programs of one shape** writes the same number of nodes on both and ends at nodes of one shape, both
new at one offset or both old. -/
theorem piece_shape (i : ℕ) : ∀ (ps ps' : DecoProgram) (i' : ℕ), ShapeRel ps ps' i i' → i < ps.length →
    i' < ps'.length → ∀ (k : ℕ) (f : Bool), PieceSim ps ps' (piece ps i k f) (piece ps' i' k f) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro ps ps' i' h hi hi' k f
  have hlen := h.len
  have h0 := h
  rw [piece, piece]
  by_cases g1 : (f && decide (len ps i ≤ k)) = true
  · have g1' : (f && decide (len ps' i' ≤ k)) = true := by rwa [← hlen]
    rw [ite_eq_left g1, ite_eq_left g1']
    exact sim_old h0 hi hi'
  have g1' : ¬(f && decide (len ps' i' ≤ k)) = true := by rwa [← hlen]
  rw [ite_eq_right g1, ite_eq_right g1']
  by_cases g2 : (!f && decide (k = 0)) = true
  · rw [ite_eq_left g2, ite_eq_left g2]
    exact sim_old h0 hi hi'
  rw [ite_eq_right g2, ite_eq_right g2]
  by_cases g3 : (!f && decide (len ps i ≤ k)) = true
  · have g3' : (!f && decide (len ps' i' ≤ k)) = true := by rwa [← hlen]
    rw [ite_eq_left g3, ite_eq_left g3']
    exact sim_pushEmpty ps ps'
  have g3' : ¬(!f && decide (len ps' i' ≤ k)) = true := by rwa [← hlen]
  rw [ite_eq_right g3, ite_eq_right g3']
  cases h with
  | empty ha hb =>
      simp only [ha, hb]
      exact sim_old h0 hi hi'
  | letter ha hb =>
      simp only [ha, hb]
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sim_old h0 hi hi'
      · simp only [↓reduceIte]
        exact sim_pushEmpty ps ps'
  | @cat _ _ l r l' r' ha hb hl hr hrl hrr =>
      simp only [ha, hb]
      by_cases hl0 : l < i
      · have hl0' := hl.mp hl0
        rw [dite_eq_left hl0, dite_eq_left hl0']
        have hlr := hrl hl0
        have hll := hlr.len
        by_cases hr0 : r < i
        · have hr0' := hr.mp hr0
          rw [dite_eq_left hr0, dite_eq_left hr0']
          have hrr' := hrr hr0
          cases f
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hk : len ps l ≤ k
            · have hk' : len ps' l' ≤ k := by rwa [← hll]
              rw [ite_eq_left hk, ite_eq_left hk', hll]
              exact ih r hr0 ps ps' r' hrr' (by omega) (by omega) _ false
            · have hk' : ¬len ps' l' ≤ k := by rwa [← hll]
              rw [ite_eq_right hk, ite_eq_right hk']
              have hq := ih l hl0 ps ps' l' hlr (by omega) (by omega) k false
              have he := (piece_spec ps l k false).1
              have he' := (piece_spec ps' l' k false).1
              have hqs := hq.2.1
              have hq1 := hq.2.2.1
              have hq2 := hq.2.2.2.1
              have l1 : ps.length ≤ (piece ps l k false).1.length := by
                obtain ⟨x, hx⟩ := he; rw [hx]; simp
              have l2 : ps'.length ≤ (piece ps' l' k false).1.length := by
                obtain ⟨x, hx⟩ := he'; rw [hx]; simp
              apply sim_push hq he he'
              exact .cat (node_push_self _ _) (node_push_self _ _) ⟨fun _ => hq2, fun _ => hq1⟩
                ⟨fun _ => by omega, fun _ => by omega⟩
                (fun _ => hqs.mono (ext_push _ _) (ext_push _ _) hq1 hq2)
                (fun _ => hrr'.mono (ext_push_of he _) (ext_push_of he' _) (by omega) (by omega))
          · simp only [↓reduceIte]
            by_cases hk : k ≤ len ps l
            · have hk' : k ≤ len ps' l' := by rwa [← hll]
              rw [ite_eq_left hk, ite_eq_left hk']
              exact ih l hl0 ps ps' l' hlr (by omega) (by omega) k true
            · have hk' : ¬k ≤ len ps' l' := by rwa [← hll]
              rw [ite_eq_right hk, ite_eq_right hk', hll]
              have hq := ih r hr0 ps ps' r' hrr' (by omega) (by omega) (k - len ps' l') true
              have he := (piece_spec ps r (k - len ps' l') true).1
              have he' := (piece_spec ps' r' (k - len ps' l') true).1
              have hqs := hq.2.1
              have hq1 := hq.2.2.1
              have hq2 := hq.2.2.2.1
              have l1 : ps.length ≤ (piece ps r (k - len ps' l') true).1.length := by
                obtain ⟨x, hx⟩ := he; rw [hx]; simp
              have l2 : ps'.length ≤ (piece ps' r' (k - len ps' l') true).1.length := by
                obtain ⟨x, hx⟩ := he'; rw [hx]; simp
              apply sim_push hq he he'
              exact .cat (node_push_self _ _) (node_push_self _ _) ⟨fun _ => by omega, fun _ => by omega⟩
                ⟨fun _ => hq2, fun _ => hq1⟩
                (fun _ => hlr.mono (ext_push_of he _) (ext_push_of he' _) (by omega) (by omega))
                (fun _ => hqs.mono (ext_push _ _) (ext_push _ _) hq1 hq2)
        · rw [dite_eq_right hr0, dite_eq_right (fun h' => hr0 (hr.mpr h'))]
          exact ih l hl0 ps ps' l' hlr (by omega) (by omega) k f
      · rw [dite_eq_right hl0, dite_eq_right (fun h' => hl0 (hl.mpr h'))]
        by_cases hr0 : r < i
        · have hr0' := hr.mp hr0
          rw [dite_eq_left hr0, dite_eq_left hr0']
          exact ih r hr0 ps ps' r' (hrr hr0) (by omega) (by omega) k f
        · rw [dite_eq_right hr0, dite_eq_right (fun h' => hr0 (hr.mpr h'))]
          exact sim_old h0 hi hi'
  | @dual _ _ x x' ha hb hx hrx =>
      simp only [ha, hb]
      by_cases hx0 : x < i
      · have hx0' := hx.mp hx0
        rw [dite_eq_left hx0, dite_eq_left hx0']
        have hxr := hrx hx0
        rw [hxr.len]
        have hq := ih x hx0 ps ps' x' hxr (by omega) (by omega) (len ps' x' - k) (!f)
        have he := (piece_spec ps x (len ps' x' - k) (!f)).1
        have he' := (piece_spec ps' x' (len ps' x' - k) (!f)).1
        have hqs := hq.2.1
        have hq1 := hq.2.2.1
        have hq2 := hq.2.2.2.1
        apply sim_push hq he he'
        exact .dual (node_push_self _ _) (node_push_self _ _) ⟨fun _ => hq2, fun _ => hq1⟩
          (fun _ => hqs.mono (ext_push _ _) (ext_push _ _) hq1 hq2)
      · rw [dite_eq_right hx0, dite_eq_right (fun h' => hx0 (hx.mpr h'))]
        exact sim_old h0 hi hi'

/-- An extension is at least as long. -/
alias le_length_of_ext := SymPlGH.Record.Direct.length_extends

/-- Extension of programs is transitive. -/
alias ext_trans := SymPlGH.Record.Direct.extends_trans

/-- **A cut at a strand start on programs of one shape** writes the same number of nodes on both, and its pieces lie
at the same offsets. -/
theorem cutStart_shape {ps ps' : DecoProgram} {A A' : ℕ} (h : ShapeRel ps ps' A A') (hA : A < ps.length)
    (hA' : A' < ps'.length) (z z' k : ℕ) :
    (cutStart z ps A k).1.length + ps'.length = (cutStart z' ps' A' k).1.length + ps.length ∧
      (cutStart z ps A k).2.1 + ps'.length = (cutStart z' ps' A' k).2.1 + ps.length ∧
      (cutStart z ps A k).2.2.1 + ps'.length = (cutStart z' ps' A' k).2.2.1 + ps.length ∧
      (cutStart z ps A k).2.2.2 + ps'.length = (cutStart z' ps' A' k).2.2.2 + ps.length := by
  unfold cutStart
  simp only [pushCopy_fst, pushCopy_snd]
  -- the prefix of `k` letters
  have s1 := piece_shape A ps ps' A' h hA hA' k true
  have e1 := (piece_spec ps A k true).1
  have e1' := (piece_spec ps' A' k true).1
  generalize piece ps A k true = p1 at s1 e1 ⊢
  generalize piece ps' A' k true = p1' at s1 e1' ⊢
  have f1 : ∃ extra, p1.1 ++ [DecoNode.cat p1.2 z] = ps ++ extra := ext_trans e1 ⟨_, rfl⟩
  have f1' : ∃ extra, p1'.1 ++ [DecoNode.cat p1'.2 z'] = ps' ++ extra := ext_trans e1' ⟨_, rfl⟩
  have l1 := le_length_of_ext f1
  have l1' := le_length_of_ext f1'
  -- the suffix after `k + 1` letters
  have s2 := piece_shape A (p1.1 ++ [DecoNode.cat p1.2 z]) (p1'.1 ++ [DecoNode.cat p1'.2 z']) A'
    (h.mono f1 f1' hA hA') (by omega) (by omega) (k + 1) false
  have e2 := (piece_spec (p1.1 ++ [DecoNode.cat p1.2 z]) A (k + 1) false).1
  have e2' := (piece_spec (p1'.1 ++ [DecoNode.cat p1'.2 z']) A' (k + 1) false).1
  generalize piece (p1.1 ++ [DecoNode.cat p1.2 z]) A (k + 1) false = p2 at s2 e2 ⊢
  generalize piece (p1'.1 ++ [DecoNode.cat p1'.2 z']) A' (k + 1) false = p2' at s2 e2' ⊢
  have f2 : ∃ extra, p2.1 ++ [DecoNode.cat p2.2 z] = ps ++ extra := ext_trans f1 (ext_trans e2 ⟨_, rfl⟩)
  have f2' : ∃ extra, p2'.1 ++ [DecoNode.cat p2'.2 z'] = ps' ++ extra := ext_trans f1' (ext_trans e2' ⟨_, rfl⟩)
  have l2 := le_length_of_ext f2
  have l2' := le_length_of_ext f2'
  -- the prefix of `k + 1` letters
  have s3 := piece_shape A (p2.1 ++ [DecoNode.cat p2.2 z]) (p2'.1 ++ [DecoNode.cat p2'.2 z']) A'
    (h.mono f2 f2' hA hA') (by omega) (by omega) (k + 1) true
  have e3 := (piece_spec (p2.1 ++ [DecoNode.cat p2.2 z]) A (k + 1) true).1
  have e3' := (piece_spec (p2'.1 ++ [DecoNode.cat p2'.2 z']) A' (k + 1) true).1
  generalize piece (p2.1 ++ [DecoNode.cat p2.2 z]) A (k + 1) true = p3 at s3 e3 ⊢
  generalize piece (p2'.1 ++ [DecoNode.cat p2'.2 z']) A' (k + 1) true = p3' at s3 e3' ⊢
  -- the letter: the suffix after `k` letters of the prefix
  have s4 := piece_shape p3.2 p3.1 p3'.1 p3'.2 s3.2.1 s3.2.2.1 s3.2.2.2.1 k false
  generalize piece p3.1 p3.2 k false = p4 at s4 ⊢
  generalize piece p3'.1 p3'.2 k false = p4' at s4 ⊢
  have a1 := s1.1
  have a2 := s2.1
  have a3 := s3.1
  have a4 := s4.1
  simp only [List.length_append, List.length_singleton] at a2 a3 ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **A cut at a strand start extends the program and writes its pieces after it.** -/
theorem cutStart_ge (z : ℕ) (ps : DecoProgram) (A k : ℕ) :
    (∃ extra, (cutStart z ps A k).1 = ps ++ extra) ∧ ps.length ≤ (cutStart z ps A k).2.1 ∧
      ps.length ≤ (cutStart z ps A k).2.2.1 ∧ ps.length ≤ (cutStart z ps A k).2.2.2 := by
  unfold cutStart
  simp only [pushCopy_fst, pushCopy_snd]
  have e1 := (piece_spec ps A k true).1
  generalize piece ps A k true = p1 at e1 ⊢
  have f1 : ∃ extra, p1.1 ++ [DecoNode.cat p1.2 z] = ps ++ extra := ext_trans e1 ⟨_, rfl⟩
  have e2 := (piece_spec (p1.1 ++ [DecoNode.cat p1.2 z]) A (k + 1) false).1
  generalize piece (p1.1 ++ [DecoNode.cat p1.2 z]) A (k + 1) false = p2 at e2 ⊢
  have f2 : ∃ extra, p2.1 ++ [DecoNode.cat p2.2 z] = ps ++ extra := ext_trans f1 (ext_trans e2 ⟨_, rfl⟩)
  have e3 := (piece_spec (p2.1 ++ [DecoNode.cat p2.2 z]) A (k + 1) true).1
  generalize piece (p2.1 ++ [DecoNode.cat p2.2 z]) A (k + 1) true = p3 at e3 ⊢
  have e4 := (piece_spec p3.1 p3.2 k false).1
  generalize piece p3.1 p3.2 k false = p4 at e4 ⊢
  have f4 : ∃ extra, p4.1 = ps ++ extra := ext_trans f2 (ext_trans e3 e4)
  have l1 := le_length_of_ext e1
  have l2 := le_length_of_ext e2
  have l4 := le_length_of_ext f4
  simp only [List.length_append, List.length_singleton] at l2
  refine ⟨ext_trans f4 ⟨_, rfl⟩, by omega, by omega, by omega⟩

/-- **The cuts at a list of strand starts extend the program and write their pieces after it.** -/
theorem cutStarts_ge (z : ℕ) (addr : ℕ → ℕ) : ∀ (sts : List StrandStart) (ps : DecoProgram),
    (∃ extra, (cutStarts z addr ps sts).1 = ps ++ extra) ∧
      ∀ t ∈ (cutStarts z addr ps sts).2, ps.length ≤ t.1 ∧ ps.length ≤ t.2.1 ∧ ps.length ≤ t.2.2
  | [], ps => ⟨⟨[], by simp [cutStarts]⟩, fun t ht => by simp [cutStarts] at ht⟩
  | s :: rest, ps => by
      simp only [cutStarts]
      obtain ⟨e, g1, g2, g3⟩ := cutStart_ge z ps (addr s.1) s.2
      obtain ⟨e', g'⟩ := cutStarts_ge z addr rest (cutStart z ps (addr s.1) s.2).1
      have l := le_length_of_ext e
      refine ⟨ext_trans e e', fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨g1, g2, g3⟩
      · obtain ⟨h1, h2, h3⟩ := g' t ht
        exact ⟨by omega, by omega, by omega⟩

/-- **Cuts at a list of strand starts on programs of one shape at every start** write the same number of nodes, and
their pieces lie at the same offsets. -/
theorem cutStarts_shape (z z' : ℕ) (addr addr' : ℕ → ℕ) : ∀ (sts : List StrandStart) (ps ps' : DecoProgram),
    (∀ s ∈ sts, ShapeRel ps ps' (addr s.1) (addr' s.1) ∧ addr s.1 < ps.length ∧ addr' s.1 < ps'.length) →
    (cutStarts z addr ps sts).1.length + ps'.length = (cutStarts z' addr' ps' sts).1.length + ps.length ∧
      List.Forall₂ (fun t t' => t.1 + ps'.length = t'.1 + ps.length ∧ t.2.1 + ps'.length = t'.2.1 + ps.length ∧
        t.2.2 + ps'.length = t'.2.2 + ps.length) (cutStarts z addr ps sts).2 (cutStarts z' addr' ps' sts).2
  | [], ps, ps', _ => ⟨by simp [cutStarts]; omega, by simp [cutStarts]⟩
  | s :: rest, ps, ps', h => by
      simp only [cutStarts]
      obtain ⟨hs, ha, ha'⟩ := h s List.mem_cons_self
      obtain ⟨c1, c2, c3, c4⟩ := cutStart_shape hs ha ha' z z' s.2
      have e := (cutStart_ge z ps (addr s.1) s.2).1
      have e' := (cutStart_ge z' ps' (addr' s.1) s.2).1
      obtain ⟨r1, r2⟩ := cutStarts_shape z z' addr addr' rest (cutStart z ps (addr s.1) s.2).1
        (cutStart z' ps' (addr' s.1) s.2).1 fun s' hs' => by
          obtain ⟨h1, h2, h3⟩ := h s' (List.mem_cons_of_mem _ hs')
          exact ⟨h1.mono e e' h2 h3, lt_of_lt_of_le h2 (le_length_of_ext e),
            lt_of_lt_of_le h3 (le_length_of_ext e')⟩
      refine ⟨by omega, List.Forall₂.cons ⟨c2, c3, c4⟩ (r2.imp fun t t' ht => ?_)⟩
      obtain ⟨t1, t2, t3⟩ := ht
      exact ⟨by omega, by omega, by omega⟩

/-- The address of a piece written after one program, read after another. -/
def shiftCut (a b : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1 + b - a, t.2.1 + b - a, t.2.2 + b - a)

/-- Shifting related cuts keeps them related. -/
theorem forall₂_shiftCut {a b : ℕ} : ∀ {l l' : List (ℕ × ℕ × ℕ)},
    List.Forall₂ (fun t t' => t.1 + b = t'.1 + a ∧ t.2.1 + b = t'.2.1 + a ∧ t.2.2 + b = t'.2.2 + a) l l' →
      (∀ t ∈ l, a ≤ t.1 ∧ a ≤ t.2.1 ∧ a ≤ t.2.2) → l' = l.map (shiftCut a b)
  | [], [], _, _ => rfl
  | t :: l, t' :: l', .cons h hr, hg => by
      rw [List.map_cons, forall₂_shiftCut hr fun x hx => hg x (List.mem_cons_of_mem _ hx)]
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨g1, g2, g3⟩ := hg t List.mem_cons_self
      obtain ⟨x, y, z⟩ := t'
      simp only [shiftCut, List.cons.injEq, Prod.mk.injEq, and_true] at h1 h2 h3 ⊢
      exact ⟨by omega, by omega, by omega⟩

/-- **The pieces of cuts on programs of one shape**: those of the second program are those of the first, moved by the
difference of the lengths. -/
theorem cutStarts_shape_map (z z' : ℕ) (addr addr' : ℕ → ℕ) (sts : List StrandStart) (ps ps' : DecoProgram)
    (h : ∀ s ∈ sts, ShapeRel ps ps' (addr s.1) (addr' s.1) ∧ addr s.1 < ps.length ∧ addr' s.1 < ps'.length) :
    (cutStarts z' addr' ps' sts).2 = (cutStarts z addr ps sts).2.map (shiftCut ps.length ps'.length) :=
  forall₂_shiftCut (cutStarts_shape z z' addr addr' sts ps ps' h).2 (cutStarts_ge z addr sts ps).2

end DecoProgram

end SymPlGH.Record.Direct
