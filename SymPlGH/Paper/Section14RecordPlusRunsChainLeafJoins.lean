module

public import SymPlGH.Paper.Section14RecordPlusRunsChainDeg
public import SymPlGH.Paper.Section14RecordPlusRunsChainLegFaces
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# The joins of a compressed expression at its leaves (Lemma 14.40; Section 14.10, Lemma 14.47)

Every letter that an expression reads at its source or its target is read by one of its leaves, at that leaf
(`mem_runSrc_leaf`, `mem_runTgt_leaf`). So a join is a join inside one leaf, or joins a letter of the target of a leaf
to a letter of the source of a leaf (`runJoins_sides`). A selection reads its letters at its source and continues them
at its target, after them; so no join starts at a letter of the source of a selection (`not_runJoins_select_src`).
A selection that is not free is a reader layer of a local tensor: the letters of its source are joined only inside it
or to letters of the local tensor (`runJoins_nonfree_select`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section LeafJoins

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem mem_runSrc_isLeaf {c : CExpr S} (hc : IsLeaf c) (o : ℕ) {p : (ℕ × ℕ) × Bool} (h : p ∈ runSrc ws c o) :
    ∃ e ∈ leavesFrom c o, e.1 = p.1.1 ∧ p ∈ runSrc ws e.2 e.1 := by
  obtain ⟨h1, h2⟩ := leavesFrom_leaf hc o
  have hr := src_range ws c o p.1 (List.mem_map_of_mem h)
  rw [h2] at hr
  exact ⟨(o, c), by rw [h1]; simp, by simp only; omega, h⟩

theorem mem_runTgt_isLeaf {c : CExpr S} (hc : IsLeaf c) (o : ℕ) {p : (ℕ × ℕ) × Bool} (h : p ∈ runTgt ws c o) :
    ∃ e ∈ leavesFrom c o, e.1 = p.1.1 ∧ p ∈ runTgt ws e.2 e.1 := by
  obtain ⟨h1, h2⟩ := leavesFrom_leaf hc o
  have hr := tgt_range ws c o p.1 (List.mem_map_of_mem h)
  rw [h2] at hr
  exact ⟨(o, c), by rw [h1]; simp, by simp only; omega, h⟩

/-- **A letter read at the source of an expression is read at the source of one of its leaves.** -/
theorem mem_runSrc_leaf : ∀ (c : CExpr S) (o : ℕ) {p : (ℕ × ℕ) × Bool}, p ∈ runSrc ws c o →
    ∃ e ∈ leavesFrom c o, e.1 = p.1.1 ∧ p ∈ runSrc ws e.2 e.1
  | .comp f g, o, p, h => by
      obtain ⟨e, he, h1, h2⟩ := mem_runSrc_leaf f o h
      exact ⟨e, by simp [leavesFrom, he], h1, h2⟩
  | .tensor f g, o, p, h => by
      simp only [runSrc, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨e, he, h1, h2⟩ := mem_runSrc_leaf f o h
        exact ⟨e, by simp [leavesFrom, he], h1, h2⟩
      · obtain ⟨e, he, h1, h2⟩ := mem_runSrc_leaf g _ h
        exact ⟨e, by simp [leavesFrom, he], h1, h2⟩
  | .occ k, o, _, h => mem_runSrc_isLeaf ws (c := .occ k) trivial o h
  | .read a, o, _, h => mem_runSrc_isLeaf ws (c := .read a) trivial o h
  | .table l s t, o, _, h => mem_runSrc_isLeaf ws (c := .table l s t) trivial o h
  | .identity w, o, _, h => mem_runSrc_isLeaf ws (c := .identity w) trivial o h
  | .cup w, o, _, h => mem_runSrc_isLeaf ws (c := .cup w) trivial o h
  | .cap w, o, _, h => mem_runSrc_isLeaf ws (c := .cap w) trivial o h
  | .select ls, o, _, h => mem_runSrc_isLeaf ws (c := .select ls) trivial o h

/-- **A letter read at the target of an expression is read at the target of one of its leaves.** -/
theorem mem_runTgt_leaf : ∀ (c : CExpr S) (o : ℕ) {p : (ℕ × ℕ) × Bool}, p ∈ runTgt ws c o →
    ∃ e ∈ leavesFrom c o, e.1 = p.1.1 ∧ p ∈ runTgt ws e.2 e.1
  | .comp f g, o, p, h => by
      obtain ⟨e, he, h1, h2⟩ := mem_runTgt_leaf g _ h
      exact ⟨e, by simp [leavesFrom, he], h1, h2⟩
  | .tensor f g, o, p, h => by
      simp only [runTgt, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨e, he, h1, h2⟩ := mem_runTgt_leaf f o h
        exact ⟨e, by simp [leavesFrom, he], h1, h2⟩
      · obtain ⟨e, he, h1, h2⟩ := mem_runTgt_leaf g _ h
        exact ⟨e, by simp [leavesFrom, he], h1, h2⟩
  | .occ k, o, _, h => mem_runTgt_isLeaf ws (c := .occ k) trivial o h
  | .read a, o, _, h => mem_runTgt_isLeaf ws (c := .read a) trivial o h
  | .table l s t, o, _, h => mem_runTgt_isLeaf ws (c := .table l s t) trivial o h
  | .identity w, o, _, h => mem_runTgt_isLeaf ws (c := .identity w) trivial o h
  | .cup w, o, _, h => mem_runTgt_isLeaf ws (c := .cup w) trivial o h
  | .cap w, o, _, h => mem_runTgt_isLeaf ws (c := .cap w) trivial o h
  | .select ls, o, _, h => mem_runTgt_isLeaf ws (c := .select ls) trivial o h

/-- **A join is inside a leaf, or from a letter of the target of a leaf to a letter of the source of a leaf.** -/
theorem runJoins_sides : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ} {φ : Bool}, RunJoins ws c o x y φ →
    (∃ e ∈ leavesFrom c o, RunJoins ws e.2 e.1 x y φ) ∨
      ((∃ e ∈ leavesFrom c o, e.1 = x.1 ∧ x ∈ (runTgt ws e.2 e.1).map Prod.fst) ∧
        (∃ e ∈ leavesFrom c o, e.1 = y.1 ∧ y ∈ (runSrc ws e.2 e.1).map Prod.fst))
  | .comp f g, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · rcases runJoins_sides f o h with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, ⟨e', he', h1', h2'⟩⟩
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr ⟨⟨e, by simp [leavesFrom, he], h1, h2⟩, ⟨e', by simp [leavesFrom, he'], h1', h2'⟩⟩
      · rcases runJoins_sides g _ h with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, ⟨e', he', h1', h2'⟩⟩
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr ⟨⟨e, by simp [leavesFrom, he], h1, h2⟩, ⟨e', by simp [leavesFrom, he'], h1', h2'⟩⟩
      · right
        obtain ⟨e, he, h1, h2⟩ := mem_runTgt_leaf ws f o (List.mem_of_getElem? hx)
        obtain ⟨e', he', h1', h2'⟩ := mem_runSrc_leaf ws g _ (List.mem_of_getElem? hy)
        exact ⟨⟨e, by simp [leavesFrom, he], h1, List.mem_map_of_mem h2⟩,
          ⟨e', by simp [leavesFrom, he'], h1', List.mem_map_of_mem h2'⟩⟩
  | .tensor f g, o, x, y, φ, h => by
      rcases h with h | h
      · rcases runJoins_sides f o h with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, ⟨e', he', h1', h2'⟩⟩
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr ⟨⟨e, by simp [leavesFrom, he], h1, h2⟩, ⟨e', by simp [leavesFrom, he'], h1', h2'⟩⟩
      · rcases runJoins_sides g _ h with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, ⟨e', he', h1', h2'⟩⟩
        · exact Or.inl ⟨e, by simp [leavesFrom, he], h'⟩
        · exact Or.inr ⟨⟨e, by simp [leavesFrom, he], h1, h2⟩, ⟨e', by simp [leavesFrom, he'], h1', h2'⟩⟩
  | .read a, o, _, _, _, h => Or.inl ⟨(o, .read a), by simp [leavesFrom], h⟩
  | .select ls, o, _, _, _, h => Or.inl ⟨(o, .select ls), by simp [leavesFrom], h⟩
  | .table l s t, o, _, _, _, h => Or.inl ⟨(o, .table l s t), by simp [leavesFrom], h⟩
  | .occ _, _, _, _, _, h => by simp [RunJoins] at h
  | .identity _, _, _, _, _, h => by simp [RunJoins] at h
  | .cup _, _, _, _, _, h => by simp [RunJoins] at h
  | .cap _, _, _, _, _, h => by simp [RunJoins] at h

theorem leaf_unique_of {c : CExpr S} {o : ℕ} {e e' : ℕ × CExpr S} (he : e ∈ leavesFrom c o)
    (he' : e' ∈ leavesFrom c o) (h : e.1 = e'.1) : e = e' :=
  List.inj_on_of_nodup_map (by rw [leavesFrom_fst]; exact List.nodup_range') he he' h

theorem leaves_range : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o, o ≤ e.1 ∧ e.1 < o + leafCount c
  | .comp f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · have := leaves_range f o e he; simp only [leafCount]; omega
      · have := leaves_range g _ e he; simp only [leafCount]; omega
  | .tensor f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · have := leaves_range f o e he; simp only [leafCount]; omega
      · have := leaves_range g _ e he; simp only [leafCount]; omega
  | .occ _, o, e, he | .read _, o, e, he | .table _ _ _, o, e, he | .identity _, o, e, he | .cup _, o, e, he
  | .cap _, o, e, he | .select _, o, e, he => by
      simp only [leavesFrom, List.mem_singleton] at he; subst he; simp [leafCount]

theorem leavesFrom_isLeaf : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o, IsLeaf e.2
  | .comp f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact leavesFrom_isLeaf f o e he
      · exact leavesFrom_isLeaf g _ e he
  | .tensor f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · exact leavesFrom_isLeaf f o e he
      · exact leavesFrom_isLeaf g _ e he
  | .occ _, o, e, he | .read _, o, e, he | .table _ _ _, o, e, he | .identity _, o, e, he | .cup _, o, e, he
  | .cap _, o, e, he | .select _, o, e, he => by
      simp only [leavesFrom, List.mem_singleton] at he; subst he; trivial

/-- **A join inside a leaf joins two of its letters.** -/
theorem leaf_join_fst {d : CExpr S} (hd : IsLeaf d) {o : ℕ} {x y : ℕ × ℕ} {φ : Bool} (h : RunJoins ws d o x y φ) :
    x.1 = o ∧ y.1 = o := by
  cases d with
  | read _ => obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | select _ => obtain ⟨j, -, rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | table _ _ _ => obtain ⟨j, -, rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | comp _ _ => exact absurd hd id
  | tensor _ _ => exact absurd hd id
  | _ => simp [RunJoins] at h

/-- **No join starts at a letter of the source of a selection.** -/
theorem not_runJoins_select_src {c : CExpr S} {o₀ o : ℕ} {ls : List (Fin n)} (hs : (o, CExpr.select ls) ∈ leavesFrom c o₀)
    {j : ℕ} (hj : j < ls.length) {y : ℕ × ℕ} {φ : Bool} : ¬ RunJoins ws c o₀ (o, j) y φ := by
  intro h
  rcases runJoins_sides ws c o₀ h with ⟨e, he, h'⟩ | ⟨⟨e, he, h1, h2⟩, -⟩
  · -- inside a leaf: the leaf is the selection
    have hx := (leaf_join_fst ws (leavesFrom_isLeaf c o₀ e he) h').1
    have hee : e = (o, CExpr.select ls) := leaf_unique_of he hs (by simp only at hx ⊢; omega)
    subst hee
    obtain ⟨j', -, h1, -, -⟩ := h'
    simp only [Prod.mk.injEq] at h1
    omega
  · have hee : e = (o, CExpr.select ls) := leaf_unique_of he hs h1
    subst hee
    simp [runTgt] at h2
    omega

/-- **The joins at the source of a selection that is not free**: inside the selection, or from a letter of a local
tensor. -/
theorem runJoins_nonfree_select : ∀ (c : CExpr S) (o₀ : ℕ) {o : ℕ} {ls : List (Fin n)},
    (o, CExpr.select ls) ∈ leavesFrom c o₀ → (o, CExpr.select ls) ∉ freeSelects c o₀ →
    (∀ p ∈ runSrc ws c o₀, p.1.1 ≠ o) ∧
      ∀ x y φ, RunJoins ws c o₀ x y φ → y.1 = o → x.1 = o ∨ ∃ k, (x.1, CExpr.occ k) ∈ leavesFrom c o₀
  | .comp f g, o₀, o, ls, hs, hf => by
      simp only [leavesFrom, List.mem_append] at hs
      simp only [freeSelects, List.mem_append, not_or] at hf
      have hrange : ∀ (d : CExpr S) (o' : ℕ) (z : ℕ × ℕ) (b : Bool), (z, b) ∈ runSrc ws d o' →
          o' ≤ z.1 ∧ z.1 < o' + leafCount d := fun d o' z b h => src_range ws d o' z (List.mem_map_of_mem h)
      have hrangeT : ∀ (d : CExpr S) (o' : ℕ) (z : ℕ × ℕ) (b : Bool), (z, b) ∈ runTgt ws d o' →
          o' ≤ z.1 ∧ z.1 < o' + leafCount d := fun d o' z b h => tgt_range ws d o' z (List.mem_map_of_mem h)
      rcases hs with hs | hs
      · have ho := leaves_range f o₀ _ hs
        obtain ⟨ih1, ih2⟩ := runJoins_nonfree_select f o₀ hs hf.1
        refine ⟨ih1, fun x y φ h hy => ?_⟩
        rcases h with h | h | ⟨k, a, b, -, hy', -⟩
        · rcases ih2 x y φ h hy with h' | ⟨k, hk⟩
          · exact Or.inl h'
          · exact Or.inr ⟨k, by simp [leavesFrom, hk]⟩
        · have := (joins_range ws g _ _ (runJoins_mem ws g _ h)).2
          simp only at this ho; omega
        · have := hrange g _ y b (List.mem_of_getElem? hy')
          simp only at ho; omega
      · have ho := leaves_range g _ _ hs
        by_cases hsel : selAfterOcc f g = true
        · -- a reader layer of a local tensor
          have hfo : ∃ k, f = .occ k := by
            cases f with
            | occ k => exact ⟨k, rfl⟩
            | _ => simp [selAfterOcc] at hsel
          obtain ⟨k, rfl⟩ := hfo
          have hg : (∃ ls', g = .select ls') ∨ ∃ ls' w, g = .tensor (.select ls') (.identity w) := by
            cases g with
            | select ls' => exact Or.inl ⟨ls', rfl⟩
            | tensor a b =>
                cases a with
                | select ls' =>
                    cases b with
                    | identity w => exact Or.inr ⟨ls', w, rfl⟩
                    | _ => simp [selAfterOcc] at hsel
                | _ => simp [selAfterOcc] at hsel
            | _ => simp [selAfterOcc] at hsel
          refine ⟨fun p hp => ?_, fun x y φ h hy => ?_⟩
          · have := hrange (.occ k) o₀ p.1 p.2 hp
            simp only [leafCount] at this ho; omega
          · rcases h with h | h | ⟨k', a, b, hx', -, -⟩
            · simp [RunJoins] at h
            · rcases hg with ⟨ls', rfl⟩ | ⟨ls', w, rfl⟩
              · obtain ⟨j, -, rfl, -, -⟩ := h
                left
                simp only [leavesFrom, leafCount, List.mem_singleton, Prod.mk.injEq] at hs ⊢
                omega
              · rcases h with h | h
                · obtain ⟨j, -, rfl, -, -⟩ := h
                  left
                  simp only [leavesFrom, leafCount, List.mem_singleton, List.mem_append] at hs ⊢
                  rcases hs with hs | hs
                  · simp only [Prod.mk.injEq] at hs; omega
                  · simp at hs
                · simp [RunJoins] at h
            · right
              have := hrangeT (.occ k) o₀ x a (List.mem_of_getElem? hx')
              simp only [leafCount] at this
              exact ⟨k, by simp only [leavesFrom, List.mem_append, List.mem_singleton]; left; ext <;> simp; omega⟩
        · have hfg : (o, CExpr.select ls) ∉ freeSelects g (o₀ + leafCount f) := by
            have := hf.2; simp only [hsel] at this; simpa using this
          obtain ⟨ih1, ih2⟩ := runJoins_nonfree_select g _ hs hfg
          refine ⟨fun p hp => ?_, fun x y φ h hy => ?_⟩
          · have := hrange f o₀ p.1 p.2 hp
            simp only at ho; omega
          · rcases h with h | h | ⟨k, a, b, -, hy', -⟩
            · have := (joins_range ws f _ _ (runJoins_mem ws f _ h)).2
              simp only at this ho; omega
            · rcases ih2 x y φ h hy with h' | ⟨k, hk⟩
              · exact Or.inl h'
              · exact Or.inr ⟨k, by simp [leavesFrom, hk]⟩
            · exact absurd hy (ih1 _ (List.mem_of_getElem? hy'))
  | .tensor f g, o₀, o, ls, hs, hf => by
      simp only [leavesFrom, List.mem_append] at hs
      simp only [freeSelects, List.mem_append, not_or] at hf
      rcases hs with hs | hs
      · have ho := leaves_range f o₀ _ hs
        obtain ⟨ih1, ih2⟩ := runJoins_nonfree_select f o₀ hs hf.1
        refine ⟨fun p hp => ?_, fun x y φ h hy => ?_⟩
        · simp only [runSrc, List.mem_append] at hp
          rcases hp with hp | hp
          · exact ih1 p hp
          · have := src_range ws g _ p.1 (List.mem_map_of_mem hp)
            simp only at ho; omega
        · rcases h with h | h
          · rcases ih2 x y φ h hy with h' | ⟨k, hk⟩
            · exact Or.inl h'
            · exact Or.inr ⟨k, by simp [leavesFrom, hk]⟩
          · have := (joins_range ws g _ _ (runJoins_mem ws g _ h)).2
            simp only at this ho; omega
      · have ho := leaves_range g _ _ hs
        obtain ⟨ih1, ih2⟩ := runJoins_nonfree_select g _ hs hf.2
        refine ⟨fun p hp => ?_, fun x y φ h hy => ?_⟩
        · simp only [runSrc, List.mem_append] at hp
          rcases hp with hp | hp
          · have := src_range ws f _ p.1 (List.mem_map_of_mem hp)
            simp only at ho; omega
          · exact ih1 p hp
        · rcases h with h | h
          · have := (joins_range ws f _ _ (runJoins_mem ws f _ h)).2
            simp only at this ho; omega
          · rcases ih2 x y φ h hy with h' | ⟨k, hk⟩
            · exact Or.inl h'
            · exact Or.inr ⟨k, by simp [leavesFrom, hk]⟩
  | .select ls', o₀, o, ls, hs, hf => by
      simp only [leavesFrom, List.mem_singleton] at hs
      simp [freeSelects, hs] at hf
  | .occ _, _, _, _, hs, _ => by simp [leavesFrom] at hs
  | .read _, _, _, _, hs, _ => by simp [leavesFrom] at hs
  | .table _ _ _, _, _, _, hs, _ => by simp [leavesFrom] at hs
  | .identity _, _, _, _, hs, _ => by simp [leavesFrom] at hs
  | .cup _, _, _, _, hs, _ => by simp [leavesFrom] at hs
  | .cap _, _, _, _, hs, _ => by simp [leavesFrom] at hs

end LeafJoins

end SymPlGH.Paper.Section14Record
