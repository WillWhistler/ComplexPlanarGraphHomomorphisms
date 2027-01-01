module

public import SymPlGH.Paper.Section14RecordNodesWBPass
public import SymPlGH.Paper.Section14RecordMoveWBBareMain
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec
public import SymPlGH.Paper.Section14CompositeSourcesWBStageClear

/-!
# The clearing of a vertex writes every node for consecutive items of an intermediate diagram (Lemma 14.39 (b))

The clearing makes a tree bare (`RTree.bare`): every crossing is moved down to the leaves. On the way the operations
of Table 20 act on the tree (`RTree.TableStep`): the crossing on top of a stack read by its passage (`dualize`), moved
across an equality tensor (`moveDown`), merged with the crossing below it (`merge`), absorbed into the readout leaf
below it (`absorb`). Every node `RTree.bare` writes reads, through its children, nodes consecutive in a corner-free run
of the contour of the tree just before it is written, and the operations end at the chains of the cleared tree, with
the same contour (`RTree.bare_path`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Runs of a list inside a longer list -/

section Runs

variable {α β : Type}

theorem runs_head_prefix : ∀ (X : List (α ⊕ β)) (g : List α) (gs : List (List α)),
    contourRuns X = g :: gs → g.map Sum.inl <+: X
  | [], g, gs, h => by
    simp only [contourRuns, List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
  | .inr c :: X, g, gs, h => by
    simp only [contourRuns, List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
  | .inl a :: X, g, gs, h => by
    obtain ⟨g₀, gs₀, h₁, h₂⟩ := runs_cons_inl (β := β) a X
    rw [h₂, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simpa using runs_head_prefix X g₀ gs₀ h₁

theorem mem_runs_infix : ∀ (X : List (α ⊕ β)), ∀ g ∈ contourRuns X, g.map Sum.inl <:+: X
  | [], g, hg => by
    simp only [contourRuns, List.mem_singleton] at hg; subst hg; exact List.nil_infix
  | .inr c :: X, g, hg => by
    simp only [contourRuns, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact List.nil_infix
    · exact (mem_runs_infix X g hg).trans (List.suffix_cons _ _).isInfix
  | .inl a :: X, g, hg => by
    obtain ⟨g₀, gs₀, h₁, h₂⟩ := runs_cons_inl (β := β) a X
    rw [h₂, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact (runs_head_prefix _ _ _ h₂).isInfix
    · exact (mem_runs_infix X g (by rw [h₁]; exact List.mem_cons_of_mem _ hg)).trans (List.suffix_cons _ _).isInfix

theorem runs_prefix_mem_append_g : ∀ (A X : List (α ⊕ β)) (g : List α) (gs : List (List α)),
    contourRuns X = g :: gs → ∃ pre, pre ++ g ∈ contourRuns (A ++ X)
  | [], X, g, gs, h => ⟨[], by rw [List.nil_append, List.nil_append, h]; exact List.mem_cons_self⟩
  | .inl a :: A, X, g, gs, h => by
    obtain ⟨pre, hpre⟩ := runs_prefix_mem_append_g A X g gs h
    obtain ⟨g', gs', e₁, e₂⟩ := runs_cons_inl (β := β) a (A ++ X)
    rw [List.cons_append, e₂]
    rw [e₁] at hpre
    rcases List.mem_cons.mp hpre with e | e
    · exact ⟨a :: pre, by rw [List.cons_append, e]; exact List.mem_cons_self⟩
    · exact ⟨pre, List.mem_cons_of_mem _ e⟩
  | .inr c :: A, X, g, gs, h => by
    obtain ⟨pre, hpre⟩ := runs_prefix_mem_append_g A X g gs h
    exact ⟨pre, by rw [List.cons_append]; simp only [contourRuns]; exact List.mem_cons_of_mem _ hpre⟩

theorem infix_run_of_infix_g {G : List α} {C : List (α ⊕ β)} (h : G.map Sum.inl <:+: C) :
    ∃ H ∈ contourRuns C, G <:+: H := by
  obtain ⟨A, B, rfl⟩ := h
  obtain ⟨g, gs, -, h₂⟩ := runs_append_inl (β := β) G B
  obtain ⟨pre, hpre⟩ := runs_prefix_mem_append_g A (G.map Sum.inl ++ B) (G ++ g) gs h₂
  refine ⟨pre ++ (G ++ g), by rw [List.append_assoc]; exact hpre, ⟨pre, g, by simp⟩⟩

/-- **A run of an interval of a list lies in a run of the list.** -/
theorem runs_embed {X Y : List (α ⊕ β)} (hXY : X <:+: Y) {g : List α} (hg : g ∈ contourRuns X) :
    ∃ g' ∈ contourRuns Y, g <:+: g' :=
  infix_run_of_infix_g ((mem_runs_infix X g hg).trans hXY)

end Runs

/-! ## Paths of operations with their certificates -/

theorem RForest.contourPairs_ofTrees : ∀ l : List RTree,
    (RForest.ofTrees l).contourPairs = l.flatMap RTree.contourPairs
  | [] => rfl
  | t :: l => by simp [RForest.ofTrees, RForest.contourPairs, RForest.contourPairs_ofTrees l]

section Path

variable {ws : WordProgram} {N : ℕ}

/-- The nodes `L` stand together, or their dual does, in a run of the contour of `t` between corners. -/
def InRun (t : RTree) (L : List (ℕ × Bool)) : Prop :=
  ∃ g ∈ contourRuns t.contourPairs, L <:+: g ∨ wlpDualPairs L <:+: g

/-- **A path of operations from `a` to `b`** along which every concatenation and every dual of `ws` from `lo` to `hi`
reads, through its children, nodes standing together in a run of a tree on the path. -/
def PathTo (ws : WordProgram) (N : ℕ) (a b : RTree) (lo hi : ℕ) : Prop :=
  Relation.ReflTransGen (RTree.TableStep ws N) a b ∧
    ∀ q, lo ≤ q → q < hi → IsCatOrDual ws q → ∃ L, WUnfolds ws N q L ∧ ∃ t',
      Relation.ReflTransGen (RTree.TableStep ws N) a t' ∧ Relation.ReflTransGen (RTree.TableStep ws N) t' b ∧
        InRun t' L

theorem PathTo.refl (a : RTree) {lo hi : ℕ} (h : hi ≤ lo) : PathTo ws N a a lo hi :=
  ⟨.refl, fun _ h₁ h₂ _ => absurd (lt_of_lt_of_le h₂ h) (by omega)⟩

theorem PathTo.trans {a b c : RTree} {lo mid hi : ℕ} (h₁ : PathTo ws N a b lo mid) (h₂ : PathTo ws N b c mid hi) :
    PathTo ws N a c lo hi := by
  refine ⟨h₁.1.trans h₂.1, fun q hq hq' hcd => ?_⟩
  by_cases hm : q < mid
  · obtain ⟨L, hL, t', ha, hb, hr⟩ := h₁.2 q hq hm hcd
    exact ⟨L, hL, t', ha, hb.trans h₂.1, hr⟩
  · obtain ⟨L, hL, t', ha, hb, hr⟩ := h₂.2 q (by omega) hq' hcd
    exact ⟨L, hL, t', h₁.1.trans ha, hb, hr⟩

/-- **One operation**, every node written certified at the tree before it. -/
theorem PathTo.step {a b : RTree} {lo hi : ℕ} (h : RTree.TableStep ws N a b)
    (hq : ∀ q, lo ≤ q → q < hi → IsCatOrDual ws q → ∃ L, WUnfolds ws N q L ∧ InRun a L) : PathTo ws N a b lo hi :=
  ⟨.single h, fun q h₁ h₂ h₃ => by
    obtain ⟨L, hL, hr⟩ := hq q h₁ h₂ h₃
    exact ⟨L, hL, a, .refl, .single h, hr⟩⟩

theorem InRun.of_infix {t u : RTree} (h : t.contourPairs <:+: u.contourPairs) {L : List (ℕ × Bool)}
    (hr : InRun t L) : InRun u L := by
  obtain ⟨g, hg, hL⟩ := hr
  obtain ⟨g', hg', hgg'⟩ := runs_embed h hg
  exact ⟨g', hg', hL.elim (fun h => .inl (h.trans hgg')) fun h => .inr (h.trans hgg')⟩

theorem rtg_under (k p : ℕ) (inv : Bool) {c c' : RTree} (h : Relation.ReflTransGen (RTree.TableStep ws N) c c') :
    Relation.ReflTransGen (RTree.TableStep ws N) (.crossing k p inv c) (.crossing k p inv c') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.under k p inv hs)

theorem rtg_leg (l₁ l₂ : List RTree) {t t' : RTree} (h : Relation.ReflTransGen (RTree.TableStep ws N) t t') :
    Relation.ReflTransGen (RTree.TableStep ws N) (.equality (RForest.ofTrees (l₁ ++ t :: l₂)))
      (.equality (RForest.ofTrees (l₁ ++ t' :: l₂))) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.leg l₁ l₂ hs)

theorem PathTo.under (k p : ℕ) (inv : Bool) {c c' : RTree} {lo hi : ℕ} (h : PathTo ws N c c' lo hi) :
    PathTo ws N (.crossing k p inv c) (.crossing k p inv c') lo hi := by
  refine ⟨rtg_under k p inv h.1, fun q h₁ h₂ h₃ => ?_⟩
  obtain ⟨L, hL, t', ha, hb, hr⟩ := h.2 q h₁ h₂ h₃
  exact ⟨L, hL, .crossing k p inv t', rtg_under k p inv ha, rtg_under k p inv hb,
    hr.of_infix ⟨[.inl (p, !inv)], [.inl (p, inv)], by simp [RTree.contourPairs]⟩⟩

theorem PathTo.leg (l₁ l₂ : List RTree) {t t' : RTree} {lo hi : ℕ} (h : PathTo ws N t t' lo hi) :
    PathTo ws N (.equality (RForest.ofTrees (l₁ ++ t :: l₂))) (.equality (RForest.ofTrees (l₁ ++ t' :: l₂))) lo hi := by
  refine ⟨rtg_leg l₁ l₂ h.1, fun q h₁ h₂ h₃ => ?_⟩
  obtain ⟨L, hL, u, ha, hb, hr⟩ := h.2 q h₁ h₂ h₃
  refine ⟨L, hL, .equality (RForest.ofTrees (l₁ ++ u :: l₂)), rtg_leg l₁ l₂ ha, rtg_leg l₁ l₂ hb,
    hr.of_infix ⟨l₁.flatMap RTree.contourPairs, l₂.flatMap RTree.contourPairs, ?_⟩⟩
  simp [RTree.contourPairs, RForest.contourPairs_ofTrees]

/-- A run containing the given items of a contour. -/
theorem InRun.of_contour {t : RTree} {L : List (ℕ × Bool)} (h : L.map Sum.inl <:+: t.contourPairs) : InRun t L := by
  obtain ⟨H, hH, hLH⟩ := infix_run_of_infix_g h
  exact ⟨H, hH, .inl hLH⟩

end Path

/-! ## The bare chains -/

/-- **A stack over a tree**: the tree, or a crossing by the node of the stack over it, by the passage. -/
def stackOver (κ : ℕ) : Option ℕ → RTree → RTree
  | none, t => t
  | some P, t => .crossing κ P false t

theorem zipWith_replicate_crossing (κ P : ℕ) : ∀ ts : List RTree,
    List.zipWith (fun k' t => RTree.crossing k' P false t) (List.replicate ts.length κ) ts =
      ts.map (stackOver κ (some P))
  | [] => rfl
  | t :: ts => by simp [List.replicate_succ, stackOver, zipWith_replicate_crossing κ P ts]

theorem getD_prefix_at_cv {ws W : WordProgram} {m : List (WordNode ℕ ℕ)} (h : ws ++ m <+: W) {i : ℕ}
    (hi : i < m.length) : W.getD (ws.length + i) .empty = m.getD i .empty :=
  getD_of_append_prefix h hi

variable {W : WordProgram} {N : ℕ}

mutual
/-- **The bare chains of a tree are reached by operations of Table 20**, every node written on the way read through
its children as nodes standing together in a run of a tree on the way, and the chains have the contour of the end. -/
theorem RTree.bare_path : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (κ : ℕ), (t.bare acc s).2.1 <+: W →
    N ≤ s.1.length → ∃ fin, PathTo W N (stackOver κ acc t) fin s.1.length (t.bare acc s).2.1.length ∧
      fin.contourPairs = (t.bare acc s).1.flatMap RTree.contourPairs
  | .equality .nil, none, s, κ, _, _ =>
    ⟨.equality .nil, PathTo.refl _ (by simp [RTree.bare]), by simp [RTree.bare, stackOver, RTree.contourPairs]⟩
  | .equality .nil, some P, s, κ, _, _ =>
    ⟨.crossing κ P false (.equality .nil), PathTo.refl _ (by simp [RTree.bare]),
      by simp [RTree.bare, stackOver, RTree.contourPairs]⟩
  | .equality (.cons t rest), acc, s, κ, hW, hN => by
    rw [RTree.bare_equality_cons] at hW ⊢
    obtain ⟨us, hP, hc⟩ := RForest.bare_path (.cons t rest) acc s [] [] hW hN
    simp only [List.nil_append, List.append_nil] at hP
    refine ⟨.equality (RForest.ofTrees us), ?_, by simp [RTree.contourPairs, RForest.contourPairs_ofTrees, hc]⟩
    rcases acc with _ | P
    · have e : (RForest.cons t rest).trees.map (stackOver 0 none) = (RForest.cons t rest).trees := by
        rw [show (stackOver 0 none) = id from funext fun _ => rfl, List.map_id]
      rw [e, RForest.ofTrees_trees'] at hP
      exact hP
    · refine (PathTo.step (lo := s.1.length) (hi := s.1.length) ?_ (fun q h₁ h₂ _ => absurd h₂ (by omega))).trans hP
      have hmd := RTree.TableStep.moveDown (ws := W) (N := N) κ P false (RForest.cons t rest).trees
        (List.replicate (RForest.cons t rest).trees.length 0) (by simp)
      rw [RForest.ofTrees_trees', zipWith_replicate_crossing] at hmd
      exact hmd
  | .crossing k p inv c, acc, s, κ, hW, hN => by
    rw [RTree.bare_crossing] at hW ⊢
    rcases acc with _ | P <;> cases inv <;> simp only [pushNode] at hW ⊢
    · -- the stack starts with a crossing read by its passage
      exact RTree.bare_path c (some p) (s.1, s.2) k hW hN
    · -- the stack starts with a crossing against its passage: its dual is written
      have hgrow := Section14Composite.RTree.bare_programGrow c (some s.1.length) (s.1 ++ [.dual p], s.2)
      obtain ⟨m, hm⟩ := hgrow
      have hpre : s.1 ++ [WordNode.dual p] <+: W := List.IsPrefix.trans ⟨m, hm.symm⟩ hW
      have g₀ : W.getD s.1.length .empty = .dual p := by
        simpa using getD_prefix_at_cv hpre (i := 0) (by simp)
      have hn : WReads W N s.1.length [(p, true)] := by
        have := WReads.dual hN g₀ (WReads.atom p); simpa [wlpDualPairs] using this
      obtain ⟨fin, hP, hc⟩ := RTree.bare_path c (some s.1.length) (s.1 ++ [.dual p], s.2) k hW
        (by simp; omega)
      refine ⟨fin, (PathTo.step (lo := s.1.length) (hi := s.1.length + 1)
        (RTree.TableStep.dualize k p k s.1.length c hn) fun q h₁ h₂ _ => ?_).trans ?_, hc⟩
      · have : q = s.1.length := by omega
        subst this
        refine ⟨[(p, true)], .inr ⟨p, [(p, false)], g₀, .atom p, by simp [wlpDualPairs]⟩, ?_⟩
        refine InRun.of_contour ⟨Sum.inl (p, false) :: c.contourPairs, [], ?_⟩
        simp [stackOver, RTree.contourPairs]
      · simpa [stackOver] using hP
    · -- a stack over a crossing read by its passage: merged
      have hgrow := Section14Composite.RTree.bare_programGrow c (some s.1.length) (s.1 ++ [.cat p P], s.2)
      obtain ⟨m, hm⟩ := hgrow
      have hpre : s.1 ++ [WordNode.cat p P] <+: W := List.IsPrefix.trans ⟨m, hm.symm⟩ hW
      have g₀ : W.getD s.1.length .empty = .cat p P := by
        simpa using getD_prefix_at_cv hpre (i := 0) (by simp)
      have hn : WReads W N s.1.length [(p, false), (P, false)] := by
        simpa using WReads.cat hN g₀ (WReads.atom p) (WReads.atom P)
      obtain ⟨fin, hP, hc⟩ := RTree.bare_path c (some s.1.length) (s.1 ++ [.cat p P], s.2) κ hW
        (by simp; omega)
      refine ⟨fin, (PathTo.step (lo := s.1.length) (hi := s.1.length + 1)
        (RTree.TableStep.merge κ P k p κ s.1.length false false c hn) fun q h₁ h₂ _ => ?_).trans ?_, hc⟩
      · have : q = s.1.length := by omega
        subst this
        refine ⟨[(p, false), (P, false)], .inl ⟨p, P, _, _, g₀, .atom p, .atom P, rfl⟩, ?_⟩
        refine InRun.of_contour ⟨[Sum.inl (P, true), Sum.inl (p, true)] ++ c.contourPairs, [], ?_⟩
        simp [stackOver, RTree.contourPairs]
      · simpa [stackOver] using hP
    · -- a stack over a crossing against its passage: the dual, then merged
      have hgrow := Section14Composite.RTree.bare_programGrow c (some (s.1.length + 1))
        (s.1 ++ [.dual p, .cat s.1.length P], s.2)
      obtain ⟨m, hm⟩ := hgrow
      have hpre : s.1 ++ [WordNode.dual p, .cat s.1.length P] <+: W := List.IsPrefix.trans ⟨m, hm.symm⟩ hW
      have g₀ : W.getD s.1.length .empty = .dual p := by
        simpa using getD_prefix_at_cv hpre (i := 0) (by simp)
      have g₁ : W.getD (s.1.length + 1) .empty = .cat s.1.length P := by
        simpa using getD_prefix_at_cv hpre (i := 1) (by simp)
      have hd : WReads W N s.1.length [(p, true)] := by
        have := WReads.dual hN g₀ (WReads.atom p); simpa [wlpDualPairs] using this
      have hn : WReads W N (s.1.length + 1) [(p, true), (P, false)] := by
        simpa using WReads.cat (by omega) g₁ hd (WReads.atom P)
      obtain ⟨fin, hP, hc⟩ := RTree.bare_path c (some (s.1.length + 1))
        (s.1 ++ [.dual p, .cat s.1.length P], s.2) κ hW (by simp; omega)
      refine ⟨fin, (PathTo.step (lo := s.1.length) (hi := s.1.length + 2)
        (RTree.TableStep.merge κ P k p κ (s.1.length + 1) false true c hn) fun q h₁ h₂ _ => ?_).trans ?_, hc⟩
      · have hin : InRun (.crossing κ P false (.crossing k p true c)) [(p, true), (P, false)] := by
          refine InRun.of_contour ⟨[Sum.inl (P, true), Sum.inl (p, false)] ++ c.contourPairs, [], ?_⟩
          simp [RTree.contourPairs]
        have : q = s.1.length ∨ q = s.1.length + 1 := by omega
        rcases this with rfl | rfl
        · refine ⟨[(p, true)], .inr ⟨p, [(p, false)], g₀, .atom p, by simp [wlpDualPairs]⟩, ?_⟩
          exact InRun.of_contour ⟨[Sum.inl (P, true), Sum.inl (p, false)] ++ c.contourPairs, [Sum.inl (P, false)],
            by simp [stackOver, RTree.contourPairs]⟩
        · exact ⟨_, .inl ⟨s.1.length, P, _, _, g₁, hd, .atom P, rfl⟩, by simpa [stackOver] using hin⟩
      · have e : (s.1 ++ [WordNode.dual p, .cat s.1.length P]).length = s.1.length + 2 := by simp
        rw [e] at hP
        exact hP
  | .readout _ _ _ _, none, s, κ, _, _ =>
    ⟨_, PathTo.refl _ (by simp [RTree.bare]), by simp [RTree.bare, stackOver, RTree.contourPairs]⟩
  | .readout kr k z d, some P, s, κ, hW, hN => by
    have hpre : s.1 ++ absorbNodes s.1 P z false <+: W := hW
    simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte] at hpre
    have g₀ : W.getD s.1.length .empty = .dual P := by
      simpa using getD_prefix_at_cv hpre (i := 0) (by simp)
    have g₁ : W.getD (s.1.length + 1) .empty = .cat s.1.length z := by
      simpa using getD_prefix_at_cv hpre (i := 1) (by simp)
    have g₂ : W.getD (s.1.length + 2) .empty = .cat (s.1.length + 1) P := by
      simpa using getD_prefix_at_cv hpre (i := 2) (by simp)
    have hd : WReads W N s.1.length [(P, true)] := by
      have := WReads.dual hN g₀ (WReads.atom P); simpa [wlpDualPairs] using this
    have h₁ : WReads W N (s.1.length + 1) [(P, true), (z, false)] := by
      simpa using WReads.cat (by omega) g₁ hd (WReads.atom z)
    have h₂ : WReads W N (s.1.length + 2) [(P, true), (z, false), (P, false)] := by
      simpa using WReads.cat (by omega) g₂ h₁ (WReads.atom P)
    refine ⟨.readout s.2 k (s.1.length + 2) (d + 1), PathTo.step
      (RTree.TableStep.absorb κ P false kr k z d s.2 (s.1.length + 2) (by simpa using h₂)) fun q h₁' h₂' _ => ?_,
      by simp [RTree.bare, RTree.contourPairs]⟩
    have hq : q = s.1.length ∨ q = s.1.length + 1 ∨ q = s.1.length + 2 := by
      simp [RTree.bare, absorbNodes] at h₂'; omega
    have hc : ((P, true) :: (z, false) :: [(P, false)]).map Sum.inl <:+:
        (stackOver κ (some P) (.readout kr k z d)).contourPairs := by
      simp [stackOver, RTree.contourPairs]
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, .inr ⟨P, [(P, false)], g₀, .atom P, rfl⟩, InRun.of_contour
        ((by simp [wlpDualPairs] : (wlpDualPairs [(P, false)]).map Sum.inl <+: _).isInfix.trans hc)⟩
    · exact ⟨_, .inl ⟨s.1.length, z, _, _, g₁, hd, .atom z, rfl⟩, InRun.of_contour
        ((by simp : ([(P, true)] ++ [(z, false)]).map Sum.inl <+: _).isInfix.trans hc)⟩
    · exact ⟨_, .inl ⟨s.1.length + 1, P, _, _, g₂, h₁, .atom P, rfl⟩, InRun.of_contour (by simpa using hc)⟩
  | .corner _, none, s, κ, _, _ =>
    ⟨_, PathTo.refl _ (by simp [RTree.bare]), by simp [RTree.bare, stackOver, RTree.contourPairs]⟩
  | .corner c, some P, s, κ, _, _ =>
    ⟨.crossing κ P false (.corner c), PathTo.refl _ (by simp [RTree.bare]),
      by simp [RTree.bare, stackOver, RTree.contourPairs]⟩

/-- **The bare chains of the trees of a forest**, each tree under the stack, in a list of legs. -/
theorem RForest.bare_path : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (l₁ l₂ : List RTree),
    (cs.bare acc s).2.1 <+: W → N ≤ s.1.length → ∃ us,
      PathTo W N (.equality (RForest.ofTrees (l₁ ++ cs.trees.map (stackOver 0 acc) ++ l₂)))
        (.equality (RForest.ofTrees (l₁ ++ us ++ l₂))) s.1.length (cs.bare acc s).2.1.length ∧
      us.flatMap RTree.contourPairs = (cs.bare acc s).1.flatMap RTree.contourPairs
  | .nil, acc, s, l₁, l₂, _, _ => ⟨[], PathTo.refl _ (by simp [RForest.bare]), by simp [RForest.bare]⟩
  | .cons t rest, acc, s, l₁, l₂, hW, hN => by
    rw [RForest.bare_cons] at hW ⊢
    obtain ⟨m₁, hm₁⟩ := Section14Composite.RForest.bare_programGrow rest acc (t.bare acc s).2
    have hW₁ : (t.bare acc s).2.1 <+: W := List.IsPrefix.trans ⟨m₁, hm₁.symm⟩ hW
    obtain ⟨fin, hP, hc⟩ := RTree.bare_path t acc s 0 hW₁ hN
    obtain ⟨m₀, hm₀⟩ := Section14Composite.RTree.bare_programGrow t acc s
    have hN₁ : N ≤ (t.bare acc s).2.1.length := by rw [hm₀]; simp; omega
    obtain ⟨us, hQ, hc'⟩ := RForest.bare_path rest acc (t.bare acc s).2 (l₁ ++ [fin]) l₂ hW hN₁
    refine ⟨fin :: us, ?_, by simp [hc, hc']⟩
    have e₁ : l₁ ++ (RForest.cons t rest).trees.map (stackOver 0 acc) ++ l₂ =
        l₁ ++ stackOver 0 acc t :: (rest.trees.map (stackOver 0 acc) ++ l₂) := by simp [RForest.trees]
    have e₂ : l₁ ++ fin :: (rest.trees.map (stackOver 0 acc) ++ l₂) =
        l₁ ++ [fin] ++ rest.trees.map (stackOver 0 acc) ++ l₂ := by simp
    have e₃ : l₁ ++ [fin] ++ us ++ l₂ = l₁ ++ fin :: us ++ l₂ := by simp
    rw [e₁]
    refine (hP.leg l₁ _).trans ?_
    rw [e₂, ← e₃]
    exact hQ
end

/-! ## The clearing of a vertex -/

theorem RTree.collapse_contourPairs : ∀ l : List RTree, (RTree.collapse l).contourPairs = l.flatMap RTree.contourPairs
  | [] => by simp [RTree.collapse, RTree.contourPairs, RForest.contourPairs]
  | [t] => by simp [RTree.collapse]
  | t :: u :: ts => by
    simp only [RTree.collapse, RTree.contourPairs, RForest.contourPairs_ofTrees]

theorem mem_appendStretch_trees (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree))
    {g : Bool × RTree} (hg : g ∈ more) : g.2 ∈ (appendStretch ss i more).flatMap fun s => s.2.map Prod.snd := by
  unfold appendStretch
  split
  · next h =>
    refine List.mem_flatMap.mpr ⟨((ss.modify (ss.findIdx fun s => s.1 == i) fun s => (s.1, s.2 ++ more))[
      ss.findIdx fun s => s.1 == i]'(by simpa using h)), List.getElem_mem _, ?_⟩
    rw [List.getElem_modify]
    simp only [↓reduceIte]
    exact List.mem_map_of_mem (List.mem_append_right _ hg)
  · split
    · next h => subst h; simp at hg
    · exact List.mem_flatMap.mpr ⟨(i, more), List.mem_append_right _ (List.mem_singleton_self _),
        List.mem_map_of_mem hg⟩

/-- **The clearing of a vertex writes every node for consecutive items of an intermediate diagram** (Lemma 14.39
(b)): the tree of the vertex, re-rooted and made bare by operations of Table 20, ends at the trees of the cleared
record, and every concatenation and every dual written reads, through its children, nodes standing together in a run
of a tree on the way. -/
theorem Record.clearVertex_nodes (r : Record) (x : ℕ) :
    r.program <+: (r.clearVertex x).program ∧ ∀ q, r.program.length ≤ q → q < (r.clearVertex x).program.length →
      IsCatOrDual (r.clearVertex x).program q → ∃ L, WUnfolds (r.clearVertex x).program r.program.length q L ∧
        r.TreeConsecutive (r.clearVertex x).program r.program.length (r.clearVertex x) L := by
  unfold Record.clearVertex
  split
  · exact ⟨List.prefix_refl _, fun q h₁ h₂ _ => absurd h₂ (by omega)⟩
  · next ρ ch gp ws hcd =>
    unfold Record.clearData at hcd
    split at hcd
    · next hlt =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hcd
      obtain ⟨-, hch, -, hws⟩ := hcd
      set v := r.vertexTrees[r.hubIndex x]
      set t₁ := Section14Record.rerootAt r.graph r.freshKey x v.1 v.2 with ht₁
      have hgrow := Section14Composite.RTree.bare_programGrow t₁ none (r.program, r.freshKey + r.freshKey)
      obtain ⟨m, hm⟩ := hgrow
      simp only at hm
      rw [hws] at hm
      refine ⟨⟨m, hm.symm⟩, ?_⟩
      have hW : (t₁.bare none (r.program, r.freshKey + r.freshKey)).2.1 <+: ws := by rw [hws]
      obtain ⟨fin, hP, hc⟩ := RTree.bare_path (W := ws) (N := r.program.length) t₁ none
        (r.program, r.freshKey + r.freshKey) 0 hW le_rfl
      rw [hws] at hP
      simp only [stackOver] at hP
      -- the re-rooting
      have hroot : Relation.ReflTransGen (RTree.TableStep ws r.program.length) v.2 t₁ := by
        simp only [t₁, Section14Record.rerootAt]
        split
        · exact .single (.reroot _ _ _ _)
        · exact .refl
      have hvt : v.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hlt))
      -- the trees of the cleared record
      set u : Record := { r with
          vertexTrees := r.vertexTrees.set (r.hubIndex x)
            (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
          stretches := appendStretch r.stretches (r.graph.R x)
            ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
          faces := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).1
          program := ws
          exprs := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.1
          forms := (clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)).2.2 }
      have hus : ∃ us : List RTree, (∀ w ∈ us, w ∈ u.rtrees) ∧
          fin.contourPairs = us.flatMap RTree.contourPairs := by
        refine ⟨(ch.takeWhile fun t => t.cornerNames.isEmpty) ++
          [RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)], fun w hw => ?_, ?_⟩
        · rcases List.mem_append.mp hw with hw | hw
          · refine List.mem_append_right _ ?_
            have := mem_appendStretch_trees r.stretches (r.graph.R x)
              ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
              (g := (r.graph.shore.getD x false, w)) (List.mem_map_of_mem hw)
            exact this
          · rw [List.mem_singleton] at hw; subst hw
            refine List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_set (l := r.vertexTrees)
              (i := r.hubIndex x) hlt _, rfl⟩)
        · rw [hc, ← hch]
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            RTree.collapse_contourPairs]
          rw [← List.flatMap_append, List.takeWhile_append_dropWhile]
      intro q hq hq' hcd
      obtain ⟨L, hL, t', ha, hb, hr⟩ := hP.2 q hq (by simpa using hq') hcd
      exact ⟨L, hL, v.2, .tree hvt, t', fin, hroot.trans ha, hb, .inl hus, hr⟩
    · exact absurd hcd (by simp)

/-- **The clearing of a vertex writes every node for consecutive items** (Lemma 14.39 (b)), each read in an
intermediate diagram of the operations of Table 20 on the tree of the vertex. -/
theorem Record.clearVertex_nodesConsecutive {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (r : Record)
    (x : ℕ) : Record.NodesConsecutive Cat K r (r.clearVertex x) := by
  obtain ⟨hp, hq⟩ := r.clearVertex_nodes x
  refine ⟨hp, [], by simp, fun q h₁ h₂ h₃ => ?_⟩
  obtain ⟨L, hL, hT⟩ := hq q h₁ h₂ h₃
  exact .inl ⟨L, hL, .inr ⟨r, r.clearVertex x, by simp, hT⟩⟩

end SymPlGH.Paper.Section14Record
