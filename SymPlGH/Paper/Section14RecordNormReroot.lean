module

public import SymPlGH.Paper.Section14RecordNormMerged

/-!
# Re-rooting keeps the structure of a tree of a record against the state (proof of Lemma 14.23)

Re-rooting a tree of the diagram at a leaf (`CTree.rerootIn`) reverses the strips on the path and regroups the
children of each COPY vertex on it into a new COPY vertex. When a record tree has the structure of a state tree
(`CTree.Merged`), the re-rooted trees keep it (`CTree.Merged.rerootIn`): a stack of strips is re-rooted into the
reversed stack of dual strips (`revStack`), and where a COPY child of the state was spliced into the record, the
re-rooted state tree differs from the spliced one only by a run of children wrapped in a COPY vertex (`CTree.Wrap`),
which `Merged` allows (`CTree.Merged.wrap`). For trees of the record this is `RTree.merged_rerootIn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Forests -/

theorem CForest.ofList_toList' : ∀ cs : CForest, CForest.ofList cs.toList = cs
  | .nil => rfl
  | .cons t rest => by simp only [CForest.toList, CForest.ofList, CForest.ofList_toList' rest]

theorem CForest.toList_forestApp : ∀ a b : CForest, (forestApp a b).toList = a.toList ++ b.toList
  | .nil, _ => rfl
  | .cons t rest, b => by simp only [forestApp, CForest.toList, CForest.toList_forestApp rest b, List.cons_append]

theorem forestApp_eq_nil {a b : CForest} (h : forestApp a b = .nil) : a = .nil ∧ b = .nil := by
  cases a with
  | nil => exact ⟨rfl, h⟩
  | cons t rest => cases h

theorem CForest.leaves_forestApp : ∀ a b : CForest, (forestApp a b).leaves = a.leaves ++ b.leaves
  | .nil, _ => rfl
  | .cons t rest, b => by simp only [forestApp, CForest.leaves, CForest.leaves_forestApp rest b, List.append_assoc]

/-! ## A run of children wrapped in a COPY vertex -/

mutual
/-- **Two state trees that differ by one run of children wrapped in a COPY vertex**, somewhere below strips and COPY
vertices. -/
inductive CTree.Wrap : CTree → CTree → Prop
  | strip (W : Word) (a b : List ℕ) {c c' : CTree} : CTree.Wrap c c' → CTree.Wrap (.strip W a b c) (.strip W a b c')
  | copy {F F' : CForest} : CForest.WrapF F F' → CTree.Wrap (.copy F) (.copy F')

/-- Two forests that differ by one run of children wrapped in a COPY vertex. -/
inductive CForest.WrapF : CForest → CForest → Prop
  | here (A M B : CForest) : M ≠ .nil → CForest.WrapF (forestApp A (forestApp M B)) (forestApp A (.cons (.copy M) B))
  | child (A : CForest) {t t' : CTree} (B : CForest) : CTree.Wrap t t' →
      CForest.WrapF (forestApp A (.cons t B)) (forestApp A (.cons t' B))
end

theorem CForest.WrapF.append_right {F F' : CForest} (h : CForest.WrapF F F') (R : CForest) :
    CForest.WrapF (forestApp F R) (forestApp F' R) := by
  cases h with
  | here A M B hM =>
    have := CForest.WrapF.here A M (forestApp B R) hM
    simpa [forestApp_assoc, forestApp] using this
  | child A B ht =>
    have := CForest.WrapF.child A (forestApp B R) ht
    simpa [forestApp_assoc, forestApp] using this

theorem CForest.WrapF.prepend {F F' : CForest} (h : CForest.WrapF F F') (P : CForest) :
    CForest.WrapF (forestApp P F) (forestApp P F') := by
  cases h with
  | here A M B hM =>
    have := CForest.WrapF.here (forestApp P A) M B hM
    simpa [forestApp_assoc] using this
  | child A B ht =>
    have := CForest.WrapF.child (forestApp P A) B ht
    simpa [forestApp_assoc] using this

theorem CForest.WrapF.ne_nil {F F' : CForest} (h : CForest.WrapF F F') : F ≠ .nil ∧ F' ≠ .nil := by
  cases h with
  | here A M B hM =>
    refine ⟨fun e => hM (forestApp_eq_nil (forestApp_eq_nil e).2).1, fun e => ?_⟩
    have := (forestApp_eq_nil e).2
    cases this
  | child A B _ =>
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := (forestApp_eq_nil e).2
      cases this
    · have := (forestApp_eq_nil e).2
      cases this

theorem CForest.WrapF.cases' {F F' : CForest} (h : CForest.WrapF F F') :
    (∃ A M B, F = forestApp A (forestApp M B) ∧ F' = forestApp A (.cons (.copy M) B) ∧ M ≠ .nil) ∨
      (∃ A t t' B, F = forestApp A (.cons t B) ∧ F' = forestApp A (.cons t' B) ∧ CTree.Wrap t t') := by
  cases h with
  | here A M B hM => exact .inl ⟨A, M, B, rfl, rfl, hM⟩
  | child A B ht => exact .inr ⟨A, _, _, B, rfl, rfl, ht⟩

theorem wrap_strip_inv {W : Word} {a b : List ℕ} {c Z : CTree} (h : CTree.Wrap (.strip W a b c) Z) :
    ∃ c', Z = .strip W a b c' ∧ CTree.Wrap c c' := by
  generalize hx : CTree.strip W a b c = x at h
  cases h with
  | strip W' a' b' hc => obtain ⟨rfl, rfl, rfl, rfl⟩ := CTree.strip.inj hx; exact ⟨_, rfl, hc⟩
  | copy => cases hx

theorem wrap_copy_inv {F : CForest} {Z : CTree} (h : CTree.Wrap (.copy F) Z) :
    ∃ F', Z = .copy F' ∧ CForest.WrapF F F' := by
  generalize hx : CTree.copy F = x at h
  cases h with
  | strip => cases hx
  | copy hF => cases hx; exact ⟨_, rfl, hF⟩

theorem wrap_stackOn_inv : ∀ (ps : StripStack) {C Z : CTree}, CTree.Wrap (stackOn ps C) Z →
    ∃ C', Z = stackOn ps C' ∧ CTree.Wrap C C'
  | [], _, Z, h => ⟨Z, rfl, h⟩
  | (W, a, b) :: ps, C, Z, h => by
    obtain ⟨c', rfl, hc⟩ := wrap_strip_inv h
    obtain ⟨C', rfl, hC⟩ := wrap_stackOn_inv ps hc
    exact ⟨C', rfl, hC⟩

theorem forestApp_eq_cons {A F : CForest} {T : CTree} {TS : CForest} (h : forestApp A F = .cons T TS) :
    (A = .nil ∧ F = .cons T TS) ∨ ∃ A', A = .cons T A' ∧ TS = forestApp A' F := by
  cases A with
  | nil => exact .inl ⟨rfl, h⟩
  | cons a A' =>
    simp only [forestApp, CForest.cons.injEq] at h
    exact .inr ⟨A', by rw [h.1], h.2.symm⟩

mutual
/-- **`Merged` survives wrapping a run of children of the state in a COPY vertex.** -/
theorem CTree.Merged.wrap : ∀ {y Z : CTree}, CTree.Merged y Z → ∀ {Z' : CTree}, CTree.Wrap Z Z' → CTree.Merged y Z'
  | _, _, .leaf _, _, h => by cases h
  | _, _, .decoder _ _, _, h => by cases h
  | _, _, .strip ps c C hne hs hm, _, h => by
    obtain ⟨C', rfl, hC⟩ := wrap_stackOn_inv ps h
    exact .strip ps c C' hne hs (CTree.Merged.wrap hm hC)
  | _, _, .copy cs CS hF, _, h => by
    obtain ⟨F', rfl, hW⟩ := wrap_copy_inv h
    rcases hW.cases' with ⟨A, M, B, e₁, rfl, hM⟩ | ⟨A, t, t', B, e₁, rfl, ht⟩
    · exact .copy _ _ (CForest.MergedF.wrapHere hF A M B e₁ hM)
    · exact .copy _ _ (CForest.MergedF.wrapChild hF A B e₁ ht)

theorem CForest.MergedF.wrapHere : ∀ {ys F : CForest}, CForest.MergedF ys F → ∀ (A M B : CForest),
    F = forestApp A (forestApp M B) → M ≠ .nil → CForest.MergedF ys (forestApp A (.cons (.copy M) B))
  | _, _, .nil, A, M, B, e, hM => by
    exact absurd (forestApp_eq_nil (forestApp_eq_nil e.symm).2).1 hM
  | _, _, .cons y T ys' TS hm hr, A, M, B, e, hM => by
    rcases forestApp_eq_cons e.symm with ⟨rfl, e'⟩ | ⟨A', rfl, e'⟩
    · have : CForest.MergedF (.cons y ys') (forestApp M B) := by rw [e']; exact .cons y T ys' TS hm hr
      exact .splice _ M B hM this
    · exact .cons y T ys' _ hm (CForest.MergedF.wrapHere hr A' M B e' hM)
  | _, _, .splice cs inner rest hne hr, A, M, B, e, hM => by
    rcases forestApp_eq_cons e.symm with ⟨rfl, e'⟩ | ⟨A', rfl, e'⟩
    · have : CForest.MergedF cs (forestApp M B) := by rw [e']; exact .splice cs inner rest hne hr
      exact .splice _ M B hM this
    · have h₁ := CForest.MergedF.wrapHere hr (forestApp inner A') M B (by rw [e', forestApp_assoc]) hM
      rw [forestApp_assoc] at h₁
      exact .splice cs inner _ hne h₁

theorem CForest.MergedF.wrapChild : ∀ {ys F : CForest}, CForest.MergedF ys F → ∀ (A : CForest) {t t' : CTree}
    (B : CForest), F = forestApp A (.cons t B) → CTree.Wrap t t' → CForest.MergedF ys (forestApp A (.cons t' B))
  | _, _, .nil, A, _, _, B, e, _ => by
    have := (forestApp_eq_nil e.symm).2; cases this
  | _, _, .cons y T ys' TS hm hr, A, t, t', B, e, ht => by
    rcases forestApp_eq_cons e.symm with ⟨rfl, e'⟩ | ⟨A', rfl, e'⟩
    · simp only [CForest.cons.injEq] at e'
      obtain ⟨e₁, e₂⟩ := e'
      rw [e₁] at ht
      rw [e₂]
      exact .cons y t' ys' TS (CTree.Merged.wrap hm ht) hr
    · exact .cons y T ys' _ hm (CForest.MergedF.wrapChild hr A' B e' ht)
  | _, _, .splice cs inner rest hne hr, A, t, t', B, e, ht => by
    rcases forestApp_eq_cons e.symm with ⟨rfl, e'⟩ | ⟨A', rfl, e'⟩
    · simp only [CForest.cons.injEq] at e'
      obtain ⟨e₁, e₂⟩ := e'
      rw [e₁] at ht
      rw [e₂]
      obtain ⟨F', rfl, hW⟩ := wrap_copy_inv ht
      have hne' := hW.ne_nil.2
      rcases hW.cases' with ⟨A₀, M, B₀, e₁, rfl, hM⟩ | ⟨A₀, t₀, t₀', B₀, e₁, rfl, ht₀⟩
      · have h₁ := CForest.MergedF.wrapHere hr A₀ M (forestApp B₀ rest) (by rw [e₁]; simp [forestApp_assoc]) hM
        refine .splice cs _ rest hne' ?_
        simpa [forestApp_assoc, forestApp] using h₁
      · have h₁ := CForest.MergedF.wrapChild hr A₀ (forestApp B₀ rest) (by rw [e₁]; simp [forestApp_assoc, forestApp])
          ht₀
        refine .splice cs _ rest hne' ?_
        simpa [forestApp_assoc, forestApp] using h₁
    · have h₁ := CForest.MergedF.wrapChild hr (forestApp inner A') B (by rw [e', forestApp_assoc]) ht
      rw [forestApp_assoc] at h₁
      exact .splice cs inner _ hne h₁
end

/-! ## Facts on `Merged` -/

theorem leaves_stackOn : ∀ (ps : StripStack) (C : CTree), (stackOn ps C).leaves = C.leaves
  | [], _ => rfl
  | (W, a, b) :: ps, C => by simp only [stackOn, CTree.leaves, leaves_stackOn ps C]

mutual
theorem CTree.Merged.leaves_eq : ∀ {x T : CTree}, CTree.Merged x T → x.leaves = T.leaves
  | _, _, .leaf _ => rfl
  | _, _, .decoder _ _ => rfl
  | _, _, .strip ps c C _ _ hm => by
    rw [show CTree.leaves (.strip (stackWord ps) (stackA ps) (stackB ps) c) = c.leaves from rfl,
      CTree.Merged.leaves_eq hm]
    exact (leaves_stackOn ps C).symm
  | _, _, .copy _ _ hF => by simp only [CTree.leaves]; exact CForest.MergedF.leaves_eq hF

theorem CForest.MergedF.leaves_eq : ∀ {cs CS : CForest}, CForest.MergedF cs CS → cs.leaves = CS.leaves
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ hm hr => by
    simp only [CForest.leaves, CTree.Merged.leaves_eq hm, CForest.MergedF.leaves_eq hr]
  | _, _, .splice _ inner rest _ hr => by
    rw [CForest.MergedF.leaves_eq hr, CForest.leaves_forestApp]
    rfl
end

mutual
theorem CTree.Merged.companion : ∀ {x T : CTree}, CTree.Merged x T → True
  | _, _, _ => trivial

/-- **`Merged` on forests one after the other.** -/
theorem CForest.MergedF.append : ∀ {a A : CForest}, CForest.MergedF a A → ∀ {b B : CForest},
    CForest.MergedF b B → CForest.MergedF (forestApp a b) (forestApp A B)
  | _, _, .nil, _, _, hb => hb
  | _, _, .cons t T ts TS hm hr, _, _, hb => .cons t T _ _ hm (CForest.MergedF.append hr hb)
  | _, _, .splice cs inner rest hne hr, _, B, hb => by
    have h₁ := CForest.MergedF.append hr hb
    rw [forestApp_assoc] at h₁
    exact .splice _ inner _ hne h₁
end

/-! ## Stacks re-rooted -/

/-- **A stack of strips re-rooted**: the dual strips with exchanged sides, in reverse order. -/
def revStack (ps : StripStack) : StripStack := (ps.map fun x => (WordNode.dualWord x.1, x.2.2, x.2.1)).reverse

theorem revStack_cons (W : Word) (a b : List ℕ) (ps : StripStack) :
    revStack ((W, a, b) :: ps) = revStack ps ++ [(WordNode.dualWord W, b, a)] := by
  simp [revStack]

theorem rerootIn_stackOn (k : ℕ) : ∀ (ps : StripStack) (C H : CTree),
    (stackOn ps C).rerootIn k H = C.rerootIn k (stackOn (revStack ps) H)
  | [], C, H => rfl
  | (W, a, b) :: ps, C, H => by
    simp only [stackOn, CTree.rerootIn, rerootIn_stackOn k ps C, revStack_cons, stackOn_append']

theorem stackWord_revStack : ∀ ps : StripStack, stackWord (revStack ps) = WordNode.dualWord (stackWord ps)
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [revStack_cons, stackWord_append_norm, stackWord_revStack ps]
    simp [stackWord, WordNode.dualWord]

theorem stackA_revStack : ∀ ps : StripStack, stackA (revStack ps) = stackB ps
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [revStack_cons, stackA_append', stackA_revStack ps]
    simp [stackA, stackB]

theorem stackB_revStack : ∀ ps : StripStack, stackB (revStack ps) = stackA ps
  | [] => rfl
  | (W, a, b) :: ps => by
    rw [revStack_cons, stackB_append', stackB_revStack ps]
    simp [stackA, stackB]

theorem sidesOK_revStack {ps : StripStack} (h : SidesOK ps) : SidesOK (revStack ps) := by
  intro x hx
  simp only [revStack, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := h y hy
  simp only [Decision.Even.Open.length_dualWord]
  exact ⟨this.2, this.1⟩

theorem revStack_ne {ps : StripStack} (h : ps ≠ []) : revStack ps ≠ [] := by
  simpa [revStack] using h

/-! ## Re-rooting and wrapped runs -/

/-- The contexts of a re-rooting, one run wrapped apart. -/
def WrapC (X : CTree) (pre : List CTree) (X' : CTree) (pre' : List CTree) : Prop :=
  ∀ A : CForest, CForest.WrapF (forestApp A (CForest.ofList (X :: pre.reverse)))
    (forestApp A (CForest.ofList (X' :: pre'.reverse)))

theorem WrapC.cons {X X' : CTree} {pre pre' : List CTree} (h : WrapC X pre X' pre') (t : CTree) :
    WrapC X (t :: pre) X' (t :: pre') := by
  intro A
  have := (h A).append_right (.cons t .nil)
  simpa [CForest.ofList_append, forestApp_assoc, CForest.ofList, forestApp] using this

mutual
theorem CTree.wrap_rerootIn (k : ℕ) : ∀ (t : CTree) {X X' : CTree}, CTree.Wrap X X' →
    CTree.Wrap (t.rerootIn k X) (t.rerootIn k X')
  | .copy cs, X, X', h => by
    simp only [CTree.rerootIn]
    exact CForest.wrap_rerootIn k cs (fun A => by
      have := CForest.WrapF.child A (CForest.ofList []) h
      simpa [CForest.ofList] using this) (.inr h)
  | .strip W a b c, X, X', h => by
    simp only [CTree.rerootIn]
    exact CTree.wrap_rerootIn k c (.strip _ _ _ h)
  | .decoder _ _, _, _, h => h
  | .leaf _, _, _, h => h

theorem CForest.wrap_rerootIn (k : ℕ) : ∀ (G : CForest) {X X' : CTree} {pre pre' : List CTree},
    WrapC X pre X' pre' → (k ∈ G.leaves ∨ CTree.Wrap X X') →
    CTree.Wrap (G.rerootIn k X pre) (G.rerootIn k X' pre')
  | .nil, _, _, _, _, _, hk => by
    rcases hk with hk | hk
    · simp [CForest.leaves] at hk
    · exact hk
  | .cons t rest, X, X', pre, pre', h, hk => by
    simp only [CForest.rerootIn]
    split_ifs with ht
    · refine CTree.wrap_rerootIn k t (.copy ?_)
      have := h rest
      simpa [CForest.ofList_append, CForest.ofList_toList'] using this
    · refine CForest.wrap_rerootIn k rest (h.cons t) ?_
      rcases hk with hk | hk
      · simp only [CForest.leaves, List.mem_append] at hk
        exact .inl (hk.resolve_left ht)
      · exact .inr hk
end

theorem CForest.wrap_rerootIn' (k : ℕ) (G : CForest) {X X' : CTree} {pre pre' : List CTree}
    (h : WrapC X pre X' pre') (hk : k ∈ G.leaves) :
    CTree.Wrap (G.rerootIn k X pre) (G.rerootIn k X' pre') :=
  CForest.wrap_rerootIn k G h (.inl hk)

theorem CForest.rerootIn_forestApp_out (k : ℕ) (rest : CForest) (H : CTree) :
    ∀ (inner : CForest) (P : List CTree), k ∉ inner.leaves →
      (forestApp inner rest).rerootIn k H P = rest.rerootIn k H (inner.toList.reverse ++ P)
  | .nil, P, _ => rfl
  | .cons t inner, P, hk => by
    simp only [CForest.leaves, List.mem_append, not_or] at hk
    simp only [forestApp, CForest.rerootIn, if_neg hk.1, CForest.toList, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact CForest.rerootIn_forestApp_out k rest H inner (t :: P) hk.2

theorem CForest.rerootIn_forestApp_in (k : ℕ) (rest : CForest) (H : CTree) (PRE : List CTree) :
    ∀ (inner : CForest) (Q : List CTree), k ∈ inner.leaves →
      CTree.Wrap ((forestApp inner rest).rerootIn k H (Q ++ PRE))
        (inner.rerootIn k (.copy (CForest.ofList (rest.toList ++ H :: PRE.reverse))) Q)
  | .nil, Q, hk => by simp [CForest.leaves] at hk
  | .cons t inner, Q, hk => by
    simp only [forestApp, CForest.rerootIn]
    split_ifs with ht
    · refine CTree.wrap_rerootIn k t (.copy ?_)
      have := CForest.WrapF.here inner (CForest.ofList (rest.toList ++ H :: PRE.reverse))
        (CForest.ofList Q.reverse) (by cases rest.toList <;> simp [CForest.ofList])
      simpa [CForest.toList_forestApp, CForest.ofList_append, CForest.ofList_toList', forestApp_assoc,
        CForest.ofList, forestApp, List.reverse_append] using this
    · simp only [CForest.leaves, List.mem_append] at hk
      exact CForest.rerootIn_forestApp_in k rest H PRE inner (t :: Q) (hk.resolve_left ht)

/-- **Re-rooting a spliced COPY child**: the state forest with a COPY child re-roots, up to one wrapped run, as the
forest with that child spliced. -/
theorem CForest.wrap_rerootIn_splice (k : ℕ) (inner rest : CForest) (hne : inner ≠ .nil) (H : CTree)
    (PRE : List CTree) (hk : k ∈ (forestApp inner rest).leaves) :
    CTree.Wrap ((forestApp inner rest).rerootIn k H PRE) ((CForest.cons (.copy inner) rest).rerootIn k H PRE) := by
  by_cases hin : k ∈ inner.leaves
  · rw [CForest.rerootIn, if_pos (show k ∈ (CTree.copy inner).leaves from hin)]
    simp only [CTree.rerootIn]
    simpa using CForest.rerootIn_forestApp_in k rest H PRE inner [] hin
  · rw [CForest.rerootIn, if_neg (show k ∉ (CTree.copy inner).leaves from hin),
      CForest.rerootIn_forestApp_out k rest H inner PRE hin]
    rw [CForest.leaves_forestApp, List.mem_append] at hk
    refine CForest.wrap_rerootIn' k rest (fun A => ?_) (hk.resolve_left hin)
    have := CForest.WrapF.here (forestApp A (CForest.ofList (H :: PRE.reverse))) inner .nil hne
    simpa [CForest.ofList_append, CForest.ofList_toList', forestApp_assoc, forestApp_nil_norm, CForest.ofList,
      forestApp, List.reverse_append] using this

/-! ## Re-rooting keeps `Merged` -/

mutual
/-- **Re-rooting keeps the structure** of a record tree against a state tree, at a leaf of it, with attached trees
of the same structure. -/
theorem CTree.Merged.rerootIn (k : ℕ) : ∀ {x T : CTree}, CTree.Merged x T → k ∈ x.leaves →
    ∀ {H H' : CTree}, CTree.Merged H H' → CTree.Merged (x.rerootIn k H) (T.rerootIn k H')
  | _, _, .leaf _, _, _, _, hH => hH
  | _, _, .decoder _ _, hk, _, _, _ => by simp [CTree.leaves] at hk
  | _, _, .strip ps c C hne hs hm, hk, H, H', hH => by
    simp only [CTree.rerootIn]
    rw [rerootIn_stackOn]
    refine CTree.Merged.rerootIn k hm hk ?_
    have := CTree.Merged.strip (revStack ps) H H' (revStack_ne hne) (sidesOK_revStack hs) hH
    rwa [stackWord_revStack, stackA_revStack, stackB_revStack] at this
  | _, _, .copy cs CS hF, hk, H, H', hH => by
    simp only [CTree.rerootIn]
    exact CForest.MergedF.rerootIn k hF hk hH .nil

theorem CForest.MergedF.rerootIn (k : ℕ) : ∀ {cs CS : CForest}, CForest.MergedF cs CS → k ∈ cs.leaves →
    ∀ {H H' : CTree} {pre PRE : List CTree}, CTree.Merged H H' →
      CForest.MergedF (CForest.ofList pre.reverse) (CForest.ofList PRE.reverse) →
      CTree.Merged (cs.rerootIn k H pre) (CS.rerootIn k H' PRE)
  | _, _, .nil, hk, _, _, _, _, _, _ => by simp [CForest.leaves] at hk
  | _, _, .cons t T ts TS hm hr, hk, H, H', pre, PRE, hH, hp => by
    have hl := CTree.Merged.leaves_eq hm
    simp only [CForest.rerootIn]
    by_cases ht : k ∈ t.leaves
    · rw [if_pos ht, if_pos (hl ▸ ht)]
      refine CTree.Merged.rerootIn k hm ht (.copy _ _ ?_)
      rw [CForest.ofList_append, CForest.ofList_append, CForest.ofList_toList', CForest.ofList_toList']
      exact CForest.MergedF.append hr (.cons _ _ _ _ hH hp)
    · rw [if_neg ht, if_neg (hl ▸ ht)]
      simp only [CForest.leaves, List.mem_append] at hk
      refine CForest.MergedF.rerootIn k hr (hk.resolve_left ht) hH ?_
      simp only [List.reverse_cons, CForest.ofList_append]
      exact CForest.MergedF.append hp (.cons _ _ _ _ hm .nil)
  | _, _, .splice cs inner rest hne hr, hk, H, H', pre, PRE, hH, hp => by
    have h₁ := CForest.MergedF.rerootIn k hr hk hH hp
    refine CTree.Merged.wrap h₁ (CForest.wrap_rerootIn_splice k inner rest hne H' PRE ?_)
    rw [← CForest.MergedF.leaves_eq hr]
    exact hk
end

/-- **Re-rooting a tree of a record keeps its structure against the state** (Theorem 14.10, clearing): the record
tree re-rooted at its corner leaf `k`, with `H` attached, has the structure of the state tree re-rooted at `k` with
`H'` attached, when the trees and the attached trees have it. -/
theorem RTree.merged_rerootIn (ws : WordProgram) (nm : Naming) (b k : ℕ) (t H : RTree) (T H' : CTree)
    (hkeys : ∀ κ ∈ t.keys, κ < b) (hk : k ∈ t.cornerNames) (h : CTree.Merged (t.toCTree ws nm) T)
    (hH : CTree.Merged (H.toCTree ws (rerootNaming nm b)) H') :
    CTree.Merged ((t.rerootIn b k H).toCTree ws (rerootNaming nm b)) (T.rerootIn k H') := by
  rw [RTree.toCTree_rerootIn ws nm b k t H hkeys hk]
  exact CTree.Merged.rerootIn k h (by rw [RTree.leaves_toCTree]; exact hk) hH

end SymPlGH.Paper.Section14Record
