module

public import SymPlGH.Paper.Section14RecordWiringNodesWrites
public import SymPlGH.Paper.Section14RecordWiringSeriesNormRec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassBelowFlip
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageWords

/-!
# The normal form of the trees writes every node for consecutive items (Lemma 14.39 (b))

A node is read fully from a bound `N` (`WFull`): a node below `N` stands for itself; a concatenation or a dual at or
after `N` reads what its children read; any other node at or after `N` stands for itself. The full reading of a node is
unique (`WFull.unique`).

Along the steps of the normal form an item of a reading is read, with the passage of the state, as the full reading of
its node, turned when its orientation says so (`NormItemExp`). Every entry of the readings during the normal form reads,
item by item, an entry of the readings at the start (`NormExpands`); a merging replaces two sides that stand together
by one side and an absorption three items by one readout leaf (Section 14, `How a diagram is stored`), whose nodes read
exactly the items they replace. Every run of the contour of the trees stands in an entry, and the near side of every
crossing in the contour (`NormCov`). So every concatenation and every dual that a merging or an absorption writes
reads, through its children, an interval of the reading of a face at the start, or the dual of one
(`normFold_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The full reading of a node -/

/-- **The full reading of a node from the bound `N`**: a node below `N` stands for itself; a concatenation or a dual
at or after `N` reads what its children read (one after the other; backwards and each turned); any other node at or
after `N` stands for itself. -/
inductive WFull (ws : WordProgram) (N : ℕ) : ℕ → List (ℕ × Bool) → Prop
  | old {q : ℕ} (hq : q < N) : WFull ws N q [(q, false)]
  | leaf {q : ℕ} (hq : N ≤ q) (hc : ∀ a b, ws.getD q .empty ≠ .cat a b) (hd : ∀ a, ws.getD q .empty ≠ .dual a) :
      WFull ws N q [(q, false)]
  | cat {q a b : ℕ} {La Lb : List (ℕ × Bool)} (hq : N ≤ q) (h : ws.getD q .empty = .cat a b) (ha : WFull ws N a La)
      (hb : WFull ws N b Lb) : WFull ws N q (La ++ Lb)
  | dual {q a : ℕ} {La : List (ℕ × Bool)} (hq : N ≤ q) (h : ws.getD q .empty = .dual a) (ha : WFull ws N a La) :
      WFull ws N q (wlpDualPairs La)

namespace WFull

variable {ws : WordProgram} {N : ℕ}

theorem toReads {q : ℕ} {L : List (ℕ × Bool)} (h : WFull ws N q L) : WReads ws N q L := by
  induction h with
  | old _ => exact .atom _
  | leaf _ _ _ => exact .atom _
  | cat hq h _ _ iha ihb => exact .cat hq h iha ihb
  | dual hq h _ iha => exact .dual hq h iha

/-- **The full reading of a node is unique.** -/
theorem unique {q : ℕ} {L : List (ℕ × Bool)} (h : WFull ws N q L) : ∀ {L'}, WFull ws N q L' → L = L' := by
  induction h with
  | old hq =>
    intro L' h'
    cases h' with
    | old _ => rfl
    | leaf hq' _ _ => omega
    | cat hq' _ _ _ => omega
    | dual hq' _ _ => omega
  | leaf hq hc hd =>
    intro L' h'
    cases h' with
    | old hq' => omega
    | leaf _ _ _ => rfl
    | cat _ h _ _ => exact absurd h (hc _ _)
    | dual _ h _ => exact absurd h (hd _)
  | cat hq h _ _ iha ihb =>
    intro L' h'
    cases h' with
    | old hq' => omega
    | leaf _ hc _ => exact absurd h (hc _ _)
    | cat _ h' ha' hb' =>
      rw [h] at h'
      cases h'
      rw [iha ha', ihb hb']
    | dual _ h' _ => rw [h] at h'; cases h'
  | dual hq h _ iha =>
    intro L' h'
    cases h' with
    | old hq' => omega
    | leaf _ _ hd => exact absurd h (hd _)
    | cat _ h' _ _ => rw [h] at h'; cases h'
    | dual _ h' ha' =>
      rw [h] at h'
      cases h'
      rw [iha ha']

end WFull

/-! ## Turning a list of nodes -/

/-- A list of nodes, turned (read backwards, each turned) when `b`. -/
def orientPairs (b : Bool) (l : List (ℕ × Bool)) : List (ℕ × Bool) := if b then wlpDualPairs l else l

theorem wlpDualPairs_append_rev (l m : List (ℕ × Bool)) :
    wlpDualPairs (l ++ m) = wlpDualPairs m ++ wlpDualPairs l := by
  simp [wlpDualPairs]

theorem orientPairs_not (b : Bool) (l : List (ℕ × Bool)) :
    orientPairs (!b) l = wlpDualPairs (orientPairs b l) := by
  cases b <;> simp [orientPairs, wlpDualPairs_invol]

theorem orientPairs_false (l : List (ℕ × Bool)) : orientPairs false l = l := rfl

theorem orientPairs_true (l : List (ℕ × Bool)) : orientPairs true l = wlpDualPairs l := rfl

/-! ## The target of a node: an interval of the reading of a face, or its dual -/

/-- **A list of nodes consecutive in a round**, at the readings `L₀` with the nodes of their items given by `pr`: an
interval of the reading of a face, or the dual of one. -/
def NormTgt (pr : RItem → ℕ × Bool) (L₀ : List (List ℕ × List (List RItem) × ℕ)) (L : List (ℕ × Bool)) : Prop :=
  ∃ f ∈ L₀, L <:+: (Record.faceReading f).map pr ∨ wlpDualPairs L <:+: (Record.faceReading f).map pr

namespace NormTgt

variable {pr : RItem → ℕ × Bool} {L₀ : List (List ℕ × List (List RItem) × ℕ)} {L M : List (ℕ × Bool)}

theorem of_infix (h : NormTgt pr L₀ M) (hL : L <:+: M) : NormTgt pr L₀ L := by
  obtain ⟨f, hf, h | h⟩ := h
  · exact ⟨f, hf, .inl (hL.trans h)⟩
  · exact ⟨f, hf, .inr ((wlpDualPairs_isInfix hL).trans h)⟩

theorem dual (h : NormTgt pr L₀ L) : NormTgt pr L₀ (wlpDualPairs L) := by
  obtain ⟨f, hf, h | h⟩ := h
  · exact ⟨f, hf, .inr (by rw [wlpDualPairs_invol]; exact h)⟩
  · exact ⟨f, hf, .inl h⟩

theorem of_dual (h : NormTgt pr L₀ (wlpDualPairs L)) : NormTgt pr L₀ L := by
  have := h.dual; rwa [wlpDualPairs_invol] at this

theorem orient (b : Bool) (h : NormTgt pr L₀ (orientPairs b L)) : NormTgt pr L₀ L := by
  cases b
  · exact h
  · exact h.of_dual

theorem of_orient (b : Bool) (h : NormTgt pr L₀ L) : NormTgt pr L₀ (orientPairs b L) := by
  cases b
  · exact h
  · exact h.dual

/-- An entry of a face, read by `pr`, is consecutive in a round. -/
theorem of_entry {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ L₀) {e : List RItem} (he : e ∈ f.2.1) :
    NormTgt pr L₀ (e.map pr) := by
  refine ⟨f, hf, .inl ?_⟩
  unfold Record.faceReading
  exact (List.infix_of_mem_flatten (List.mem_reverse.mpr he)).map pr

end NormTgt

/-! ## The nodes of a merging and of an absorption, read fully -/

theorem getD_of_append_prefix {ws W : WordProgram} {m : List (WordNode ℕ ℕ)} (h : ws ++ m <+: W) {i : ℕ}
    (hi : i < m.length) : W.getD (ws.length + i) .empty = m.getD i .empty := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-- **The nodes of a merging, read fully**: the merged node reads, in its passage, the string of the inner crossing
then that of the outer one; every node written reads an interval of these, or the dual of one. -/
theorem mergeNodes_full {W ws : WordProgram} {N p₁ p₂ : ℕ} {inv₁ inv₂ : Bool}
    (hpre : (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 <+: W) (hN : N ≤ ws.length) {L₁ L₂ : List (ℕ × Bool)}
    (h₁ : WFull W N p₁ L₁) (h₂ : WFull W N p₂ L₂) :
    (∃ LP, WFull W N (mergeNodes ws p₁ inv₁ p₂ inv₂).1 LP ∧
      orientPairs (mergeNodes ws p₁ inv₁ p₂ inv₂).2.1 LP = orientPairs inv₂ L₂ ++ orientPairs inv₁ L₁) ∧
    NodesFrom W N ws.length (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2.length
      (fun L => L <:+: orientPairs inv₂ L₂ ++ orientPairs inv₁ L₁ ∨
        wlpDualPairs L <:+: orientPairs inv₂ L₂ ++ orientPairs inv₁ L₁) := by
  cases inv₁ <;> cases inv₂
  · simp only [mergeNodes, mergeNode, ↓reduceIte] at hpre ⊢
    have g₀ : W.getD ws.length .empty = .cat p₂ p₁ := by
      simpa using getD_of_append_prefix hpre (i := 0) (by simp)
    refine ⟨⟨L₂ ++ L₁, .cat hN g₀ h₂ h₁, rfl⟩, fun q hq hq' _ => ?_⟩
    have : q = ws.length := by simp at hq'; omega
    subst this
    exact ⟨L₂ ++ L₁, .inl ⟨p₂, p₁, L₂, L₁, g₀, h₂.toReads, h₁.toReads, rfl⟩, .inl (List.infix_refl _)⟩
  · simp only [mergeNodes, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hpre ⊢
    have g₀ : W.getD ws.length .empty = .dual p₂ := by
      simpa using getD_of_append_prefix hpre (i := 0) (by simp)
    have g₁ : W.getD (ws.length + 1) .empty = .cat ws.length p₁ := by
      simpa using getD_of_append_prefix hpre (i := 1) (by simp)
    have hd : WFull W N ws.length (wlpDualPairs L₂) := .dual hN g₀ h₂
    refine ⟨⟨wlpDualPairs L₂ ++ L₁, .cat (by omega) g₁ hd h₁, rfl⟩, fun q hq hq' _ => ?_⟩
    have : q = ws.length ∨ q = ws.length + 1 := by simp at hq'; omega
    rcases this with rfl | rfl
    · exact ⟨wlpDualPairs L₂, .inr ⟨p₂, L₂, g₀, h₂.toReads, rfl⟩, .inl (List.prefix_append _ _).isInfix⟩
    · exact ⟨_, .inl ⟨ws.length, p₁, _, _, g₁, hd.toReads, h₁.toReads, rfl⟩, .inl (List.infix_refl _)⟩
  · simp only [mergeNodes, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hpre ⊢
    have g₀ : W.getD ws.length .empty = .dual p₁ := by
      simpa using getD_of_append_prefix hpre (i := 0) (by simp)
    have g₁ : W.getD (ws.length + 1) .empty = .cat p₂ ws.length := by
      simpa using getD_of_append_prefix hpre (i := 1) (by simp)
    have hd : WFull W N ws.length (wlpDualPairs L₁) := .dual hN g₀ h₁
    refine ⟨⟨L₂ ++ wlpDualPairs L₁, .cat (by omega) g₁ h₂ hd, rfl⟩, fun q hq hq' _ => ?_⟩
    have : q = ws.length ∨ q = ws.length + 1 := by simp at hq'; omega
    rcases this with rfl | rfl
    · exact ⟨wlpDualPairs L₁, .inr ⟨p₁, L₁, g₀, h₁.toReads, rfl⟩, .inl (List.suffix_append _ _).isInfix⟩
    · exact ⟨_, .inl ⟨p₂, ws.length, _, _, g₁, h₂.toReads, hd.toReads, rfl⟩, .inl (List.infix_refl _)⟩
  · simp only [mergeNodes, mergeNode, ↓reduceIte] at hpre ⊢
    have g₀ : W.getD ws.length .empty = .cat p₁ p₂ := by
      simpa using getD_of_append_prefix hpre (i := 0) (by simp)
    refine ⟨⟨L₁ ++ L₂, .cat hN g₀ h₁ h₂, by simp [orientPairs, wlpDualPairs_append_rev]⟩, fun q hq hq' _ => ?_⟩
    have : q = ws.length := by simp at hq'; omega
    subst this
    refine ⟨L₁ ++ L₂, .inl ⟨p₁, p₂, L₁, L₂, g₀, h₁.toReads, h₂.toReads, rfl⟩, .inr ?_⟩
    simp [orientPairs, wlpDualPairs_append_rev]

/-- **The nodes of an absorption, read fully**: the new readout leaf reads the near side of the crossing, the readout
and the far side; every node written reads an interval of these. -/
theorem absorbNodes_full {W ws : WordProgram} {N pc z : ℕ} {inv : Bool}
    (hpre : ws ++ absorbNodes ws pc z inv <+: W) (hN : N ≤ ws.length) {Lc Lz : List (ℕ × Bool)}
    (hc : WFull W N pc Lc) (hz : WFull W N z Lz) :
    WFull W N (ws.length + 2) (orientPairs (!inv) Lc ++ Lz ++ orientPairs inv Lc) ∧
    NodesFrom W N ws.length (ws.length + 3)
      (fun L => L <:+: orientPairs (!inv) Lc ++ Lz ++ orientPairs inv Lc ∨
        wlpDualPairs L <:+: orientPairs (!inv) Lc ++ Lz ++ orientPairs inv Lc) := by
  cases inv
  · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte] at hpre
    have g₀ : W.getD ws.length .empty = .dual pc := by
      simpa using getD_of_append_prefix hpre (i := 0) (by simp)
    have g₁ : W.getD (ws.length + 1) .empty = .cat ws.length z := by
      simpa using getD_of_append_prefix hpre (i := 1) (by simp)
    have g₂ : W.getD (ws.length + 2) .empty = .cat (ws.length + 1) pc := by
      simpa using getD_of_append_prefix hpre (i := 2) (by simp)
    have hd : WFull W N ws.length (wlpDualPairs Lc) := .dual hN g₀ hc
    have h₁ : WFull W N (ws.length + 1) (wlpDualPairs Lc ++ Lz) := .cat (by omega) g₁ hd hz
    have h₂ : WFull W N (ws.length + 2) (wlpDualPairs Lc ++ Lz ++ Lc) := .cat (by omega) g₂ h₁ hc
    refine ⟨h₂, fun q hq hq' _ => ?_⟩
    simp only [Bool.not_false, orientPairs_true, orientPairs_false]
    have : q = ws.length ∨ q = ws.length + 1 ∨ q = ws.length + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨_, .inr ⟨pc, Lc, g₀, hc.toReads, rfl⟩, .inl ⟨[], Lz ++ Lc, by simp⟩⟩
    · exact ⟨_, .inl ⟨ws.length, z, _, _, g₁, hd.toReads, hz.toReads, rfl⟩, .inl ⟨[], Lc, by simp⟩⟩
    · exact ⟨_, .inl ⟨ws.length + 1, pc, _, _, g₂, h₁.toReads, hc.toReads, rfl⟩, .inl (List.infix_refl _)⟩
  · simp only [absorbNodes, ↓reduceIte] at hpre
    have g₀ : W.getD ws.length .empty = .dual pc := by
      simpa using getD_of_append_prefix hpre (i := 0) (by simp)
    have g₁ : W.getD (ws.length + 1) .empty = .cat pc z := by
      simpa using getD_of_append_prefix hpre (i := 1) (by simp)
    have g₂ : W.getD (ws.length + 2) .empty = .cat (ws.length + 1) ws.length := by
      simpa using getD_of_append_prefix hpre (i := 2) (by simp)
    have hd : WFull W N ws.length (wlpDualPairs Lc) := .dual hN g₀ hc
    have h₁ : WFull W N (ws.length + 1) (Lc ++ Lz) := .cat (by omega) g₁ hc hz
    have h₂ : WFull W N (ws.length + 2) (Lc ++ Lz ++ wlpDualPairs Lc) := .cat (by omega) g₂ h₁ hd
    refine ⟨h₂, fun q hq hq' _ => ?_⟩
    simp only [Bool.not_true, orientPairs_true, orientPairs_false]
    have : q = ws.length ∨ q = ws.length + 1 ∨ q = ws.length + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨_, .inr ⟨pc, Lc, g₀, hc.toReads, rfl⟩, .inl ⟨Lc ++ Lz, [], by simp⟩⟩
    · exact ⟨_, .inl ⟨pc, z, _, _, g₁, hc.toReads, hz.toReads, rfl⟩, .inl ⟨[], wlpDualPairs Lc, by simp⟩⟩
    · exact ⟨_, .inl ⟨ws.length + 1, ws.length, _, _, g₂, h₁.toReads, hd.toReads, rfl⟩,
        .inl (List.infix_refl _)⟩

/-! ## Items read fully along the steps -/

/-- The passage of the crossing `k` in the state (`false` when there is none). -/
def NState.invAt (σ : NState) (k : ℕ) : Bool := ((σ.cross.map fun c => (c.1, c.2.2)).lookup k).getD false

/-- **The orientation of an item in the state**: the near side of a crossing reads its node turned against the
passage, the far side as the passage says, a readout leaf as it stands. -/
def NState.itemOrient (σ : NState) (it : RItem) : Bool :=
  match it.side with
  | some false => !σ.invAt it.key
  | some true => σ.invAt it.key
  | none => false

/-- **An item, read with the passage of the state**: its node and its orientation. -/
def NState.itemPair (σ : NState) (it : RItem) : ℕ × Bool := (it.node, σ.itemOrient it)

/-- **An item read fully**: the full reading of its node, turned as its orientation in the state says. -/
def NormItemExp (W : WordProgram) (N : ℕ) (σ : NState) (it : RItem) (X : List (ℕ × Bool)) : Prop :=
  ∃ Lp, WFull W N it.node Lp ∧ X = orientPairs (σ.itemOrient it) Lp

/-- **Every entry of the readings `L`, read fully item by item, is consecutive in a round of the readings `L₀`.** -/
def NormExpands (W : WordProgram) (N : ℕ) (σ : NState) (pr : RItem → ℕ × Bool)
    (L₀ L : List (List ℕ × List (List RItem) × ℕ)) : Prop :=
  ∀ f ∈ L, ∀ e ∈ f.2.1, ∃ xs, List.Forall₂ (NormItemExp W N σ) e xs ∧ NormTgt pr L₀ xs.flatten

/-- **The contour of the state is read in the entries**: every run of it with an item stands in an entry, and the
near side of every crossing of the state stands in the contour. -/
def NormCov (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) : Prop :=
  (∀ G ∈ contourRuns σ.cits, G ≠ [] → ∃ f ∈ L, ∃ e ∈ f.2.1, G <:+: e) ∧
    ∀ c ∈ σ.cross, (Sum.inl (⟨c.1, some false, c.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ σ.cits

theorem NormItemExp.unique {W : WordProgram} {N : ℕ} {σ : NState} {it : RItem} {X Y : List (ℕ × Bool)}
    (h : NormItemExp W N σ it X) (h' : NormItemExp W N σ it Y) : X = Y := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  rw [hL.unique hL']

theorem forall₂_infix_flatten {R : RItem → List (ℕ × Bool) → Prop} {g e : List RItem}
    {xs : List (List (ℕ × Bool))} (hg : g <:+: e) (h : List.Forall₂ R e xs) :
    ∃ ys, List.Forall₂ R g ys ∧ ys.flatten <:+: xs.flatten := by
  obtain ⟨a, b, rfl⟩ := hg
  obtain ⟨A, B, rfl, hAg, -⟩ := forall₂_split (a ++ g) b h
  obtain ⟨A₁, A₂, rfl, -, hg'⟩ := forall₂_split a g hAg
  exact ⟨A₂, hg', ⟨A₁.flatten, B.flatten, by simp [List.flatten_append]⟩⟩

theorem runs_prefix_mem_append : ∀ (A X : List (RItem ⊕ ℕ)) (g : List RItem) (gs : List (List RItem)),
    contourRuns X = g :: gs → ∃ pre, pre ++ g ∈ contourRuns (A ++ X)
  | [], X, g, gs, h => ⟨[], by rw [List.nil_append, List.nil_append, h]; exact List.mem_cons_self⟩
  | .inl a :: A, X, g, gs, h => by
    obtain ⟨pre, hpre⟩ := runs_prefix_mem_append A X g gs h
    obtain ⟨g', gs', e₁, e₂⟩ := runs_cons_inl (β := ℕ) a (A ++ X)
    rw [List.cons_append, e₂]
    rw [e₁] at hpre
    rcases List.mem_cons.mp hpre with e | e
    · exact ⟨a :: pre, by rw [List.cons_append, e]; exact List.mem_cons_self⟩
    · exact ⟨pre, List.mem_cons_of_mem _ e⟩
  | .inr c :: A, X, g, gs, h => by
    obtain ⟨pre, hpre⟩ := runs_prefix_mem_append A X g gs h
    exact ⟨pre, by rw [List.cons_append]; simp only [contourRuns]; exact List.mem_cons_of_mem _ hpre⟩

/-- **Items standing together in a contour stand together in one of its runs.** -/
theorem infix_run_of_infix {G : List RItem} {C : List (RItem ⊕ ℕ)} (h : G.map Sum.inl <:+: C) :
    ∃ H ∈ contourRuns C, G <:+: H := by
  obtain ⟨A, B, rfl⟩ := h
  obtain ⟨g, gs, -, h₂⟩ := runs_append_inl (β := ℕ) G B
  obtain ⟨pre, hpre⟩ := runs_prefix_mem_append A (G.map Sum.inl ++ B) (G ++ g) gs h₂
  refine ⟨pre ++ (G ++ g), by rw [List.append_assoc]; exact hpre, ⟨pre, g, by simp⟩⟩

section Group

variable {W : WordProgram} {N : ℕ} {σ : NState} {pr : RItem → ℕ × Bool}
  {L₀ L : List (List ℕ × List (List RItem) × ℕ)}

/-- **Items standing together in the contour are read, fully, as nodes consecutive in a round.** -/
theorem NormCov.group (hc : NormCov σ L) (he : NormExpands W N σ pr L₀ L) {G : List RItem}
    (hG : G.map Sum.inl <:+: σ.cits) (hne : G ≠ []) :
    ∃ ys, List.Forall₂ (NormItemExp W N σ) G ys ∧ NormTgt pr L₀ ys.flatten := by
  obtain ⟨H, hH, hGH⟩ := infix_run_of_infix hG
  have hHne : H ≠ [] := by
    rintro rfl; exact hne (List.eq_nil_of_infix_nil hGH)
  obtain ⟨f, hf, e, hee, hHe⟩ := hc.1 H hH hHne
  obtain ⟨xs, hxs, ht⟩ := he f hf e hee
  obtain ⟨ys, hys, hinf⟩ := forall₂_infix_flatten (hGH.trans hHe) hxs
  exact ⟨ys, hys, ht.of_infix hinf⟩

end Group

theorem NState.invAt_of_mem {σ : NState} (hnd : (σ.cross.map Prod.fst).Nodup) {k p : ℕ} {v : Bool}
    (h : (k, p, v) ∈ σ.cross) : σ.invAt k = v := by
  simp [NState.invAt, lookup_of_mem_cross hnd h]

theorem forall₂_exp_transfer {W : WordProgram} {N : ℕ} {σ σ' : NState} :
    ∀ (g : List RItem) (ys : List (List (ℕ × Bool))), (∀ it ∈ g, σ'.itemOrient it = σ.itemOrient it) →
      List.Forall₂ (NormItemExp W N σ) g ys → List.Forall₂ (NormItemExp W N σ') g ys
  | [], [], _, .nil => .nil
  | it :: g, _ :: ys, ho, .cons h hs => by
    obtain ⟨Lp, h₁, rfl⟩ := h
    exact .cons ⟨Lp, h₁, by rw [ho it List.mem_cons_self]⟩
      (forall₂_exp_transfer g ys (fun i hi => ho i (List.mem_cons_of_mem _ hi)) hs)

/-- **Entries cut into segments follow the step segment by segment.** -/
theorem normExp_flatten {W : WordProgram} {N : ℕ} {σ σ' : NState} (x : NormStep) :
    ∀ (segs : List (List RItem)), (∀ g ∈ segs, ∀ ys, List.Forall₂ (NormItemExp W N σ) g ys →
      ∃ ys', List.Forall₂ (NormItemExp W N σ') (x.applyItems g) ys' ∧ ys'.flatten = ys.flatten) →
    ∀ xs, List.Forall₂ (NormItemExp W N σ) segs.flatten xs →
      ∃ xs', List.Forall₂ (NormItemExp W N σ') (x.applyItems segs.flatten) xs' ∧ xs'.flatten = xs.flatten
  | [], _, xs, h => by
    cases h
    exact ⟨[], by cases x <;> exact .nil, rfl⟩
  | g :: segs, hs, xs, h => by
    rw [List.flatten_cons] at h
    obtain ⟨A, B, rfl, hA, hB⟩ := forall₂_split g segs.flatten h
    obtain ⟨ys', h₁, e₁⟩ := hs g List.mem_cons_self A hA
    obtain ⟨zs', h₂, e₂⟩ := normExp_flatten x segs (fun g' hg' => hs g' (List.mem_cons_of_mem _ hg')) B hB
    refine ⟨ys' ++ zs', ?_, by simp [List.flatten_append, e₁, e₂]⟩
    rw [List.flatten_cons, NormStep.applyItems_append]
    exact List.rel_append h₁ h₂

/-! ## The contour after a step -/

theorem applyItems_infix (x : NormStep) {G e : List RItem} (h : G <:+: e) : x.applyItems G <:+: x.applyItems e := by
  obtain ⟨a, b, rfl⟩ := h
  rw [NormStep.applyItems_append, NormStep.applyItems_append]
  exact ⟨_, _, rfl⟩

/-- **After a step, every run of the contour with an item still stands in an entry.** -/
theorem normCov_runs_step (x : NormStep) {C : List (RItem ⊕ ℕ)} {L : List (List ℕ × List (List RItem) × ℕ)}
    (h : ∀ G ∈ contourRuns C, G ≠ [] → ∃ f ∈ L, ∃ e ∈ f.2.1, G <:+: e) :
    ∀ G ∈ contourRuns (C.flatMap (liftSteps [x])), G ≠ [] → ∃ f ∈ stepFaces x L, ∃ e ∈ f.2.1, G <:+: e := by
  intro G hG hne
  rw [runs_step] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  have hne₀ : G₀ ≠ [] := by rintro rfl; exact hne (by cases x <;> rfl)
  obtain ⟨f, hf, e, he, hGe⟩ := h G₀ hG₀ hne₀
  exact ⟨_, List.mem_map_of_mem hf, _, List.mem_map_of_mem he, applyItems_infix x hGe⟩

/-! ## A merging step -/

section MergeStep

variable {σ : NState} {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}

theorem merge_invAt_key :
    ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).invAt key = (mergeNodes ws p₁ inv₁ p₂ inv₂).2.1 := by
  simp [NState.invAt, TStep.apply, List.lookup]

theorem merge_invAt_ne {k : ℕ} (h₀ : k ≠ key) (h₁ : k ≠ k₁) (h₂ : k ≠ k₂) :
    ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).invAt k = σ.invAt k := by
  simp only [NState.invAt, TStep.apply, List.map_cons, List.lookup]
  rw [show (k == key) = false by simpa using h₀]
  simp only
  rw [lookup_filter]
  intro c _ hc
  simp [hc, h₁, h₂]

theorem merge_applyItems_near {n₁ n₂ P : ℕ} (hne : k₁ ≠ k₂) :
    (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems [⟨k₁, some false, p₁⟩, ⟨k₂, some false, p₂⟩] =
      [⟨key, some false, P⟩] := by
  simp [NormStep.applyItems, hne, Ne.symm hne]

theorem merge_applyItems_far {n₁ n₂ P : ℕ} (hne : k₁ ≠ k₂) :
    (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems [⟨k₂, some true, p₂⟩, ⟨k₁, some true, p₁⟩] =
      [⟨key, some true, P⟩] := by
  simp [NormStep.applyItems, hne, Ne.symm hne]

end MergeStep

/-! ## An absorption step -/

section AbsorbStep

variable {σ : NState} {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}

theorem absorb_invAt_ne {k : ℕ} (h : k ≠ kc) :
    ((TStep.absorb key kc kr pc inv z d ws).apply σ).invAt k = σ.invAt k := by
  simp only [NState.invAt, TStep.apply]
  rw [lookup_filter]
  intro c _ hc
  simp [hc, h]

theorem absorb_applyItems {n m P : ℕ} (hne : kc ≠ kr) :
    (NormStep.absorb key kc kr n m P).applyItems [⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] =
      [⟨key, none, P⟩] := by
  simp [NormStep.applyItems, hne, Ne.symm hne]

end AbsorbStep

/-! ## One step of the normal form -/

section Steps

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {R : Record} {σ : NState}
  {L L₀ : List (List ℕ × List (List RItem) × ℕ)} {N : ℕ} {pr : RItem → ℕ × Bool}

/-- **A merging step**: the contour is still read in the entries, every entry is still read, fully, as nodes
consecutive in a round, and every node the merging writes reads, through its children, nodes consecutive in a
round. -/
theorem normStep_merge {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}
    {B : ℕ} (hI : Record.StepInvB Cat K R σ L B) (hp : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ)
    (hpre : (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 <+: R.program) (hN : N ≤ σ.ws.length) (hpc : PiecesOK σ.cits L)
    (hc : NormCov σ L) (he : NormExpands R.program N σ pr L₀ L) :
    NormCov ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ)
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) ∧
      NormExpands R.program N ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ) pr L₀
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) ∧
      NodesFrom R.program N σ.ws.length ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws.length
        (NormTgt pr L₀) := by
  obtain ⟨hws, hkey, hne, h₁, h₂, hC⟩ := hp
  subst hws hkey
  have hnd := hI.crossNd
  have o₁ : ∀ b, σ.itemOrient ⟨k₁, some b, p₁⟩ = (if b then inv₁ else !inv₁) := by
    intro b; cases b <;> simp [NState.itemOrient, σ.invAt_of_mem hnd h₁]
  have o₂ : ∀ b, σ.itemOrient ⟨k₂, some b, p₂⟩ = (if b then inv₂ else !inv₂) := by
    intro b; cases b <;> simp [NState.itemOrient, σ.invAt_of_mem hnd h₂]
  -- the near sides stand together in the contour
  have hmem : (Sum.inl ⟨k₁, some false, p₁⟩ : RItem ⊕ ℕ) ∈ σ.cits := hc.2 _ h₁
  have hgrp : List.map Sum.inl [(⟨k₁, some false, p₁⟩ : RItem), ⟨k₂, some false, p₂⟩] <:+: σ.cits := by
    obtain ⟨segs, hseg, hs⟩ := hC
    rw [hseg] at hmem ⊢
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp hmem
    rcases hs g hg with hfree | rfl | rfl
    · exact absurd (hfree _ hag) (by simp [MergeTouch])
    · simpa using List.infix_of_mem_flatten hg
    · simp at hag
  obtain ⟨ys, hys, hT⟩ := hc.group he hgrp (by simp)
  obtain ⟨X₁, X₂, rfl, ⟨Lp₁, hL₁, rfl⟩, ⟨Lp₂, hL₂, rfl⟩⟩ : ∃ X₁ X₂, ys = [X₁, X₂] ∧
      NormItemExp R.program N σ ⟨k₁, some false, p₁⟩ X₁ ∧ NormItemExp R.program N σ ⟨k₂, some false, p₂⟩ X₂ := by
    cases hys with
    | cons h₁' hys' => cases hys' with
      | cons h₂' hnil => cases hnil; exact ⟨_, _, rfl, h₁', h₂'⟩
  have hT' : NormTgt pr L₀ (orientPairs inv₂ Lp₂ ++ orientPairs inv₁ Lp₁) := by
    apply NormTgt.of_dual
    rw [wlpDualPairs_append_rev, ← orientPairs_not, ← orientPairs_not]
    simpa [o₁, o₂] using hT
  refine ⟨⟨normCov_runs_step _ hc.1, fun c hc' => ?_⟩, fun f' hf' e' he' => ?_, ?_⟩
  · -- the near side of every crossing after the step stands in the contour
    simp only [TStep.apply, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hc'
    refine List.mem_flatMap.mpr ?_
    rcases hc' with rfl | ⟨hcm, hc₁, hc₂⟩
    · exact ⟨_, hmem, by simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step]⟩
    · exact ⟨_, hc.2 c hcm, by simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step, hc₁, hc₂]⟩
  · -- every entry after the step is read fully
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨e, hee, rfl⟩ := List.mem_map.mp he'
    obtain ⟨xs, hxs, ht⟩ := he f hf e hee
    obtain ⟨segs, hseg, hsegs⟩ := mergeSegs_of_pieces hC hpc f hf e hee
    subst hseg
    suffices hS : ∀ g ∈ segs, ∀ ys, List.Forall₂ (NormItemExp R.program N σ) g ys →
        ∃ ys', List.Forall₂ (NormItemExp R.program N ((TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).apply σ))
          ((TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).step.applyItems g) ys' ∧ ys'.flatten = ys.flatten by
      obtain ⟨xs', hxs', heq⟩ := normExp_flatten _ segs hS xs hxs
      exact ⟨xs', hxs', heq ▸ ht⟩
    intro g hg ys hys
    rcases hsegs g hg with hfree | rfl | rfl
    · refine ⟨ys, ?_, rfl⟩
      rw [NormStep.applyItems_free _ g (fun it hit => by simpa [TStep.step, NormStep.Touches, MergeTouch] using hfree it hit)]
      refine forall₂_exp_transfer g ys (fun it hit => ?_) hys
      obtain ⟨k, sd, p⟩ := it
      have hk := hfree _ hit
      have hlt : k < σ.b := hI.itemsLt f hf _ hee _ (List.mem_flatten.mpr ⟨g, hg, hit⟩)
      rcases sd with _ | b
      · rfl
      · have hk₁ : k ≠ k₁ := fun e => hk ⟨.inl e, rfl⟩
        have hk₂ : k ≠ k₂ := fun e => hk ⟨.inr e, rfl⟩
        cases b <;> simp [NState.itemOrient, merge_invAt_ne (Nat.ne_of_lt hlt) hk₁ hk₂]
    · obtain ⟨Y₁, Y₂, rfl, ⟨M₁, hM₁, rfl⟩, ⟨M₂, hM₂, rfl⟩⟩ : ∃ Y₁ Y₂, ys = [Y₁, Y₂] ∧
          NormItemExp R.program N σ ⟨k₁, some false, p₁⟩ Y₁ ∧
          NormItemExp R.program N σ ⟨k₂, some false, p₂⟩ Y₂ := by
        cases hys with
        | cons h₁' hys' => cases hys' with
          | cons h₂' hnil => cases hnil; exact ⟨_, _, rfl, h₁', h₂'⟩
      obtain ⟨⟨LP, hLP, hLPe⟩, -⟩ := mergeNodes_full hpre hN hM₁ hM₂
      refine ⟨[orientPairs (!(mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.1) LP], ?_, ?_⟩
      · simp only [TStep.step]
        rw [merge_applyItems_near hne]
        exact .cons ⟨LP, hLP, by simp [NState.itemOrient, merge_invAt_key]⟩ .nil
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [orientPairs_not, hLPe, wlpDualPairs_append_rev, ← orientPairs_not, ← orientPairs_not, o₁, o₂]
        simp
    · obtain ⟨Y₂, Y₁, rfl, ⟨M₂, hM₂, rfl⟩, ⟨M₁, hM₁, rfl⟩⟩ : ∃ Y₂ Y₁, ys = [Y₂, Y₁] ∧
          NormItemExp R.program N σ ⟨k₂, some true, p₂⟩ Y₂ ∧
          NormItemExp R.program N σ ⟨k₁, some true, p₁⟩ Y₁ := by
        cases hys with
        | cons h₁' hys' => cases hys' with
          | cons h₂' hnil => cases hnil; exact ⟨_, _, rfl, h₁', h₂'⟩
      obtain ⟨⟨LP, hLP, hLPe⟩, -⟩ := mergeNodes_full hpre hN hM₁ hM₂
      refine ⟨[orientPairs (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.1 LP], ?_, ?_⟩
      · simp only [TStep.step]
        rw [merge_applyItems_far hne]
        exact .cons ⟨LP, hLP, by simp [NState.itemOrient, merge_invAt_key]⟩ .nil
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hLPe, o₁, o₂]
        simp
  · -- the nodes written
    obtain ⟨-, hnodes⟩ := mergeNodes_full hpre hN hL₁ hL₂
    refine hnodes.mono fun L hL => ?_
    rcases hL with h | h
    · exact hT'.of_infix h
    · exact (hT'.of_infix h).of_dual

/-- **An absorption step**: the contour is still read in the entries, every entry is still read, fully, as nodes
consecutive in a round, and every node the absorption writes reads, through its children, nodes consecutive in a
round. -/
theorem normStep_absorb {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}
    {B : ℕ} (hI : Record.StepInvB Cat K R σ L B) (hp : (TStep.absorb key kc kr pc inv z d ws).Pre σ)
    (hpre : ws ++ absorbNodes ws pc z inv <+: R.program) (hN : N ≤ σ.ws.length) (hpc : PiecesOK σ.cits L)
    (hc : NormCov σ L) (he : NormExpands R.program N σ pr L₀ L) :
    NormCov ((TStep.absorb key kc kr pc inv z d ws).apply σ)
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) ∧
      NormExpands R.program N ((TStep.absorb key kc kr pc inv z d ws).apply σ) pr L₀
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) ∧
      NodesFrom R.program N σ.ws.length ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws.length
        (NormTgt pr L₀) := by
  obtain ⟨hws, hkey, hc₁, hr₁, hC⟩ := hp
  subst hws hkey
  have hnd := hI.crossNd
  have hne : kc ≠ kr := hI.crossRead hc₁ hr₁
  have oc : ∀ b, σ.itemOrient ⟨kc, some b, pc⟩ = (if b then inv else !inv) := by
    intro b; cases b <;> simp [NState.itemOrient, σ.invAt_of_mem hnd hc₁]
  have hmem : (Sum.inl ⟨kc, some false, pc⟩ : RItem ⊕ ℕ) ∈ σ.cits := hc.2 _ hc₁
  have hgrp : List.map Sum.inl [(⟨kc, some false, pc⟩ : RItem), ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] <:+:
      σ.cits := by
    obtain ⟨segs, hseg, hs⟩ := hC
    rw [hseg] at hmem ⊢
    obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp hmem
    rcases hs g hg with hfree | rfl
    · exact absurd (hfree _ hag) (by simp [AbsorbTouch])
    · simpa using List.infix_of_mem_flatten hg
  have grp : ∀ ys, List.Forall₂ (NormItemExp R.program N σ)
      [(⟨kc, some false, pc⟩ : RItem), ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] ys →
      ∃ Lc Lz, WFull R.program N pc Lc ∧ WFull R.program N z Lz ∧
        ys.flatten = orientPairs (!inv) Lc ++ Lz ++ orientPairs inv Lc := by
    intro ys hys
    cases hys with
    | cons h₁' hys' => cases hys' with
      | cons h₂' hys'' => cases hys'' with
        | cons h₃' hnil =>
          cases hnil
          obtain ⟨Lc, hLc, e₁⟩ := h₁'
          obtain ⟨Lz, hLz, e₂⟩ := h₂'
          obtain ⟨Lc', hLc', e₃⟩ := h₃'
          have hcc : Lc = Lc' := hLc.unique hLc'
          refine ⟨Lc, Lz, hLc, hLz, ?_⟩
          subst e₁ e₂ e₃ hcc
          rw [oc, oc]
          simp [NState.itemOrient, orientPairs_false]
  obtain ⟨ys, hys, hT⟩ := hc.group he hgrp (by simp)
  obtain ⟨Lc, Lz, hLc, hLz, hys'⟩ := grp ys hys
  rw [hys'] at hT
  refine ⟨⟨normCov_runs_step _ hc.1, fun c hc' => ?_⟩, fun f' hf' e' he' => ?_, ?_⟩
  · simp only [TStep.apply, List.mem_filter, decide_eq_true_eq] at hc'
    obtain ⟨hcm, hck⟩ := hc'
    exact List.mem_flatMap.mpr ⟨_, hc.2 c hcm, by simp [liftSteps, NormStep.applyAll, NormStep.applyItems, TStep.step, hck]⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨e, hee, rfl⟩ := List.mem_map.mp he'
    obtain ⟨xs, hxs, ht⟩ := he f hf e hee
    obtain ⟨segs, hseg, hsegs⟩ := absorbSegs_of_pieces hC hpc f hf e hee
    subst hseg
    suffices hS : ∀ g ∈ segs, ∀ ys, List.Forall₂ (NormItemExp R.program N σ) g ys →
        ∃ ys', List.Forall₂ (NormItemExp R.program N ((TStep.absorb σ.b kc kr pc inv z d σ.ws).apply σ))
          ((TStep.absorb σ.b kc kr pc inv z d σ.ws).step.applyItems g) ys' ∧ ys'.flatten = ys.flatten by
      obtain ⟨xs', hxs', heq⟩ := normExp_flatten _ segs hS xs hxs
      exact ⟨xs', hxs', heq ▸ ht⟩
    intro g hg ys hys
    rcases hsegs g hg with hfree | rfl
    · refine ⟨ys, ?_, rfl⟩
      rw [NormStep.applyItems_free _ g (fun it hit => by simpa [TStep.step, NormStep.Touches, AbsorbTouch] using hfree it hit)]
      refine forall₂_exp_transfer g ys (fun it hit => ?_) hys
      obtain ⟨k, sd, p⟩ := it
      have hk := hfree _ hit
      rcases sd with _ | b
      · rfl
      · have hkc : k ≠ kc := fun e => hk (.inl ⟨e, rfl⟩)
        cases b <;> simp [NState.itemOrient, absorb_invAt_ne hkc]
    · obtain ⟨Mc, Mz, hMc, hMz, hfl⟩ := grp ys hys
      refine ⟨[orientPairs (!inv) Mc ++ Mz ++ orientPairs inv Mc], ?_, by simp [hfl]⟩
      simp only [TStep.step]
      rw [absorb_applyItems hne]
      exact .cons ⟨_, (absorbNodes_full hpre hN hMc hMz).1, by simp [NState.itemOrient, orientPairs_false]⟩ .nil
  · have hlen : ((TStep.absorb σ.b kc kr pc inv z d σ.ws).apply σ).ws.length = σ.ws.length + 3 := by
      simp [TStep.apply, absorbNodes_length]
    rw [hlen]
    refine (absorbNodes_full hpre hN hLc hLz).2.mono fun L hL => ?_
    rcases hL with h | h
    · exact hT.of_infix h
    · exact (hT.of_infix h).of_dual

end Steps

/-! ## Along the steps -/

section Fold

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **Along a run of steps of the normal form every node written is written for consecutive items** (Lemma 14.39
(b)): from a state whose contour is read in the entries `L` and whose entries are read, fully, as nodes consecutive
in a round of the readings `L₀` (items read by `pr`), every concatenation and every dual written along the run reads,
through its children, nodes consecutive in a round of `L₀`. -/
theorem normFold_nodes {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
    (pr : RItem → ℕ × Bool) (L₀ : List (List ℕ × List (List RItem) × ℕ)) :
    ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → R.program = σe.ws → Record.StepInv Cat K R σ L → r.program.length ≤ σ.ws.length →
    PiecesOK σ.cits L → NormCov σ L → NormExpands R.program r.program.length σ pr L₀ L →
    NodesFrom R.program r.program.length r.program.length σ.ws.length (NormTgt pr L₀) →
    NodesFrom R.program r.program.length r.program.length σe.ws.length (NormTgt pr L₀)
  | [], σ, _, _, h, _, _, _, _, _, _, hD => by rw [← h.2.2.2.1]; exact hD
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hI, hle, hpc, hc, he, hD => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m, by rw [hRe, hm]⟩
    have hpreW : (x.apply σ).ws <+: R.program := by
      obtain ⟨more, e⟩ := hpre; exact ⟨more, e.symm⟩
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      obtain ⟨hI', hle'⟩ := stepInv_merge E hF hRB hI hp hpre hle
      obtain ⟨hc', he', hD'⟩ := normStep_merge hI hp hpreW hle hpc hc he
      exact normFold_nodes E hF hRB pr L₀ tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc) hc' he' (hD.append hD')
    | absorb key kc kr pc inv z d ws =>
      obtain ⟨hI', hle'⟩ := stepInv_absorb E hF hRB hI hp hpre hle
      obtain ⟨hc', he', hD'⟩ := normStep_absorb hI hp hpreW hle hpc hc he
      exact normFold_nodes E hF hRB pr L₀ tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc) hc' he' (hD.append hD')

end Fold

section FoldB

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **Along a run of steps of the normal form every node written is written for consecutive items**, the steps
keeping what they keep below a bound `B` (as in `oldOccs_foldB`); the full readings from the bound `N`. -/
theorem normFoldB_nodes {R : Record} {lo B N lo' : ℕ} (pr : RItem → ℕ × Bool)
    (L₀ : List (List ℕ × List (List RItem) × ℕ)) :
    ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → (∃ more, R.program = σe.ws ++ more) → σe.ws.length ≤ B →
    Record.AbsentAbove (Cat := Cat) (K := K) R L lo B → Record.StepInvB Cat K R σ L B → lo ≤ σ.ws.length →
    N ≤ σ.ws.length → PiecesOK σ.cits L → NormCov σ L → NormExpands R.program N σ pr L₀ L →
    NodesFrom R.program N lo' σ.ws.length (NormTgt pr L₀) →
    NodesFrom R.program N lo' σe.ws.length (NormTgt pr L₀)
  | [], σ, _, _, h, _, _, _, _, _, _, _, _, _, hD => by rw [← h.2.2.2.1]; exact hD
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hBe, hab, hI, hle, hN, hpc, hc, he, hD => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    obtain ⟨m', hm'⟩ := hRe
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩
    have hpreW : (x.apply σ).ws <+: R.program := by
      obtain ⟨more, e⟩ := hpre; exact ⟨more, e.symm⟩
    obtain ⟨m₁, hm₁⟩ := NRun.ws_prefix (tr := [x]) (σ := σ) (σ' := x.apply σ) ⟨hp, NState.Eqv.refl _⟩
    have hN' : N ≤ (x.apply σ).ws.length := by rw [hm₁, List.length_append]; omega
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      obtain ⟨hI', hle'⟩ := stepInvB_merge hab hI hp hpre hle
      obtain ⟨hc', he', hD'⟩ := normStep_merge hI hp hpreW hN hpc hc he
      exact normFoldB_nodes pr L₀ tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' hN' (piecesOK_step _ hpc) hc' he'
        (hD.append hD')
    | absorb key kc kr pc inv z d ws =>
      obtain ⟨hI', hle'⟩ := stepInvB_absorb hab hI hp hpre hle
      obtain ⟨hc', he', hD'⟩ := normStep_absorb hI hp hpreW hN hpc hc he
      exact normFoldB_nodes pr L₀ tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' hN' (piecesOK_step _ hpc) hc' he'
        (hD.append hD')

end FoldB

/-! ## At the start -/

theorem RTree.crossInvs_eq_crossingsKI (t : RTree) : t.crossInvs = t.crossingsKI := by
  rw [RTree.passCrossInvs_crossT, RTree.crossT_ki]

/-- **The items of a record read with the passages of a state with the same crossings** are read as the record reads
them. -/
theorem Record.wlpItemPair_eq_itemPair {s : Record} {σ : NState}
    (h : Record.crossingInvs s = σ.cross.map fun c => (c.1, c.2.2)) : s.wlpItemPair = σ.itemPair := by
  have hinv : ∀ k, (s.rtrees.map (RTree.invOf k)).reduceOption.headD false = σ.invAt k := by
    intro k
    have e : RTree.crossInvs = RTree.crossingsKI := funext RTree.crossInvs_eq_crossingsKI
    rw [reduceOption_invOf, NState.invAt, ← h, Record.crossingInvs, Record.rtrees_eq_trees, e]
  funext it
  rcases it with ⟨k, sd, p⟩
  have hinv' : ∀ k, (s.rtrees.map (RTree.invOf k)).reduceOption.head?.getD false = σ.invAt k := fun k => by
    rw [← hinv k, List.headD_eq_head?_getD]
  rcases sd with _ | _ | _ <;> simp [Record.wlpItemPair, NState.itemPair, NState.itemOrient, hinv']

/-- **The record of a state reads its items with the passages of the state.** -/
theorem Record.withState_wlpItemPair (R : Record) (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) :
    (R.withState σ L).wlpItemPair = σ.itemPair :=
  Record.wlpItemPair_eq_itemPair (Record.withState_invs R σ L)

theorem orientPairs_single (b : Bool) (p : ℕ) : orientPairs b [(p, false)] = [(p, b)] := by
  cases b <;> simp [orientPairs, wlpDualPairs]

/-- **At the start every entry is read, fully, as itself**, its items standing for their nodes below `N`. -/
theorem normExpands_start {W : WordProgram} {N : ℕ} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}
    (hnode : ∀ f ∈ L, ∀ e ∈ f.2.1, ∀ it ∈ e, it.node < N) : NormExpands W N σ σ.itemPair L L := by
  intro f hf e he
  refine ⟨e.map fun it => [σ.itemPair it], ?_, ?_⟩
  · rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun it hit => ⟨[(it.node, false)], .old (hnode f hf e he it hit), ?_⟩
    rw [orientPairs_single]; rfl
  · have : ∀ l : List RItem, (l.map fun it => [σ.itemPair it]).flatten = l.map σ.itemPair := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [this e]
    exact NormTgt.of_entry hf he

/-! ## Every run of the contour of the trees of a record stands in an entry -/

theorem eq_map_inl_of_all' {α β : Type} {l : List (α ⊕ β)} (h : ∀ y ∈ l, ∃ a, y = Sum.inl a) :
    l = (l.filterMap Sum.getLeft?).map Sum.inl := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨a, rfl⟩ := h y List.mem_cons_self
    simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
    exact congrArg _ (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- **The runs of an alternating list of corners**: every run is the items of a white corner. -/
theorem runs_altDarts {Dt α β : Type} {bl : Dt → Bool} {ci : Dt → List (α ⊕ β)}
    (hw : ∀ d, bl d = false → ∀ x ∈ ci d, ∃ a, x = Sum.inl a) (hb : ∀ d, bl d = true → ∃ c, ci d = [Sum.inr c]) :
    ∀ ds : List Dt, AltDarts bl ds → ∀ H ∈ contourRuns (ds.map ci).flatten, ∃ w ∈ ds, bl w = false ∧
      ci w = H.map Sum.inl
  | [], h, _, _ => h.elim
  | [w], h, H, hH => by
    simp only [AltDarts] at h
    have e := eq_map_inl_of_all' (hw w h)
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at hH
    rw [e, runs_map_inl] at hH
    rw [List.mem_singleton] at hH
    subst hH
    exact ⟨w, List.mem_singleton_self _, h, e⟩
  | w :: b :: rest, h, H, hH => by
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain ⟨c, hc⟩ := hb b h₂
    have e := eq_map_inl_of_all' (hw w h₁)
    simp only [List.map_cons, List.flatten_cons, hc] at hH
    rw [e, List.singleton_append] at hH
    obtain ⟨g, gs, h₄, h₅⟩ := runs_append_inl (ci w |>.filterMap Sum.getLeft?)
      (Sum.inr c :: (rest.map ci).flatten)
    rw [h₅] at hH
    simp only [contourRuns, List.cons.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    rcases List.mem_cons.mp hH with rfl | hH
    · exact ⟨w, List.mem_cons_self, h₁, by rw [List.append_nil]; exact e⟩
    · obtain ⟨w', hw', h'⟩ := runs_altDarts hw hb rest h₃ H hH
      exact ⟨w', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw'), h'⟩

section Cover

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **Every dart on a white face is a dart of a face of the record.** -/
theorem white_face_match (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {x : Dt}
    (hx : st.C.faceColour x = false) :
    ∃ f ∈ r.faces, ∃ (ds : List Dt) (R : List ℕ → ℂ) (reading : List (ℕ ⊕ ℕ)),
      FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R reading ∧ (∀ w ∈ ds, st.C.faceColour w = false) ∧
        x ∈ ds := by
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp, hom⟩, ws, hperm, hws⟩ := hd.2.1.2.2.2.2.2.2.2
  have cover := hu.records.face_cover x
  simp only [List.flatten_append, List.mem_append] at cover
  rcases cover with (h | h) | h
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    have := (hu.records.blackCycle L hL).2 x hxL
    rw [hx] at this; cases this
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hL
    obtain ⟨f, hf, hm⟩ := forall₂_mem_right_norm hws w (hperm.mem_iff.mpr hw)
    exact ⟨f, by rw [hfaces]; exact List.mem_cons_of_mem _ hf, w.ds, _, _, hm,
      uinv_face_white hu (List.mem_append_left _ (List.mem_map_of_mem hw)), hxL⟩
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp h
    rw [hp] at hL
    simp only [facePieces, List.mem_singleton] at hL
    subst hL
    exact ⟨outer, by rw [hfaces]; exact List.mem_cons_self, L, _, _, hom,
      uinv_face_white hu (by rw [hp]; simp [facePieces]), hxL⟩

/-- **The entry of a dart of a face**: the items of the stretch of its edge, then items whose legs are the white
corner across from the dart before it. -/
theorem faceEntry_at (hd : DenotesE Kt K r nm e st) (hs : StageInv K letters r)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {ds : List Dt} {R : List ℕ → ℂ}
    {reading : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R reading)
    {k : ℕ} (hk : k < (dartsOf e f.1).length) :
    ∃ its ∈ f.2.1, ∃ rest, its = r.stretchItems (e (st.S.right ((dartsOf e f.1)[k]))).val ++ rest ∧
      st.seg (st.S.right (((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))[k]'(by simpa using hk))) =
        (readingLegs r.program nm rest).map Sum.inl := by
  obtain ⟨hF, -⟩ := hm
  set D := dartsOf e f.1 with hD
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hs.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : D.length = f.1.length := by rw [← hval, List.length_map]
  have hlen : f.2.1.length = f.1.length := hs.facesNodup.2.2 f hf
  have hk' : k < f.2.1.length := by omega
  have hzip : k < (D.zip (D.rotate (D.length - 1))).length := by simp; omega
  have hent := (List.forall₂_iff_get.mp hF).2 k hzip hk'
  simp only [List.get_eq_getElem, List.getElem_zip] at hent
  set w := D[k]
  set w' := (D.rotate (D.length - 1))[k]'(by simp; omega)
  have hew : (e w).val = f.1[k] := by
    have := congrArg (·[k]?) hval
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have hstart := hs.entriesStart f hf (f.1[k], f.2.1[k]) (by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp; omega, by simp⟩)
  obtain ⟨rest, hrest⟩ := hstart
  simp only at hrest
  have hR := hd.2.1.2.1 w
  have hSI : r.stretchItems (r.graph.right.getD (f.1[k]) 0) = r.stretchItems (e (st.S.right w)).val := by
    rw [hR, hew]
  rw [hSI] at hrest
  have hlegsF := fringe_legs hd hs (st.S.right w)
  have hsegeq : st.seg (st.S.right w') = (readingLegs r.program nm rest).map Sum.inl := by
    have h' := hent
    simp only [Deco.entry, OState.frame, OState.deco, Deco.fringeLegs] at h'
    rw [hlegsF, ← hrest, readingLegs_append, List.map_append] at h'
    exact List.append_cancel_left h'
  exact ⟨f.2.1[k], List.getElem_mem _, rest, hrest.symm, hsegeq⟩

/-- **Every run of the contour of a tree of the record with an item stands in an entry of a reading.** -/
theorem runs_in_entries (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) :
    ∀ t ∈ r.trees, ∀ G ∈ contourRuns t.citems, G ≠ [] → ∃ f ∈ r.faces, ∃ its ∈ f.2.1, G <:+: its := by
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  intro t ht G hG hne
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨vr, hvr, rfl⟩ | ⟨s, hs', g, hg, rfl⟩
  · -- a run of the tree of a vertex: the items of a white corner
    obtain ⟨v, hv, -, hmatch⟩ := vertex_match hd vr hvr
    have hvt : vr.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hvr)
    have hitems := hu.items v hv
    rw [hmatch.1.1, RTree.items_toCTree _ _ _ (hs.fit _ hvt)] at hitems
    have hrun : G.flatMap (RItem.legs r.program nm) ∈ contourRuns ((v.ds.map st.cornerItems).flatten) := by
      rw [← hitems, runs_flatMap (cexp r.program nm) (RItem.legs r.program nm) id (fun _ => rfl) (fun _ => rfl)]
      exact List.mem_map_of_mem hG
    obtain ⟨w, -, hwb, hwc⟩ := runs_altDarts (bl := st.black) (ci := st.cornerItems)
      (fun d hd' x hx => by
        simp only [OState.cornerItems, hd', Bool.false_eq_true, ↓reduceIte] at hx
        obtain ⟨n, rfl⟩ := hu.seg_legs d hd' x hx
        exact ⟨n, rfl⟩)
      (fun d hd' => ⟨st.cname d, by simp [OState.cornerItems, hd']⟩) v.ds (uinv_altDarts hu hv) _ hrun
    have hseg : st.seg w = (G.flatMap (RItem.legs r.program nm)).map Sum.inl := by
      rw [← hwc]; simp [OState.cornerItems, hwb]
    -- the dart across the corner lies on a white face
    have hcol : st.C.faceColour (st.S.right w) = false := by
      rw [← OState.black_right, hinv]; exact hwb
    obtain ⟨f, hf, ds, R, reading, hm, -, hx⟩ := white_face_match hd hu hcol
    have hxD : st.S.right w ∈ (dartsOf e f.1).rotate ((dartsOf e f.1).length - 1) := by
      obtain ⟨j, -, hds, -⟩ := hm.2
      rw [List.mem_rotate]; rw [hds, List.mem_rotate] at hx; exact hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxD
    obtain ⟨its, hits, rest, rfl, hsegeq⟩ := faceEntry_at hd hs hf hm (k := k) (by simpa using hk)
    simp only [hkx, hinv, hseg] at hsegeq
    have hl : readingLegs r.program nm rest = G.flatMap (RItem.legs r.program nm) :=
      (List.map_injective_iff.mpr Sum.inl_injective hsegeq).symm
    obtain ⟨hnd, hne'⟩ := items_legs_nodup hd hu hs
    have hrestG : rest = G := items_eq_of_legs hnd hne' rest G
      (fun x hx => hs.itemsOfTrees x (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr
        ⟨_, hits, List.mem_append_right _ hx⟩⟩))
      (fun x hx => by
        have := mem_of_mem_runs hG hx
        refine List.mem_flatMap.mpr ⟨vr.2, hvt, ?_⟩
        rw [RTree.ritems_eq]
        exact List.mem_filterMap.mpr ⟨_, this, rfl⟩) hl
    subst hrestG
    exact ⟨f, hf, _, hits, (List.suffix_append _ _).isInfix⟩
  · -- a run of a hanging tree: its items, in the stretch of its edge
    obtain ⟨d, hde, hF⟩ := stretch_match hd hs s hs'
    obtain ⟨fr, hfr, -, hmf⟩ := forall₂_mem_right_norm hF g hg
    have hdb := black_of_stretch hd hu hs hs' hde
    obtain ⟨-, -, -, hci⟩ := hang_facts hu hng hs hdb hfr (mem_rtrees_of_stretch hs' hg) hmf
    rw [hci, runs_map_inl, List.mem_singleton] at hG
    subst hG
    have hcold : st.C.faceColour d = true := by
      rw [hd.2.1.2.2.2.1 d, hde]; exact hs.stretchesShaded s hs'
    have hcol : st.C.faceColour (st.S.right d) = false := by
      rw [st.C.colourAcrossEdge, hcold]; rfl
    obtain ⟨f, hf, ds, R, reading, hm, -, hx⟩ := white_face_match hd hu hcol
    have hxD : st.S.right d ∈ dartsOf e f.1 := by
      obtain ⟨j, -, hds, -⟩ := hm.2
      rw [hds, List.mem_rotate] at hx; exact hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxD
    obtain ⟨its, hits, rest, rfl, -⟩ := faceEntry_at hd hs hf hm hk
    rw [hkx, hinv, hde] at *
    refine ⟨f, hf, _, hits, ?_⟩
    have hst : r.stretchItems s.1 = s.2.flatMap fun g => g.2.ritems := by
      unfold Record.stretchItems
      rw [lookup_of_mem_nodup_norm hs.stretchesKeyed.1 hs', Option.getD_some]
    rw [hst]
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hg
    rw [hAB, List.flatMap_append, List.flatMap_cons]
    exact ⟨A.flatMap (fun g => g.2.ritems), B.flatMap (fun g => g.2.ritems) ++ rest, by simp⟩

end Cover

/-! ## The normal form of the trees of a record -/

mutual
theorem RTree.near_mem_citems : ∀ t : RTree, ∀ c ∈ t.crossT,
    (Sum.inl (⟨c.1, some false, c.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ t.citems
  | .equality cs, c, hc => RForest.near_mem_citems cs c hc
  | .crossing key p inv t, c, hc => by
    simp only [RTree.crossT, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [RTree.citems]
    · simp only [RTree.citems, List.mem_cons, List.mem_append]
      exact .inr (.inl (RTree.near_mem_citems t c hc))
  | .readout _ _ _ _, c, hc => by simp [RTree.crossT] at hc
  | .corner _, c, hc => by simp [RTree.crossT] at hc
theorem RForest.near_mem_citems : ∀ cs : RForest, ∀ c ∈ cs.crossT,
    (Sum.inl (⟨c.1, some false, c.2.1⟩ : RItem) : RItem ⊕ ℕ) ∈ cs.citems
  | .nil, c, hc => by simp [RForest.crossT] at hc
  | .cons t rest, c, hc => by
    simp only [RForest.crossT, List.mem_append] at hc
    simp only [RForest.citems, List.mem_append]
    rcases hc with hc | hc
    · exact .inl (RTree.near_mem_citems t c hc)
    · exact .inr (RForest.near_mem_citems rest c hc)
end

section Rec

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type}
  [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The normal form of the trees writes every node for consecutive items** (Lemma 14.39 (b)): every concatenation
and every dual it writes reads, through its children, an interval of the reading of a face of the record before it,
each item read as its node with its orientation, or the dual of one. Under the hypotheses of `normRec_oldOccBack`. -/
theorem normRec_nodes (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) (hF : Cat.FlatCat)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hr : PlusInv Cat K r) :
    Record.NodesConsecutive Cat K r (normRec r) := by
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨more, hmore⟩ := hL.ok.grow
  set R : Record := { r with program := (normRun r).2.1.1 } with hRdef
  have hgrow : Record.ProgGrow r R := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r R := ⟨hCat, hNew, hK, hs.growInv, hr.covered, hgrow⟩
  have hRB : Backward R.program := (normRec_runInv hd hu hng hs hK hfs).backward
  have hrun := (normList_run (sepTrees r.trees) (r.program, r.normKey)
    (by rw [sep_keys]; exact hs.keysNodup)
    (fun κ h => by rw [sep_keys] at h; exact r.lt_normKey_trees h) (sep_stubFree hready.stubFree)).1
  simp only [normListT_sep, normList_sep, flatMap_sep RTree.crossT rfl,
    flatMap_sep RTree.readoutsKND rfl] at hrun
  have hcl : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < r.normKey ∧ c.2.1 < r.program.length := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    refine ⟨r.lt_normKey_trees (List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t c hct⟩), ?_⟩
    exact RTree.crossKN_below t (hs.treesBelow t ht) (c.1, c.2.1)
      (by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct)
  have hrl : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, c.1 < r.normKey ∧ c.2.1 < r.program.length := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact ⟨r.lt_normKey_trees (List.mem_flatMap.mpr ⟨t, ht, RTree.readouts_keys t c hct⟩),
      RTree.readKND_below t (hs.treesBelow t ht) c hct⟩
  set σ₀ : NState := ⟨r.trees.flatMap RTree.crossT, r.trees.flatMap RTree.readoutsKND,
    (sepTrees r.trees).flatMap RTree.citems, r.program, r.normKey⟩ with hσ₀
  have hI₀ : Record.StepInv Cat K R σ₀ r.faces :=
    { pre := ⟨more, hmore⟩
      backward := hRB
      keysNd := (keys_perm_flat r.trees).nodup_iff.mp hs.keysNodup
      crossLt := hcl
      readLt := hrl
      itemsLt := fun f hf its hits it hit =>
        r.lt_normKey_items (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩)
      absentNew := E.absent_withState hF hRB (fun c h => (hcl c h).2) (fun c h => (hrl c h).2) (le_refl _) }
  -- the contour is read in the entries
  have hcov : NormCov σ₀ r.faces := by
    refine ⟨fun G hG hne => ?_, fun c hc => ?_⟩
    · have hG' : G ∈ contourRuns ((sepTrees r.trees).flatMap RTree.citems) := hG
      rw [runs_sep] at hG'
      rcases List.mem_append.mp hG' with hG' | hG'
      · obtain ⟨t, ht, hGt⟩ := List.mem_flatMap.mp hG'
        exact runs_in_entries hd hu hng hs t ht G hGt hne
      · rw [List.mem_singleton] at hG'; exact absurd hG' hne
    · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
      refine List.mem_flatMap.mpr ⟨t, ?_, RTree.near_mem_citems t c hct⟩
      simp only [sepTrees, List.mem_flatMap, List.mem_cons]
      exact ⟨t, ht, .inl rfl⟩
  -- every item of a reading stands for a node below the program
  have hnode : ∀ f ∈ r.faces, ∀ its ∈ f.2.1, ∀ it ∈ its, it.node < r.program.length := by
    intro f hf its hits it hit
    have hall : it ∈ r.allItems := List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hs.itemsOfTrees it hall)
    rw [RTree.ritems_eq] at hit'
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hit'
    cases y with
    | inr _ => simp at hy'
    | inl it' =>
      simp only [Sum.getLeft?_inl, Option.some.injEq] at hy'
      subst hy'
      exact (RTree.citems_facts t (hs.treesBelow t ht) _ hy).2
  have hexp : NormExpands R.program r.program.length σ₀ σ₀.itemPair r.faces r.faces := normExpands_start hnode
  have hD := normFold_nodes E hF hRB σ₀.itemPair r.faces _ σ₀ _ r.faces hrun rfl hI₀ (le_refl _)
    (piecesOK_init hd hu hng hs) hcov hexp (NodesFrom.empty le_rfl)
  have hpair : r.wlpItemPair = σ₀.itemPair :=
    Record.wlpItemPair_eq_itemPair (by rw [Record.crossingInvs, hσ₀, crossT_ki_flat])
  refine ⟨⟨more, hmore.symm⟩, [], by simp, fun q hq hq' hcd => ?_⟩
  obtain ⟨L', hL', hT⟩ := hD q hq hq' hcd
  refine .inl ⟨L', hL', .inl ⟨r, List.mem_cons_self, .inl ?_⟩⟩
  rw [Record.ItemsConsecutive, hpair]
  exact hT

end Rec

end SymPlGH.Paper.Section14Record
