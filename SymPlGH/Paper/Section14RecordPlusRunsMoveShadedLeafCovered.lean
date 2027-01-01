module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordNormRecWords
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsJuxt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDetached
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered

/-!
# The pipeline of the shaded doubled leaf keeps the record covered (Lemma 14.22, proof of Lemma 14.23)

Every step of the operation of the shaded doubled leaf appends nodes to the program and to the expressions. The old
nodes stay covered over the grown program (`PlusCatalogue.nodeCovered_ext`); the new ones are transports of the
rotations (`PlusCatalogue.RotCovered`), the base vector of a box and the gathering map of a juxtaposition
(`PlusCatalogue.FormsCovered`), the box of a closed tree, and nodes that refer only to the program. `SLCovOK`
collects what each step keeps: the program refers backwards, has listed letters and nonempty words, the nodes refer
below it, the record is covered and the form has bank wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The catalogue covers the base vectors and the gathering maps of the forms**: the fixed tensor of the base vector
of a bank wire, the fixed map gathering two forms with bank wires, and the number `1` on the empty string. -/
structure PlusCatalogue.FormsCovered (Cat : PlusCatalogue Pd) (K : RecordKit)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) : Prop where
  base : ∀ s N, K.bank s (K.wire N) → (Cat.fixed (ops.baseTag N) [] [K.wire N]).isSome
  gather : ∀ R₁ L₁ R₂ L₂, OptBank (fun s b => K.bank s (K.wire b)) true R₁ →
    OptBank (fun s b => K.bank s (K.wire b)) false L₁ → OptBank (fun s b => K.bank s (K.wire b)) true R₂ →
    OptBank (fun s b => K.bank s (K.wire b)) false L₂ →
    (Cat.fixed (ops.gatherTag R₁ L₁ R₂ L₂) (K.baseWordOf (ops.gatherR R₁ L₁ R₂ L₂) (ops.gatherL R₁ L₁ R₂ L₂))
      (K.baseWordOf R₁ L₁ ++ K.baseWordOf R₂ L₂)).isSome
  unit : (Cat.fixed ops.unitTag [] []).isSome

variable (Cat K letters)

/-- **A node with its form in the pipeline, covered**: the program refers backwards and has listed letters and
nonempty words, the nodes refer below the program, the record is covered by the catalogue, and the form has bank
wires. -/
structure SLCovOK (rf : Record × BVForm) : Prop where
  backward : Backward rf.1.program
  below : ∀ e ∈ rf.1.exprs, e.NodesBelow rf.1.program.length
  on : ∀ p < rf.1.program.length, MagicBlocks.OnWord letters (rf.1.program.word p)
  ne : ∀ p < rf.1.program.length, rf.1.program.word p ≠ []
  cov : Record.Covered Cat K rf.1
  right : OptBank (fun s b => K.bank s (K.wire b)) true rf.2.right
  left : OptBank (fun s b => K.bank s (K.wire b)) false rf.2.left

variable {Cat K letters}

theorem ProgOK.length_le {ws : WordProgram} {r : Record} (h : ProgOK ws r) : ws.length ≤ r.program.length := by
  obtain ⟨more, hm⟩ := h; rw [hm, List.length_append]; omega

/-- **The node of the near side of a crossing** lies on a grown program that refers backwards, with listed letters
and nonempty words. -/
theorem slNear_props {ws : WordProgram} (hB : Backward ws)
    (hon : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p)) (hne : ∀ p < ws.length, ws.word p ≠ [])
    {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    Backward (slNearNode ws p inv).2 ∧
      (∀ i < (slNearNode ws p inv).2.length, MagicBlocks.OnWord letters ((slNearNode ws p inv).2.word i)) ∧
      (∀ i < (slNearNode ws p inv).2.length, (slNearNode ws p inv).2.word i ≠ []) ∧
      (slNearNode ws p inv).1 < (slNearNode ws p inv).2.length ∧ ∃ more, (slNearNode ws p inv).2 = ws ++ more := by
  unfold slNearNode
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨backward_snoc_dual hB hp, ?_, ?_, by simp, ⟨_, rfl⟩⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [WordProgram.word_append _ _ hi]; exact hon i hi
      · rw [word_snoc]; exact (wordClosed_onWord letters).dual _ (hon p hp)
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [WordProgram.word_append _ _ hi]; exact hne i hi
      · rw [word_snoc]; exact wordClosed_ne.dual _ (hne p hp)
  · simp only [↓reduceIte]
    exact ⟨hB, hon, hne, hp, ⟨[], by simp⟩⟩

/-! ## The items of the box, one for each entry of the contour -/

/-- **The dual nodes of the entries keep the pipeline covered**; they lie on the grown program. -/
theorem slRegroupNodes_props : ∀ (cs : List (ℕ × Bool)) {ws : WordProgram}, Backward ws →
    (∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p)) → (∀ p < ws.length, ws.word p ≠ []) →
    (∀ x ∈ cs, x.1 < ws.length) →
    Backward (slRegroupNodes ws cs).2 ∧
      (∀ p < (slRegroupNodes ws cs).2.length, MagicBlocks.OnWord letters ((slRegroupNodes ws cs).2.word p)) ∧
      (∀ p < (slRegroupNodes ws cs).2.length, (slRegroupNodes ws cs).2.word p ≠ []) ∧
      (∀ q ∈ (slRegroupNodes ws cs).1, q < (slRegroupNodes ws cs).2.length) ∧
      ∃ more, (slRegroupNodes ws cs).2 = ws ++ more
  | [], ws, hB, hon, hne, _ => ⟨hB, hon, hne, by simp [slRegroupNodes], ⟨[], by simp [slRegroupNodes]⟩⟩
  | x :: xs, ws, hB, hon, hne, hl => by
    obtain ⟨qB, qon, qne, qlt, ⟨m, hm⟩⟩ := slNear_props hB hon hne (hl x List.mem_cons_self) x.2
    obtain ⟨B', on', ne', lt', ⟨m', hm'⟩⟩ := slRegroupNodes_props xs qB qon qne fun y hy => by
      rw [hm, List.length_append]; have := hl y (List.mem_cons_of_mem _ hy); omega
    refine ⟨B', on', ne', fun q hq => ?_, ⟨m ++ m', by simp only [slRegroupNodes]; rw [hm', hm, List.append_assoc]⟩⟩
    simp only [slRegroupNodes, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp only [slRegroupNodes]; rw [hm', List.length_append]; omega
    · exact lt' q hq

theorem mem_slIdents : ∀ (g : ℕ) (qs : List ℕ) (e : ENode), e ∈ slIdents g qs →
    (∃ q ∈ qs, e = .ident q) ∨ ∃ a b, e = .mtensor a b
  | _, [], e, h => by simp [slIdents] at h
  | _, [q], e, h => by simp [slIdents] at h; exact .inl ⟨q, by simp, h⟩
  | g, q :: q' :: qs, e, h => by
    simp only [slIdents, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact .inl ⟨q, by simp, rfl⟩
    · rcases mem_slIdents (g + 1) (q' :: qs) e h with ⟨q₀, hq₀, rfl⟩ | h
      · exact .inl ⟨q₀, List.mem_cons_of_mem _ hq₀, rfl⟩
      · exact .inr h
    · exact .inr ⟨_, _, rfl⟩

section Basic

variable (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
include hCat hK

/-- **A grown program keeps the pipeline covered.** -/
theorem SLCovOK.prog {r : Record} {f : BVForm} (h : SLCovOK Cat K letters (r, f)) {ws : WordProgram}
    (hm : ∃ more, ws = r.program ++ more) (hB : Backward ws)
    (hon : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p)) (hne : ∀ p < ws.length, ws.word p ≠ []) :
    SLCovOK Cat K letters ({ r with program := ws }, f) := by
  obtain ⟨more, rfl⟩ := hm
  have hP : Cat.ProgExt r.program (r.program ++ more) := ⟨hCat r.program more h.backward, ⟨more, rfl⟩, h.backward⟩
  refine ⟨hB, fun e he => ENode.nodesBelow_mono (by simp) e (h.below e he), hon, hne, fun e he => ?_, h.right,
    h.left⟩
  exact PlusCatalogue.nodeCovered_ext Cat hP K hK e (h.below e he) (h.cov e he)

/-- **The node of the near side keeps the pipeline covered**; the near node lies on the grown program, with listed
letters. -/
theorem SLCovOK.near {rf : Record × BVForm} (h : SLCovOK Cat K letters rf) {p : ℕ} (hp : p < rf.1.program.length)
    (inv : Bool) :
    SLCovOK Cat K letters ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) ∧
      (slNearNode rf.1.program p inv).1 < (slNearNode rf.1.program p inv).2.length ∧
      MagicBlocks.OnWord letters ((slNearNode rf.1.program p inv).2.word (slNearNode rf.1.program p inv).1) ∧
      ProgOK rf.1.program { rf.1 with program := (slNearNode rf.1.program p inv).2 } := by
  obtain ⟨qB, qon, qne, qlt, hmore⟩ := slNear_props h.backward h.on h.ne hp inv
  exact ⟨SLCovOK.prog hCat hK (r := rf.1) (f := rf.2) h hmore qB qon qne, qlt, qon _ qlt, hmore⟩

end Basic

/-- **Appended covered nodes keep the pipeline covered.** -/
theorem SLCovOK.push {r : Record} {f : BVForm} (h : SLCovOK Cat K letters (r, f)) (es : List ENode)
    (hes : ∀ e ∈ es, e.NodesBelow r.program.length ∧ Cat.NodeCovered r.program K e) (f' : BVForm)
    (hR : OptBank (fun s b => K.bank s (K.wire b)) true f'.right)
    (hL : OptBank (fun s b => K.bank s (K.wire b)) false f'.left) :
    SLCovOK Cat K letters (r.pushExprs es, f') := by
  refine ⟨?_, fun e he => ?_, ?_, ?_, fun e he => ?_, hR, hL⟩
  · rw [Record.pushExprs_program]; exact h.backward
  · rw [Record.pushExprs_program]
    rw [slPushExprs_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact h.below e he
    · exact (hes e he).1
  · rw [Record.pushExprs_program]; exact h.on
  · rw [Record.pushExprs_program]; exact h.ne
  · show Cat.NodeCovered (r.pushExprs es).program K e
    rw [Record.pushExprs_program]
    rw [slPushExprs_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact h.cov e he
    · exact (hes e he).2

/-! ## The steps -/

section Steps

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
include hCat hK

/-- **A rotation by the letters of one item keeps the pipeline covered.** -/
theorem slCovOK_slRotItem (hrc : Cat.RotCovered K ops) {rf : Record × BVForm} (h : SLCovOK Cat K letters rf)
    {x : ℕ × Bool} (hx : x.1 < rf.1.program.length) : SLCovOK Cat K letters (slRotItem ops x rf) := by
  obtain ⟨h₁, qlt, qon, -⟩ := h.near hCat hK hx x.2
  unfold slRotItem
  refine h₁.push _ (fun e he => ⟨rotateNodes_below ops _ rf.2 qlt e he, ?_⟩) _
    (optBank_rotWire ops qon h.right) (optBank_rotWire ops qon h.left)
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact rotSideNode_covered ops hrc qlt qon true _ h.right
  · exact rotSideNode_covered ops hrc qlt qon false _ h.left
  · exact hrc.1
  all_goals trivial

/-- **Rotations by the letters of a list of items keep the pipeline covered.** -/
theorem slCovOK_slRotItems (hrc : Cat.RotCovered K ops) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    SLCovOK Cat K letters rf → (∀ x ∈ l, x.1 < rf.1.program.length) → SLCovOK Cat K letters (slRotItems ops l rf)
  | [], _, h, _ => h
  | x :: xs, rf, h, hl => by
    have hx := hl x List.mem_cons_self
    have hle := (progOK_slRotItem ops x (ProgOK.self rf.1)).length_le
    exact slCovOK_slRotItems hrc xs (slCovOK_slRotItem ops hCat hK hrc h hx)
      fun y hy => lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) hle

omit hCat hK in
/-- **A closing keeps the pipeline covered.** -/
theorem slCovOK_closeStep {rf : Record × BVForm} (h : SLCovOK Cat K letters rf) (k : ℕ) {p : ℕ}
    (hp : p < rf.1.program.length) : SLCovOK Cat K letters (closeStep k p rf) := by
  unfold closeStep
  refine h.push _ (fun e he => ?_) _ h.right h.left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact ⟨hp, hp⟩

omit hCat hK in
/-- **Placing a cup keeps the pipeline covered.** -/
theorem slCovOK_cupAtStep {rf : Record × BVForm} (h : SLCovOK Cat K letters rf) (k : ℕ) {p : ℕ}
    (hp : p < rf.1.program.length) : SLCovOK Cat K letters (cupAtStep k p rf) := by
  unfold cupAtStep
  refine h.push _ (fun e he => ?_) _ h.right h.left
  simp only [cupNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact ⟨hp, hp⟩

/-- **The closings of a list of items against their duals keep the pipeline covered.** -/
theorem slCovOK_slCloseItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    SLCovOK Cat K letters rf → (∀ x ∈ l, x.1 < rf.1.program.length) → SLCovOK Cat K letters (slCloseItems i₀ l rf)
  | [], _, h, _ => h
  | x :: xs, rf, h, hl => by
    have hx := hl x List.mem_cons_self
    obtain ⟨h₁, qlt, -, hpo⟩ := h.near hCat hK hx x.2
    have h₂ := slCovOK_closeStep h₁ (i₀ + slLetters rf.1.program xs) qlt
    have hle := (progOK_closeStep (i₀ + slLetters rf.1.program xs) (slNearNode rf.1.program x.1 x.2).1 (rf := (_, rf.2)) hpo).length_le
    simp only [slCloseItems]
    exact slCovOK_slCloseItems i₀ xs h₂ fun y hy => lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) hle

/-- **The cups of the removed crossings keep the pipeline covered.** -/
theorem slCovOK_slCupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    SLCovOK Cat K letters rf → (∀ c ∈ cs, c.2.2.1 < rf.1.program.length) →
      SLCovOK Cat K letters (slCupChain ws cs rf)
  | [], _, h, _ => h
  | (a, k, p, inv) :: rest, rf, h, hl => by
    have hx : p < rf.1.program.length := hl _ List.mem_cons_self
    obtain ⟨h₁, qlt, -, hpo⟩ := h.near hCat hK hx inv
    have h₂ := slCovOK_cupAtStep h₁ k qlt
    have hle := (progOK_cupAtStep k (slNearNode rf.1.program p inv).1 (rf := (_, rf.2)) hpo).length_le
    simp only [slCupChain]
    exact slCovOK_slCupChain ws rest h₂ fun c hc => lt_of_lt_of_le (hl c (List.mem_cons_of_mem _ hc)) hle

/-- **The closings of the removed crossings keep the pipeline covered.** -/
theorem slCovOK_slStubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm},
    SLCovOK Cat K letters rf → (∀ c ∈ cs, c.2.1 < rf.1.program.length) →
      SLCovOK Cat K letters ((slStubCloses cs its rf).1, (slStubCloses cs its rf).2.1)
  | [], _, _, h, _ => h
  | (key, p, inv) :: rest, its, rf, h, hl => by
    have hx : p < rf.1.program.length := hl _ List.mem_cons_self
    obtain ⟨h₁, qlt, -, hpo⟩ := h.near hCat hK hx inv
    have h₂ := slCovOK_closeStep h₁ (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map
      fun it => ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)) qlt
    have hle := (progOK_closeStep (slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map
      fun it => ({ rf.1 with program := rf.1.program } : Record).slItemFlag it))
      (slNearNode rf.1.program p inv).1 (rf := (_, rf.2)) hpo).length_le
    simp only [slStubCloses]
    exact slCovOK_slStubCloses rest _ h₂ fun c hc => lt_of_lt_of_le (hl c (List.mem_cons_of_mem _ hc)) hle

/-- **The box of a closed tree keeps the pipeline covered**, when the catalogue covers its base vector and the box of
the tree. -/
theorem slCovOK_slBoxStep (hFC : Cat.FormsCovered K ops) (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) {r : Record} {f₀ : BVForm} (h : SLCovOK Cat K letters (r, f₀))
    (hN : K.bank s (K.wire N)) (ht : t.NodesBelow r.program.length)
    (hdet : Cat.NodeCovered r.program K (.detached t N)) :
    SLCovOK Cat K letters (slBoxStep ops scale s t N r) := by
  set pw := r.program.length with hpw
  set ws := r.program ++ [WordNode.letter (K.wire N).1 (K.wire N).2] with hws
  have hwN : ws.word pw = [K.wire N] := by rw [hws, hpw, word_snoc]; rfl
  have hB : Backward ws := backward_snoc h.backward (fun _ _ e => by cases e) (fun _ e => by cases e)
  have hlen : ws.length = pw + 1 := by simp [hws, hpw]
  have hon : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hlen ▸ hi) with hi | rfl
    · rw [hws, WordProgram.word_append _ _ hi]; exact h.on i hi
    · rw [hwN]; intro x hx; simp at hx; subst hx; exact hbl s N hN
  have hne : ∀ p < ws.length, ws.word p ≠ [] := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (hlen ▸ hi) with hi | rfl
    · rw [hws, WordProgram.word_append _ _ hi]; exact h.ne i hi
    · rw [hwN]; simp
  have h₁ := SLCovOK.prog hCat hK h ⟨_, hws⟩ hB hon hne
  have hP : Cat.ProgExt r.program ws := ⟨hCat r.program _ h.backward, ⟨_, hws⟩, h.backward⟩
  have hR : OptBank (fun s b => K.bank s (K.wire b)) true (if s then some N else none) := by
    intro b hb; cases s <;> simp at hb; subst hb; exact hN
  have hL : OptBank (fun s b => K.bank s (K.wire b)) false (if s then none else some N) := by
    intro b hb; cases s <;> simp at hb; subst hb; exact hN
  unfold slBoxStep
  refine h₁.push _ (fun e he => ?_) _ hR hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  show e.NodesBelow ws.length ∧ Cat.NodeCovered ws K e
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨⟨by simp, fun p hp => ?_⟩, ?_⟩
    · simp at hp; subst hp; omega
    · have e₁ : legWord ws [pw] = [K.wire N] := by simp [legWord, hwN]
      have e₀ : legWord ws [] = [] := by simp [legWord]
      simp only [PlusCatalogue.NodeCovered]
      rw [e₀, e₁]
      exact hFC.base s N hN
  · exact ⟨RTree.nodesBelow_le (by omega) t ht,
      PlusCatalogue.nodeCovered_ext Cat hP K hK (.detached t N) ht hdet⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

omit hCat hK in
/-- **The box of an empty closed tree keeps the pipeline covered**: the number `n` on the empty string, twice, the
number `1` with the fixed scalar of `n`; its form has no wires. -/
theorem slCovOK_slUnitBox (hFC : Cat.FormsCovered K ops) {r : Record} {f₀ : BVForm}
    (h : SLCovOK Cat K letters (r, f₀)) : SLCovOK Cat K letters (slUnitBox ops r) := by
  unfold slUnitBox
  refine h.push _ (fun e he => ?_) _ (fun b hb => by cases hb) (fun b hb => by cases hb)
  have e₀ : legWord r.program [] = [] := by simp [legWord]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨by simp, by simp⟩, by simp only [PlusCatalogue.NodeCovered]; rw [e₀]; exact hFC.unit⟩

/-- **The box of a closed tree keeps the pipeline covered**, the number `n` for an empty normal form, and otherwise
when `N` is a bank wire of the side, the tree lies below the program and the catalogue covers its box. -/
theorem slCovOK_slBoxOf (hFC : Cat.FormsCovered K ops) (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ) {r : Record} {f₀ : BVForm} (h : SLCovOK Cat K letters (r, f₀))
    (hdet : t.isEmptyEquality = false → K.bank s (K.wire N) ∧ t.NodesBelow r.program.length ∧
      Cat.NodeCovered r.program K (.detached t N)) :
    SLCovOK Cat K letters (slBoxOf ops scale s t N r) := by
  unfold slBoxOf
  split
  · exact slCovOK_slUnitBox ops hFC h
  · next he =>
    obtain ⟨hN, ht, hc⟩ := hdet (by simpa using he)
    exact slCovOK_slBoxStep ops hCat hK hFC hbl scale s t N h hN ht hc

/-- **The juxtaposition with a form keeps the pipeline covered**, when the catalogue covers the gathering maps. -/
theorem slCovOK_slJuxtStep (hFC : Cat.FormsCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {f₂ : BVForm} {rf : Record × BVForm}
    (h : SLCovOK Cat K letters rf) (hR₂ : OptBank (fun s b => K.bank s (K.wire b)) true f₂.right)
    (hL₂ : OptBank (fun s b => K.bank s (K.wire b)) false f₂.left) :
    SLCovOK Cat K letters (slJuxtStep ops f₂ rf) := by
  obtain ⟨r, f₁⟩ := rf
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left with hR
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left with hL
  set src := optWires R L with hsrc
  set tgt := optWires f₁.right f₁.left ++ optWires f₂.right f₂.left with htgt
  set n₀ := r.program.length with hn₀
  set ws := r.program ++ mgWireNodes K (src ++ tgt) with hws
  have hR₁ := h.right
  have hL₁ := h.left
  simp only at hR₁ hL₁
  have bR := ops.gather_bankR _ _ _ _ hR₁ hL₁ hR₂ hL₂
  have bL := ops.gather_bankL _ _ _ _ hR₁ hL₁ hR₂ hL₂
  have hwires : ∀ b ∈ src ++ tgt, ∃ s, K.bank s (K.wire b) := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases mem_optWires hb with hb | hb
      · exact ⟨true, bR b hb⟩
      · exact ⟨false, bL b hb⟩
    · rcases List.mem_append.mp hb with hb | hb
      · rcases mem_optWires hb with hb | hb
        · exact ⟨true, hR₁ b hb⟩
        · exact ⟨false, hL₁ b hb⟩
      · rcases mem_optWires hb with hb | hb
        · exact ⟨true, hR₂ b hb⟩
        · exact ⟨false, hL₂ b hb⟩
  have hon : ProgAll (MagicBlocks.OnWord letters) ws :=
    progAll_wireNodes h.on K _ fun b hb => by
      obtain ⟨s, hs⟩ := hwires b hb
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hbl s b hs
  have hne : ProgAll (fun W => W ≠ []) ws := progAll_wireNodes (P := fun W => W ≠ []) h.ne K _ fun _ _ => by simp
  have h₁ := SLCovOK.prog hCat hK h (ws := ws) ⟨_, hws⟩ (backward_append_wireNodes h.backward K _) hon hne
  have hsw : legWord ws ((List.range src.length).map (n₀ + ·)) = K.baseWordOf R L := by
    have := legWord_range_wireNodes K src r.program (mgWireNodes K tgt)
    rw [baseWordOf_optWires_mg, ← this]
    simp [hws, mgWireNodes, hn₀]
  have htw : legWord ws ((List.range tgt.length).map (n₀ + src.length + ·)) =
      K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left := by
    have := legWord_range_wireNodes K tgt (r.program ++ mgWireNodes K src) []
    rw [baseWordOf_optWires_mg, baseWordOf_optWires_mg, ← List.map_append]
    rw [← this]
    simp [hws, mgWireNodes, hn₀]
  have hl : ws.length = n₀ + src.length + tgt.length := by simp [hws, mgWireNodes, hn₀]; omega
  have e₁ : slJuxtStep ops f₂ (r, f₁) = (({ r with program := ws } : Record).pushExprs
      ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) ((List.range src.length).map (n₀ + ·))
        ((List.range tgt.length).map (n₀ + src.length + ·))] ++
        juxtNodes (r.exprs.length + 1) f₁ f₂ r.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)),
      ⟨r.exprs.length + 4, R, L, r.exprs.length + 3⟩) := rfl
  rw [e₁]
  refine h₁.push _ (fun e he => ?_) _ bR bL
  simp only [juxtNodes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  show e.NodesBelow ws.length ∧ Cat.NodeCovered ws K e
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
    · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨a, ha, rfl⟩ := hp; omega
    · simp only [List.mem_map, List.mem_range] at hp; obtain ⟨a, ha, rfl⟩ := hp; omega
    · simp only [PlusCatalogue.NodeCovered]
      rw [hsw, htw]
      exact hFC.gather _ _ _ _ hR₁ hL₁ hR₂ hL₂
  all_goals exact ⟨trivial, trivial⟩

/-- **Regrouping the items of the box keeps the pipeline covered.** -/
theorem slCovOK_slRegroup (cs : List (ℕ × Bool)) {rf : Record × BVForm} (h : SLCovOK Cat K letters rf)
    (hl : ∀ x ∈ cs, x.1 < rf.1.program.length) : SLCovOK Cat K letters (slRegroup cs rf) := by
  unfold slRegroup
  split
  · exact h
  · obtain ⟨B', on', ne', lt', hm⟩ := slRegroupNodes_props cs h.backward h.on h.ne hl
    have h₁ := SLCovOK.prog hCat hK (r := rf.1) (f := rf.2) h hm B' on' ne'
    refine h₁.push _ (fun e he => ?_) _ h.right h.left
    have hid : ∀ g, ∀ e ∈ slIdents g (slRegroupNodes rf.1.program cs).1,
        e.NodesBelow (slRegroupNodes rf.1.program cs).2.length ∧
          Cat.NodeCovered (slRegroupNodes rf.1.program cs).2 K e := fun g e he => by
      rcases mem_slIdents g _ e he with ⟨q, hq, rfl⟩ | ⟨a, b, rfl⟩
      · exact ⟨lt' q hq, lt' q hq⟩
      · exact ⟨trivial, trivial⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · exact hid _ e he
    · exact hid _ e he
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩

/-- **The retirement of a closed tree keeps the pipeline covered**, when the nodes of the removed crossings and of
the contour of the tree before its normal form lie on the program, the tree lies below it, and the catalogue covers
the box of the tree. -/
theorem slCovOK_slRetire (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    {rf : Record × BVForm} (h : SLCovOK Cat K letters rf)
    (hdet : t.isEmptyEquality = false → K.bank s (K.wire N) ∧ t.NodesBelow rf.1.program.length ∧
      Cat.NodeCovered rf.1.program K (.detached t N)) (hst : ∀ c ∈ stubs, c.2.1 < rf.1.program.length)
    (hcon : ∀ x ∈ t₀.clearStubs.contour, x.1 < rf.1.program.length)
    (hV : ∀ x ∈ V, x.1 < rf.1.program.length) (hcf : ∀ C, cf = some C → ∀ x ∈ C, x.1 < rf.1.program.length) :
    SLCovOK Cat K letters (slRetire ops scale s t t₀ N stubs V nX cf rf) := by
  have h₀ : SLCovOK Cat K letters (rf.1, rf.2) := h
  have hb := slCovOK_slBoxOf ops hCat hK hFC hbl scale s t N h₀ hdet
  have hbo : ProgOK rf.1.program (slBoxOf ops scale s t N rf.1).1 := by
    unfold slBoxOf; split
    · exact (ProgOK.self rf.1).push _
    · exact progOK_slBoxStep ops scale s t N (ProgOK.self rf.1)
  set rb := slBoxOf ops scale s t N rf.1 with hrb
  have hcs : ∀ x ∈ t₀.clearStubs.contour.reverse, x.1 < rb.1.program.length := fun x hx =>
    lt_of_lt_of_le (hcon x (List.mem_reverse.mp hx)) hbo.length_le
  set rbg := slRegroup t₀.clearStubs.contour.reverse rb with hrbg
  have hg : SLCovOK Cat K letters rbg := slCovOK_slRegroup hCat hK _ hb hcs
  have hgo : ProgOK rf.1.program rbg.1 := progOK_slRegroup _ hbo
  have hcups : ∀ c ∈ slStubCups rf.1.program t₀ stubs, c.2.2.1 < rbg.1.program.length := by
    intro c hc
    unfold slStubCups at hc
    simp only [List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    have hx' := (List.mem_filter.mp ((List.mem_mergeSort).mp hx)).1
    exact lt_of_lt_of_le (hst x hx') hgo.length_le
  set rbc := slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) rbg with hrbc
  have hc : SLCovOK Cat K letters rbc := slCovOK_slCupChain hCat hK rf.1.program _ hg hcups
  have hco : ProgOK rf.1.program rbc.1 := progOK_slCupChain rf.1.program (slStubCups rf.1.program t₀ stubs) hgo
  have hoc : SLCovOK Cat K letters (slRegroupOut V cf rbc) ∧ ProgOK rf.1.program (slRegroupOut V cf rbc).1 := by
    cases cf with
    | none => exact ⟨hc, hco⟩
    | some C =>
      refine ⟨slCovOK_slRegroup hCat hK _ hc fun x hx => ?_, progOK_slRegroup _ hco⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact lt_of_lt_of_le (hcf C rfl y hy) hco.length_le
      · exact lt_of_lt_of_le (hV x (List.mem_reverse.mp hx)) hco.length_le
  set rbo := slRegroupOut V cf rbc with hrbo
  have hc' : SLCovOK Cat K letters rbo := hoc.1
  have hco' : ProgOK rf.1.program rbo.1 := hoc.2
  have hVc : ∀ x ∈ V, x.1 < rbo.1.program.length := fun x hx => lt_of_lt_of_le (hV x hx) hco'.length_le
  obtain ⟨B', on', ne', lt', hm⟩ := slRegroupNodes_props V hc'.backward hc'.on hc'.ne hVc
  have hn : SLCovOK Cat K letters ({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 }, rf.2) :=
    SLCovOK.prog hCat hK (r := rbo.1) (f := rf.2) ⟨hc'.backward, hc'.below, hc'.on, hc'.ne, hc'.cov, h.right, h.left⟩
      hm B' on' ne'
  set V' := (slRegroupNodes rbo.1.program V).1.map fun q => (q, true) with hV'
  have hV'lt : ∀ x ∈ V', x.1 < (slRegroupNodes rbo.1.program V).2.length := by
    intro x hx
    rw [hV', List.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact lt' q hq
  have hj := slCovOK_slJuxtStep ops hCat hK hFC hbl hn hc'.right hc'.left
  have hjo := progOK_slJuxtStep ops rbo.2 (rf := ({ rbo.1 with program := (slRegroupNodes rbo.1.program V).2 }, rf.2))
    (ProgOK.self _)
  have hr := slCovOK_slRotItems ops hCat hK hrc V' hj fun x hx => lt_of_lt_of_le (hV'lt x hx) hjo.length_le
  have hro := progOK_slRotItems ops V' hjo
  unfold slRetire
  exact slCovOK_slCloseItems hCat hK _ V' hr fun x hx => lt_of_lt_of_le (hV'lt x hx) hro.length_le

end Steps

end SymPlGH.Paper.Section14Record
