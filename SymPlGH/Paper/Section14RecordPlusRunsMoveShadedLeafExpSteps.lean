module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpansion

/-!
# The content of the shaded doubled leaf on the expansions, step by step (Lemma 14.23, Lemma 14.40)

A step of the pipeline of the shaded doubled leaf on a node with its form (`SLStepE`) extends the record, and in every
well-typed record that extends the record after it, the expansion of the new node comes from that of the old one by
steps of contents (`SbSteps`): a rotation by the letters of one item (`SLStepE.rotItem`) and of a list of items
(`SLStepE.rotItems`), a closing (`SLStepE.close`) and the closings of a list of items against their duals
(`SLStepE.closeItems`) and of the removed crossings (`SLStepE.stubCloses`), a cup (`SLStepE.cup`) and the cups of
the removed crossings (`SLStepE.cupChain`). A juxtaposition takes the
expansions of the two nodes to their tensor product (`slJuxtStep_expAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **A step of a node with its form on the expansions**: the record after it extends the record before, its node lies
below its expressions, and in every well-typed record that extends the record after the step the expansion of the
new node comes from that of the old one by steps of contents. -/
structure SLStepE (rf rf' : Record × BVForm) : Prop where
  ext : rf.1.Extends rf'.1
  lt : rf'.2.node < rf'.1.exprs.length
  exp : ∀ R : Record, rf'.1.Extends R → R.WellTyped K → ∀ x t, Record.ExpAt Cat K R rf.2.node x t →
    ∃ x' t', SbSteps Cat R.program (x, t) (x', t') ∧ Record.ExpAt Cat K R rf'.2.node x' t'

variable {Cat K}

theorem slExt_trans {r r' r'' : Record} (h : r.Extends r') (h' : r'.Extends r'') : r.Extends r'' := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := h'
  exact ⟨⟨a ++ a', by rw [ha', ha, List.append_assoc]⟩, ⟨b ++ b', by rw [hb', hb, List.append_assoc]⟩⟩

namespace SLStepE

theorem stay {rf : Record × BVForm} (h : rf.2.node < rf.1.exprs.length) : SLStepE Cat K rf rf :=
  ⟨⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, h, fun _ _ _ x t hx => ⟨x, t, Relation.ReflTransGen.refl, hx⟩⟩

theorem thenStep {rf rf' rf'' : Record × BVForm} (h₁ : SLStepE Cat K rf rf') (h₂ : SLStepE Cat K rf' rf'') :
    SLStepE Cat K rf rf'' := by
  refine ⟨slExt_trans h₁.ext h₂.ext, h₂.lt, fun R hR hT x t hx => ?_⟩
  obtain ⟨x₁, t₁, hs₁, hx₁⟩ := h₁.exp R (slExt_trans h₂.ext hR) hT x t hx
  obtain ⟨x₂, t₂, hs₂, hx₂⟩ := h₂.exp R hR hT x₁ t₁ hx₁
  exact ⟨x₂, t₂, hs₁.trans hs₂, hx₂⟩

end SLStepE

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation by the letters of one item** rotates the expansion. -/
theorem SLStepE.rotItem (x : ℕ × Bool) {rf : Record × BVForm} (hc : rf.2.node < rf.1.exprs.length) :
    SLStepE Cat K rf (slRotItem ops x rf) := by
  obtain ⟨hext, hlt, he⟩ := slRotItem_node_grow K ops x hc
  have hlen : (slRotItem ops x rf).2.node < (slRotItem ops x rf).1.exprs.length :=
    (List.getElem?_eq_some_iff.mp he).1
  refine ⟨hext, hlen, fun R hR hT y t hy => ?_⟩
  obtain ⟨cY, cC, hs, hl, hp⟩ := plusAt_rotate Cat K hT (hR.getElem?_mg he) hlt hy.1 hy.2
  exact ⟨_, _, Relation.ReflTransGen.single (SbStep.rot _ hs), hp, hl⟩

/-- **Rotations by the letters of a list of items**, one item after the other. -/
theorem SLStepE.rotItems : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm}, rf.2.node < rf.1.exprs.length →
    SLStepE Cat K rf (slRotItems ops l rf)
  | [], _, hc => SLStepE.stay hc
  | x :: xs, rf, hc => by
    have h₁ := SLStepE.rotItem (Cat := Cat) (K := K) ops x (rf := rf) hc
    exact h₁.thenStep (SLStepE.rotItems xs h₁.lt)

/-- **A closing** composes the expansion with a cap. -/
theorem SLStepE.close (i : ℕ) {p : ℕ} {rf : Record × BVForm} (hc : rf.2.node < rf.1.exprs.length)
    (hp : p < rf.1.program.length) : SLStepE Cat K rf (closeStep i p rf) := by
  have he : (closeStep i p rf).1.exprs[rf.1.exprs.length + 1]? = some (.close rf.2.node i p) :=
    pushExprs_getElem? rf.1 [.close rf.2.map i p, .close rf.2.node i p] 1 _ rfl
  refine ⟨pushExprs_extends_sl rf.1 _, (List.getElem?_eq_some_iff.mp he).1, fun R hR hT y t hy => ?_⟩
  obtain ⟨c₁, c₂, d₁, d₂, hs, hd, hw, hl, hpl⟩ :=
    plusAt_close Cat K hT (hR.getElem?_mg he) (by omega) hy.1 hy.2
  have hpR : p < R.program.length := by
    have := hR.programLength_le
    rw [show (closeStep i p rf).1.program = rf.1.program from Record.pushExprs_program _ _] at this
    omega
  exact ⟨_, _, Relation.ReflTransGen.single (SbStep.close i p hpR hs hd hw), hpl, hl⟩

/-- A node of the program written for the near side keeps the expansions. -/
theorem SLStepE.near (p : ℕ) (inv : Bool) {rf : Record × BVForm} (hc : rf.2.node < rf.1.exprs.length) :
    SLStepE Cat K rf ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2) := by
  obtain ⟨more, hm⟩ := slNearNode_grow rf.1.program p inv
  exact ⟨⟨⟨more, hm⟩, ⟨[], by simp⟩⟩, hc, fun _ _ _ x t hx => ⟨x, t, Relation.ReflTransGen.refl, hx⟩⟩

theorem slNearNode_lt (ws : WordProgram) {p : ℕ} (hp : p < ws.length) (inv : Bool) :
    (slNearNode ws p inv).1 < (slNearNode ws p inv).2.length := by
  unfold slNearNode; cases inv <;> simp [hp]

theorem slNearNode_length_le (ws : WordProgram) (p : ℕ) (inv : Bool) : ws.length ≤ (slNearNode ws p inv).2.length := by
  obtain ⟨more, hm⟩ := slNearNode_grow ws p inv
  rw [hm, List.length_append]; omega

/-- **The closings of a list of items against their duals**, item by item from the inside. -/
theorem SLStepE.closeItems (i₀ : ℕ) : ∀ (l : List (ℕ × Bool)) {rf : Record × BVForm},
    rf.2.node < rf.1.exprs.length → (∀ x ∈ l, x.1 < rf.1.program.length) →
      SLStepE Cat K rf (slCloseItems i₀ l rf)
  | [], _, hc, _ => SLStepE.stay hc
  | x :: xs, rf, hc, hl => by
    simp only [slCloseItems]
    have h₀ := SLStepE.near (Cat := Cat) (K := K) x.1 x.2 hc
    have hq := slNearNode_lt rf.1.program (hl x List.mem_cons_self) x.2
    have h₁ := SLStepE.close (Cat := Cat) (K := K) (i₀ + slLetters rf.1.program xs)
      (rf := ({ rf.1 with program := (slNearNode rf.1.program x.1 x.2).2 }, rf.2)) hc hq
    have hle := slNearNode_length_le rf.1.program x.1 x.2
    have h₂ := SLStepE.closeItems i₀ xs h₁.lt fun y hy => by
      show y.1 < (Record.pushExprs _ _).program.length
      rw [Record.pushExprs_program]
      exact lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) hle
    exact h₀.thenStep (h₁.thenStep h₂)

/-- **The closings of the removed crossings**, their nodes on the program. -/
theorem SLStepE.stubCloses : ∀ (cs : List (ℕ × ℕ × Bool)) (its : List RItem) {rf : Record × BVForm},
    rf.2.node < rf.1.exprs.length → (∀ c ∈ cs, c.2.1 < rf.1.program.length) →
      SLStepE Cat K rf ((slStubCloses cs its rf).1, (slStubCloses cs its rf).2.1)
  | [], _, _, hc, _ => SLStepE.stay hc
  | (key, p, inv) :: rest, its, rf, hc, hl => by
    simp only [slStubCloses]
    have h₀ := SLStepE.near (Cat := Cat) (K := K) p inv hc
    have hq := slNearNode_lt rf.1.program (hl _ List.mem_cons_self) inv
    have h₁ := SLStepE.close (Cat := Cat) (K := K) (slLetters rf.1.program
      ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
        ({ rf.1 with program := rf.1.program } : Record).slItemFlag it))
      (rf := ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)) hc hq
    have hle := slNearNode_length_le rf.1.program p inv
    have h₂ := SLStepE.stubCloses rest (its.filter fun it => decide (it.key ≠ key)) h₁.lt fun c hc' => by
      show c.2.1 < (Record.pushExprs _ _).program.length
      rw [Record.pushExprs_program]
      exact lt_of_lt_of_le (hl c (List.mem_cons_of_mem _ hc')) hle
    exact h₀.thenStep (h₁.thenStep h₂)

/-- **Placing a cup** composes the expansion with a cup. -/
theorem SLStepE.cup (k : ℕ) {p : ℕ} {rf : Record × BVForm} (hc : rf.2.node < rf.1.exprs.length) :
    SLStepE Cat K rf (cupAtStep k p rf) := by
  have he : (cupAtStep k p rf).1.exprs[rf.1.exprs.length + 1]? = some (.placeCup p rf.2.node k) :=
    pushExprs_getElem? rf.1 (cupNodes rf.2 k p) 1 _ rfl
  refine ⟨pushExprs_extends_sl rf.1 _, (List.getElem?_eq_some_iff.mp he).1, fun R hR hT y t hy => ?_⟩
  obtain ⟨c₁, c₂, hs, hl, hpl⟩ := plusAt_placeCup (Cat := Cat) (K := K) hT (hR.getElem?_mg he) (by omega) hy.1 hy.2
  exact ⟨_, _, Relation.ReflTransGen.single (SbStep.cup p k hs), hpl, hl⟩

/-- **The cups of the removed crossings**, each on the near node of its crossing. -/
theorem SLStepE.cupChain (ws : WordProgram) : ∀ (cs : List (ℕ × ℕ × ℕ × Bool)) {rf : Record × BVForm},
    rf.2.node < rf.1.exprs.length → SLStepE Cat K rf (slCupChain ws cs rf)
  | [], _, hc => SLStepE.stay hc
  | (_, k, p, inv) :: rest, rf, hc => by
    simp only [slCupChain]
    have h₀ := SLStepE.near (Cat := Cat) (K := K) p inv hc
    have h₁ := SLStepE.cup (Cat := Cat) (K := K) k
      (p := (slNearNode rf.1.program p inv).1) (rf := ({ rf.1 with program := (slNearNode rf.1.program p inv).2 }, rf.2)) hc
    exact h₀.thenStep (h₁.thenStep (SLStepE.cupChain ws rest h₁.lt))

/-- **A juxtaposition takes the expansions of the two nodes to their tensor product.** -/
theorem slJuxtStep_expAt (f₂ : BVForm) {rf : Record × BVForm} (hc : rf.2.node < rf.1.exprs.length)
    (hc₂ : f₂.node < rf.1.exprs.length) :
    rf.1.Extends (slJuxtStep ops f₂ rf).1 ∧
      (slJuxtStep ops f₂ rf).2.node < (slJuxtStep ops f₂ rf).1.exprs.length ∧
      ∀ R : Record, (slJuxtStep ops f₂ rf).1.Extends R → R.WellTyped K → ∀ x t y u,
        Record.ExpAt Cat K R rf.2.node x t → Record.ExpAt Cat K R f₂.node y u →
        Record.ExpAt Cat K R (slJuxtStep ops f₂ rf).2.node (.tensor x y) (t ++ u) := by
  have he : (slJuxtStep ops f₂ rf).1.exprs[rf.1.exprs.length + 4]? = some (.juxt rf.2.node f₂.node) := by
    unfold slJuxtStep; exact pushExprs_getElem? _ _ 4 _ rfl
  have hext : rf.1.Extends (slJuxtStep ops f₂ rf).1 := by
    unfold slJuxtStep; exact slExt_trans (program_extends rf.1 _) (pushExprs_extends_sl _ _)
  refine ⟨hext, (List.getElem?_eq_some_iff.mp he).1, fun R hR hT x t y u hx hy => ?_⟩
  obtain ⟨hl, hp⟩ := plusAt_juxt Cat K (hR.getElem?_mg he) (by omega) (by omega) hx.1 hy.1 hx.2 hy.2
  exact ⟨hp, hl⟩

end Steps

end SymPlGH.Paper.Section14Record
