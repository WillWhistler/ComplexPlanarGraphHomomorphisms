module

public import SymPlGH.Paper.Section14RecordMoveWLPInvGood

/-!
# The fixed tensors and maps after the move at an unshaded doubled leaf stand at the arity (proof of Lemma 14.23)

A fixed tensor or map of the kit stands at most at `K.arity` letters (`ArityAt`). Appending to a program whose nodes
the expressions refer to keeps the words of their legs. The steps that write the content of the face beyond add one
fixed map only: the gathering map of a juxtaposition, at most two wires against at most four, each on a single letter
of the program, so at most six letters (`KitFormOps.arity_six`). So after the move every fixed tensor or map stands at
the arity, when those of the emitted vector do (`wlpStep_fixedArity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The fixed tensors and maps of a list of nodes stand at the arity of the kit**, read on a program. -/
def ArityAt (K : RecordKit) (ws : WordProgram) (es : List ENode) : Prop :=
  ∀ e ∈ es, match e with
    | .fixed _ s g => (legWord ws s).length + (legWord ws g).length ≤ K.arity
    | .fixedMap _ s g => (legWord ws s).length + (legWord ws g).length ≤ K.arity
    | _ => True

variable {K : RecordKit}

theorem ArityAt.append {ws : WordProgram} {a b : List ENode} (ha : ArityAt K ws a) (hb : ArityAt K ws b) :
    ArityAt K ws (a ++ b) := fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

theorem legWord_append_below (ws more : WordProgram) {l : List ℕ} (hl : ∀ p ∈ l, p < ws.length) :
    legWord (ws ++ more) l = legWord ws l := by
  unfold legWord
  exact List.flatMap_congr fun p hp => WordProgram.word_append ws more (hl p hp)

/-- **Appending to the program keeps the arity** of nodes that refer to it. -/
theorem ArityAt.prog_ext {ws : WordProgram} {es : List ENode} (h : ArityAt K ws es)
    (hb : ∀ e ∈ es, e.NodesBelow ws.length) (more : WordProgram) : ArityAt K (ws ++ more) es := by
  intro e he
  have h₁ := h e he
  have h₂ := hb e he
  cases e with
  | fixed t s g =>
    simp only [ENode.NodesBelow] at h₂
    simp only at h₁ ⊢
    rw [legWord_append_below ws more h₂.1, legWord_append_below ws more h₂.2]; exact h₁
  | fixedMap t s g =>
    simp only [ENode.NodesBelow] at h₂
    simp only at h₁ ⊢
    rw [legWord_append_below ws more h₂.1, legWord_append_below ws more h₂.2]; exact h₁
  | _ => trivial

/-- A record whose program refers backwards, whose expressions refer to the program, and whose fixed nodes stand at
the arity. -/
def ArityGood (K : RecordKit) (s : Record) : Prop := WlpGood s ∧ ArityAt K s.program s.exprs

/-- A record extended by nodes standing at the arity, with its program extended, stands at the arity. -/
theorem arityAt_extend {s s' : Record} (hg : ArityGood K s) (hp : ∃ m, s'.program = s.program ++ m) {es : List ENode}
    (he : s'.exprs = s.exprs ++ es) (hes : ArityAt K s'.program es) : ArityAt K s'.program s'.exprs := by
  obtain ⟨m, hm⟩ := hp
  rw [he]
  refine ArityAt.append ?_ hes
  rw [hm]
  exact hg.2.prog_ext hg.1.2 m

theorem word_snoc_wlpi (ws : WordProgram) (n : WordNode ℕ ℕ) : (ws ++ [n]).word ws.length = n.read ws.word := by
  unfold WordProgram.word WordProgram.reads
  rw [WordProgram.readsFrom_append]
  show (WordProgram.readsFrom [] ws ++ [n.read fun i => (WordProgram.readsFrom [] ws).getD i []]).getD ws.length [] = _
  have hl : (WordProgram.readsFrom [] ws).length = ws.length := by
    rw [WordProgram.length_readsFrom]; simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

/-- The words of the letter nodes of wires. -/
theorem word_wireNodes (ws : WordProgram) : ∀ (l : List ℕ) (i : ℕ), i < l.length →
    (ws ++ wlpWireNodes K l).word (ws.length + i) = [K.wire (l.getD i 0)]
  | [], i, h => absurd h (by simp)
  | b :: l, 0, _ => by
    rw [show wlpWireNodes K (b :: l) = [WordNode.letter (K.wire b).1 (K.wire b).2] ++ wlpWireNodes K l from rfl,
      ← List.append_assoc, WordProgram.word_append _ _ (by simp), Nat.add_zero, word_snoc_wlpi]
    rfl
  | b :: l, i + 1, h => by
    rw [show wlpWireNodes K (b :: l) = [WordNode.letter (K.wire b).1 (K.wire b).2] ++ wlpWireNodes K l from rfl,
      ← List.append_assoc, show ws.length + (i + 1) = (ws ++ [WordNode.letter (K.wire b).1 (K.wire b).2]).length + i by
        simp; omega]
    rw [word_wireNodes _ l i (by simpa using h)]
    rfl

theorem legWord_wireNodes_length (ws : WordProgram) (l : List ℕ) (a n : ℕ) (h : a + n ≤ l.length) :
    (legWord (ws ++ wlpWireNodes K l) ((List.range n).map (ws.length + a + ·))).length = n := by
  unfold legWord
  rw [List.flatMap_map]
  have : ∀ i ∈ List.range n, ((ws ++ wlpWireNodes K l).word (ws.length + a + i)).length = 1 := by
    intro i hi
    rw [List.mem_range] at hi
    rw [Nat.add_assoc, word_wireNodes ws l (a + i) (by omega)]
    rfl
  rw [List.length_flatMap, List.map_congr_left this]
  simp

section Steps

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem wlpOptWires_length (R L : Option ℕ) : (wlpOptWires R L).length ≤ 2 := by
  cases R <;> cases L <;> simp [wlpOptWires]

theorem arity_rotStep {s : Record} (hg : ArityGood K s) (fm : BVForm) (l : List (ℕ × Bool)) :
    ArityAt K (wlpRotStep ops s fm l).1.program (wlpRotStep ops s fm l).1.exprs := by
  cases l with
  | nil => exact hg.2
  | cons x l =>
    refine arityAt_extend hg (wlpRotStep_ext ops s fm (x :: l)).1 (Record.pushExprs_exprs _ _) ?_
    intro e he
    simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · cases fm.right <;> trivial
    · cases fm.left <;> trivial
    all_goals trivial

theorem arity_juxtStep {s : Record} (hg : ArityGood K s) (f₁ f₂ : BVForm) :
    ArityAt K (wlpJuxtStep ops s f₁ f₂).1.program (wlpJuxtStep ops s f₁ f₂).1.exprs := by
  refine arityAt_extend hg (wlpJuxtStep_ext ops s f₁ f₂).1 (Record.pushExprs_exprs _ _) ?_
  intro e he
  simp only [juxtNodes, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · show (legWord (s.program ++ wlpWireNodes K _) _).length + (legWord (s.program ++ wlpWireNodes K _) _).length ≤ _
    have h₁ := wlpOptWires_length (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
      (ops.gatherL f₁.right f₁.left f₂.right f₂.left)
    have h₂ := wlpOptWires_length f₁.right f₁.left
    have h₃ := wlpOptWires_length f₂.right f₂.left
    have h6 := ops.arity_six
    rw [show (List.range (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
        (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + ·) =
        (List.range (wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
        (ops.gatherL f₁.right f₁.left f₂.right f₂.left)).length).map (s.program.length + 0 + ·) by simp,
      legWord_wireNodes_length, legWord_wireNodes_length]
    · simp only [List.length_append] at *; omega
    · simp
    · simp
  all_goals trivial

theorem arity_closeStep {s : Record} (hg : ArityGood K s) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    ArityAt K (wlpCloseStep s fm pos U).1.program (wlpCloseStep s fm pos U).1.exprs := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact hg.2
  · cases inv <;>
    · refine arityAt_extend hg (wlpCloseStep_ext s fm pos _).1 (Record.pushExprs_exprs _ _) ?_
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial

variable (hK : K.DetachedLocal)

include hK in
/-- **The steps of the content of the face beyond keep the fixed nodes at the arity.** -/
theorem wlpContent_arity (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hA : ArityAt K r.program r.exprs) (hlkA : ArityAt K (r.program ++ lk.prog r d) (lk.exprs r d))
    (hρ : (r.wlpFρ d).node < r.exprs.length)
    (hE : (r.wlpFE lk d).node < (r.exprs ++ lk.exprs r d).length)
    (hpre : ∀ it ∈ r.wlpPre d, it.node < r.program.length)
    (hU : ∀ k p inv, U = some (k, p, inv) → p < r.program.length) :
    ArityAt K (wlpContent ops lk r d U new).1.program (wlpContent ops lk r d U new).1.exprs := by
  set s₀ : Record := r.wlpS₀ lk d
  have hg₀ : WlpGood s₀ := by
    refine ⟨hlkB, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (show r.program.length ≤ (r.program ++ lk.prog r d).length by simp) e (hbelow e he)
    · exact hlkE e he
  have hA₀ : ArityGood K s₀ := ⟨hg₀, (hA.prog_ext hbelow (lk.prog r d)).append hlkA⟩
  have hs₀l : s₀.exprs.length = r.exprs.length + (lk.exprs r d).length := by simp [s₀]
  have hE' : (r.wlpFE lk d).node < s₀.exprs.length := by rw [hs₀l]; simpa using hE
  obtain ⟨g₁, l₁, -, n₁, -⟩ := wlpRotStep_val ops hK hg₀ (r.wlpFρ d) (by rw [hs₀l]; omega)
    ((r.wlpPre d).map r.wlpItemPair) fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := hpre it hit
      show it.node < (r.program ++ lk.prog r d).length
      simp only [List.length_append]; omega
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  have a₁ : ArityGood K x₁.1 := ⟨g₁, arity_rotStep ops hA₀ _ _⟩
  obtain ⟨g₂, -, -, n₂, -⟩ := wlpJuxtStep_val ops hK g₁ (r.wlpFE lk d) x₁.2 (by omega) n₁
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  have a₂ : ArityGood K x₂.1 := ⟨g₂, arity_juxtStep ops a₁ _ _⟩
  have hext₂ : ∃ m, x₂.1.program = r.program ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := (wlpRotStep_ext ops s₀ (r.wlpFρ d) _).trans (wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2)
    exact ⟨lk.prog r d ++ a, by rw [ha]; simp [s₀, List.append_assoc]⟩
  obtain ⟨m₂, hm₂⟩ := hext₂
  obtain ⟨g₃, -, -, -, -⟩ := wlpCloseStep_val hK g₂ x₂.2 n₂ (itemsLetters s₀.program new) U
    fun k p inv hk => by have := hU k p inv hk; rw [hm₂, List.length_append]; omega
  have a₃ : ArityGood K (wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U).1 :=
    ⟨g₃, arity_closeStep a₂ _ _ _⟩
  exact arity_rotStep ops a₃ _ _

end Steps

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- **After the move every fixed tensor or map stands at the arity of the kit**, when those of the emitted vector do. -/
theorem wlpStep_fixedArity (hK : K.DetachedLocal) (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d))
    (hP : LeafForms r d) (hl : LeafRefsLaw lk r d) (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hlkA : ArityAt K (r.program ++ lk.prog r d) (lk.exprs r d))
    (h : wlpStep ops lk r d = some r') :
    ∀ e ∈ r'.exprs, match e with
      | .fixed _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | .fixedMap _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | _ => True := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, -⟩ := wlpStep_all h
  have hA := wlpContent_arity ops hK lk r d U (r.wlpNew lk d) hI.exprsBelow hlkB hlkE hI.fixedArity hlkA
    (fρ_lt hI hP).1
    (by have := (wlpS₀_fE_free hI hF hP hl).1; simpa [wlpS₀_exprs] using this)
    (wlpPre_lt hI hF.beyond.1) (hubSplit_U_lt hI hs)
  rw [hprog, hexprs]
  exact hA

end SymPlGH.Paper.Section14Record
