module

public import SymPlGH.Paper.Section14RecordMoveWLPInvArity
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsRot

/-!
# The program after the move at an unshaded doubled leaf writes words of the listed letters (proof of Lemma 14.23)

The steps that write the content of the face beyond add to the program: the string of the dual of the items of a
rotation (`pushAll`), the letters of the bank wires of a juxtaposition, and the dual of the string `U` for a closing.
The items are nodes of the program, the bank wires have listed letters (a law of the kit), and the dual of a word of
the listed letters is one. So, when the program of the emitted vector writes words of the listed letters and the form
of the emitted vector has bank wires, the program after the move writes words of the listed letters, and the form of
the new content of the face beyond has bank wires (`wlpStep_programOn`, `wlpStep_formBanks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {Gen : NVal → Prop}

/-- The bank wires of the kit, read on the wire indices. -/
abbrev kbankW (K : RecordKit) : Bool → ℕ → Prop := fun s b => K.bank s (K.wire b)

/-- The wires of a form lie in the banks of their sides. -/
def FormBanks (K : RecordKit) (f : BVForm) : Prop := OptBank (kbankW K) true f.right ∧ OptBank (kbankW K) false f.left

/-- A record whose program refers backwards and writes words of the listed letters. -/
def ProgGood (letters : List ℕ) (ws : WordProgram) : Prop := Backward ws ∧ ProgAll (MagicBlocks.OnWord letters) ws

theorem optWires_mem {R L : Option ℕ} (hR : OptBank (kbankW K) true R) (hL : OptBank (kbankW K) false L) :
    ∀ b ∈ wlpOptWires R L, ∃ s, K.bank s (K.wire b) := by
  intro b hb
  simp only [wlpOptWires, List.mem_append, Option.mem_toList] at hb
  rcases hb with hb | hb
  · exact ⟨true, hR b hb⟩
  · exact ⟨false, hL b hb⟩

theorem progAll_wlpWireNodes {ws : WordProgram} (h : ProgAll (MagicBlocks.OnWord letters) ws) (l : List ℕ)
    (hl : ∀ b ∈ l, (K.wire b).1 ∈ letters) : ProgAll (MagicBlocks.OnWord letters) (ws ++ wlpWireNodes K l) := by
  intro p hp
  by_cases hold : p < ws.length
  · rw [WordProgram.word_append _ _ hold]; exact h p hold
  · have hp' : p - ws.length < l.length := by
      simp only [List.length_append, wlpWireNodes, List.length_map] at hp; omega
    rw [show p = ws.length + (p - ws.length) by omega, word_wireNodes ws l _ hp']
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact hl _ (by rw [List.getD_eq_getElem _ _ hp']; exact List.getElem_mem hp')

section Steps

variable (ops : KitFormOps K Kt letters (kbankW K) Gen)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)

/-- **The rotation step writes words of the listed letters and keeps the bank wires.** -/
theorem progOn_rotStep {s : Record} (hg : ProgGood letters s.program) (fm : BVForm) (l : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1 < s.program.length) (hf : FormBanks K fm) :
    ProgGood letters (wlpRotStep ops s fm l).1.program ∧ FormBanks K (wlpRotStep ops s fm l).2 := by
  cases l with
  | nil => exact ⟨hg, hf⟩
  | cons x l =>
    have hl' : ∀ y ∈ wlpDualPairs (x :: l), y.1 < s.program.length := fun y hy => by
      simp only [wlpDualPairs, List.mem_map, List.mem_reverse] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact hl z hz
    have hP := progAll_onWord_pushAll hg.1 hg.2 _ hl'
    obtain ⟨hB', -, hlt⟩ := wlpDualNode_spec hg.1 (x :: l) (List.cons_ne_nil _ _) hl
    have hQ : MagicBlocks.OnWord letters ((wlpDualNode s.program (x :: l)).2.word (wlpDualNode s.program (x :: l)).1) :=
      hP _ hlt
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show Backward ((Record.pushExprs _ _).program)
      rw [Record.pushExprs_program']; exact hB'
    · show ProgAll _ ((Record.pushExprs _ _).program)
      rw [Record.pushExprs_program']; exact hP
    · intro b hb
      simp only [wlpRotStep, rotateForm, Option.mem_def, Option.map_eq_some_iff] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact ops.rotWire_bank true _ a (hf.1 a ha) hQ
    · intro b hb
      simp only [wlpRotStep, rotateForm, Option.mem_def, Option.map_eq_some_iff] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      exact ops.rotWire_bank false _ a (hf.2 a ha) hQ

include hbl in
/-- **The juxtaposition step writes words of the listed letters and gathers bank wires.** -/
theorem progOn_juxtStep {s : Record} (hg : ProgGood letters s.program) (f₁ f₂ : BVForm) (h₁ : FormBanks K f₁)
    (h₂ : FormBanks K f₂) :
    ProgGood letters (wlpJuxtStep ops s f₁ f₂).1.program ∧ FormBanks K (wlpJuxtStep ops s f₁ f₂).2 := by
  have gR := ops.gather_bankR f₁.right f₁.left f₂.right f₂.left h₁.1 h₁.2 h₂.1 h₂.2
  have gL := ops.gather_bankL f₁.right f₁.left f₂.right f₂.left h₁.1 h₁.2 h₂.1 h₂.2
  have hW : ∀ b ∈ wlpOptWires (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
      (ops.gatherL f₁.right f₁.left f₂.right f₂.left) ++
      (wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left), (K.wire b).1 ∈ letters := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · obtain ⟨σ, hσ⟩ := optWires_mem gR gL b hb; exact hbl σ b hσ
    · obtain ⟨σ, hσ⟩ := optWires_mem h₁.1 h₁.2 b hb; exact hbl σ b hσ
    · obtain ⟨σ, hσ⟩ := optWires_mem h₂.1 h₂.2 b hb; exact hbl σ b hσ
  refine ⟨⟨?_, ?_⟩, gR, gL⟩
  · show Backward ((Record.pushExprs _ _).program)
    rw [Record.pushExprs_program']
    exact backward_append_letters hg.1 _ fun n hn => by
      simp only [wlpWireNodes, List.mem_map] at hn
      obtain ⟨b, -, rfl⟩ := hn
      exact ⟨_, _, rfl⟩
  · show ProgAll _ ((Record.pushExprs _ _).program)
    rw [Record.pushExprs_program']
    exact progAll_wlpWireNodes hg.2 _ hW

/-- **The closing step writes words of the listed letters and keeps the wires.** -/
theorem progOn_closeStep {s : Record} (hg : ProgGood letters s.program) (fm : BVForm) (pos : ℕ)
    (U : Option (ℕ × ℕ × Bool)) (hU : ∀ k p inv, U = some (k, p, inv) → p < s.program.length) (hf : FormBanks K fm) :
    ProgGood letters (wlpCloseStep s fm pos U).1.program ∧ FormBanks K (wlpCloseStep s fm pos U).2 := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact ⟨hg, hf⟩
  · have hp := hU k p inv rfl
    cases inv
    · refine ⟨⟨?_, ?_⟩, hf⟩
      · show Backward ((Record.pushExprs _ _).program)
        rw [Record.pushExprs_program']
        exact backwardS_snoc hg.1 (fun _ _ e => by cases e) (fun a e => by cases e; exact hp)
      · show ProgAll _ ((Record.pushExprs _ _).program)
        rw [Record.pushExprs_program']
        have e : (WordNode.dual p).read s.program.word = WordNode.dualWord (s.program.word p) := rfl
        exact hg.2.snoc (by rw [e]; exact onWord_dualWord (hg.2 p hp))
    · refine ⟨?_, hf⟩
      show ProgGood letters ((Record.pushExprs _ _).program)
      rw [Record.pushExprs_program']; exact hg

end Steps

section Content

variable (ops : KitFormOps K Kt letters (kbankW K) Gen) (hK : K.DetachedLocal)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)

include hK hbl in
/-- **The steps of the content of the face beyond write words of the listed letters**, and the form of the new
content has bank wires. -/
theorem wlpContent_progOn (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hlkG : ProgGood letters (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hρ : (r.wlpFρ d).node < r.exprs.length) (hρb : FormBanks K (r.wlpFρ d))
    (hE : (r.wlpFE lk d).node < (r.exprs ++ lk.exprs r d).length) (hEb : FormBanks K (r.wlpFE lk d))
    (hpre : ∀ it ∈ r.wlpPre d, it.node < r.program.length)
    (hsuf : ∀ it ∈ new ++ r.wlpSuf d U, it.node < (r.program ++ lk.prog r d).length)
    (hU : ∀ k p inv, U = some (k, p, inv) → p < r.program.length) :
    ProgGood letters (wlpContent ops lk r d U new).1.program ∧ FormBanks K (wlpContent ops lk r d U new).2 := by
  set s₀ : Record := r.wlpS₀ lk d
  have hg₀ : WlpGood s₀ := by
    refine ⟨hlkG.1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (show r.program.length ≤ (r.program ++ lk.prog r d).length by simp) e (hbelow e he)
    · exact hlkE e he
  have hs₀l : s₀.exprs.length = r.exprs.length + (lk.exprs r d).length := by simp [s₀]
  have hE' : (r.wlpFE lk d).node < s₀.exprs.length := by rw [hs₀l]; simpa using hE
  have hpre' : ∀ x ∈ (r.wlpPre d).map r.wlpItemPair, x.1 < s₀.program.length := fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    have := hpre it hit
    show it.node < (r.program ++ lk.prog r d).length
    simp only [List.length_append]; omega
  obtain ⟨g₁, l₁, -, n₁, -⟩ := wlpRotStep_val ops hK hg₀ (r.wlpFρ d) (by rw [hs₀l]; omega)
    ((r.wlpPre d).map r.wlpItemPair) hpre'
  have p₁ := progOn_rotStep ops (s := s₀) hlkG (r.wlpFρ d) _ hpre' hρb
  set x₁ := wlpRotStep ops s₀ (r.wlpFρ d) ((r.wlpPre d).map r.wlpItemPair)
  obtain ⟨g₂, -, -, n₂, -⟩ := wlpJuxtStep_val ops hK g₁ (r.wlpFE lk d) x₁.2 (by omega) n₁
  have p₂ := progOn_juxtStep ops hbl p₁.1 (r.wlpFE lk d) x₁.2 hEb p₁.2
  set x₂ := wlpJuxtStep ops x₁.1 (r.wlpFE lk d) x₁.2
  have hext₂ : ∃ m, x₂.1.program = r.program ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := (wlpRotStep_ext ops s₀ (r.wlpFρ d) _).trans (wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2)
    exact ⟨lk.prog r d ++ a, by rw [ha]; simp [s₀, List.append_assoc]⟩
  obtain ⟨m₂, hm₂⟩ := hext₂
  have hU₂ : ∀ k p inv, U = some (k, p, inv) → p < x₂.1.program.length :=
    fun k p inv hk => by have := hU k p inv hk; rw [hm₂, List.length_append]; omega
  have p₃ := progOn_closeStep (s := x₂.1) p₂.1 x₂.2 (itemsLetters s₀.program new) U hU₂ p₂.2
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have hext₃ : ∃ m, x₃.1.program = (r.program ++ lk.prog r d) ++ m := by
    obtain ⟨⟨a, ha⟩, -⟩ := ((wlpRotStep_ext ops s₀ (r.wlpFρ d) _).trans
      (wlpJuxtStep_ext ops x₁.1 (r.wlpFE lk d) x₁.2)).trans
      (wlpCloseStep_ext x₂.1 x₂.2 (itemsLetters s₀.program new) U)
    exact ⟨a, ha⟩
  obtain ⟨m₃, hm₃⟩ := hext₃
  exact progOn_rotStep ops p₃.1 x₃.2 _ (fun x hx => by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    have := hsuf it hit
    show it.node < _
    rw [hm₃, List.length_append]; omega) p₃.2

end Content

variable {ops : KitFormOps K Kt letters (kbankW K) Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- The program with the emitted vector writes words of the listed letters when the record's does and the new nodes
do. -/
theorem progGood_s₀ (hI : StageInv K letters r) (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkOn : ∀ p, r.program.length ≤ p → p < (r.program ++ lk.prog r d).length →
      MagicBlocks.OnWord letters ((r.program ++ lk.prog r d).word p)) :
    ProgGood letters (r.program ++ lk.prog r d) := by
  refine ⟨hlkB, fun p hp => ?_⟩
  by_cases hold : p < r.program.length
  · rw [WordProgram.word_append _ _ hold]; exact hI.programOn p hold
  · exact hlkOn p (by omega) hp

/-- **After the move the program writes words of the listed letters, and the form of the new content of the face
beyond has bank wires**, when the bank wires have listed letters, the program of the emitted vector writes words of
the listed letters, and the form of the emitted vector has bank wires. -/
theorem wlpStep_programOn (hK : K.DetachedLocal) (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d)) (hP : LeafForms r d) (hl : LeafRefsLaw lk r d)
    (hlkB : Backward (r.program ++ lk.prog r d))
    (hlkE : ∀ e ∈ lk.exprs r d, e.NodesBelow (r.program ++ lk.prog r d).length)
    (hlkOn : ∀ p, r.program.length ≤ p → p < (r.program ++ lk.prog r d).length →
      MagicBlocks.OnWord letters ((r.program ++ lk.prog r d).word p))
    (hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length)
    (hEb : FormBanks K (r.wlpFE lk d)) (h : wlpStep ops lk r d = some r') :
    (∀ p < r'.program.length, MagicBlocks.OnWord letters (r'.program.word p)) ∧
      ∃ x, r'.forms = (r.forms.filter fun h => !(decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2) ||
          decide (h.node = (r.faceWith d).2.2))) ++ [x] ∧ FormBanks K x := by
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, -, -, hforms⟩ := wlpStep_all h
  have hρb : FormBanks K (r.wlpFρ d) := hI.formsInBanks _ hP.beyondMem
  have hc := wlpContent_progOn ops hK hbl lk r d U (r.wlpNew lk d) hI.exprsBelow (progGood_s₀ hI hlkB hlkOn) hlkE
    (fρ_lt hI hP).1 hρb
    (by have := (wlpS₀_fE_free hI hF hP hl).1; simpa [wlpS₀_exprs] using this) hEb
    (wlpPre_lt hI hF.beyond.1) (wlpNewSuf_lt hI hF hro U) (hubSplit_U_lt hI hs)
  refine ⟨?_, _, hforms, hc.2⟩
  rw [hprog]
  exact hc.1.2

end SymPlGH.Paper.Section14Record
