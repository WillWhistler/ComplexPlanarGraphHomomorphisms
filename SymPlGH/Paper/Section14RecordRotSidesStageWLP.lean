module

public import SymPlGH.Paper.Section14RecordMoveWLPInvGood
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordMoveWLPStepAll
public import SymPlGH.Paper.Section14RecordMoveShadedFormsJuxt
public import SymPlGH.Paper.Section14RecordRotSidesStageWBMerge
public import SymPlGH.Paper.Section14RecordRotSidesWLP

/-!
# The term of the unshaded doubled leaf keeps the sides of the maps of the rotations (Lemma 14.11 on records)

The emission of the kit (`leafEmission`) rotates the form of the bigon past the items of its reading before `U`,
emits the vector, and rotates it past the dual of the exposed wire and the near side of `U`; the content of the face
beyond is rotated past the items before the far side of `U`, juxtaposed with the emitted vector, closed along `U` and
rotated past the new items and the items after `U` (`wlpContent`). Every rotation turns across the node written for
the dual of the string of items of the program, and every step keeps the program referring backwards, so the term
keeps the sides of the maps of the rotations (`wlpStep_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem wlpRotStep_mgGrow (hinv : ops.rotInv = true) (s : Record) (fm : BVForm) (l : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1 < s.program.length) (hB : Backward s.program) : MgGrow s (wlpRotStep ops s fm l).1 := by
  cases l with
  | nil => exact ⟨RotGrow.refl s, id⟩
  | cons y l =>
    obtain ⟨hB', ⟨mo, hmo⟩, -⟩ := wlpDualNode_spec hB (y :: l) (by simp) hl
    refine ⟨⟨⟨mo, ?_⟩, fun h => (wlpRotStep_rotSides ops hinv hB h fm (y :: l) hl).1⟩, fun _ => ?_⟩
    · show (Record.pushExprs _ _).program = _
      rw [Record.pushExprs_program]; exact hmo
    · show Backward (Record.pushExprs _ _).program
      rw [Record.pushExprs_program]; exact hB'

theorem wlpJuxtStep_mgGrow (s : Record) (f₁ f₂ : BVForm) : MgGrow s (wlpJuxtStep ops s f₁ f₂).1 := by
  unfold wlpJuxtStep
  dsimp only
  refine ⟨⟨⟨_, by rw [Record.pushExprs_program]⟩, fun h => rotSides_extend_plain h
    (by rw [Record.pushExprs_program]) (Record.pushExprs_exprs _ _) ?_⟩, fun hB => ?_⟩
  · intro e he tR tL j k
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp
    · simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
  · show Backward (Record.pushExprs _ _).program
    rw [Record.pushExprs_program]
    exact backward_append_letters_sb hB _ (fun n hn => by
      simp only [wlpWireNodes, List.mem_map] at hn
      obtain ⟨b, -, rfl⟩ := hn
      exact ⟨_, _, rfl⟩)

theorem wlpCloseStep_mgGrow (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool))
    (hU : ∀ k p inv, U = some (k, p, inv) → p < s.program.length) : MgGrow s (wlpCloseStep s fm pos U).1 := by
  cases U with
  | none => exact ⟨RotGrow.refl s, id⟩
  | some x =>
    obtain ⟨k, p, inv⟩ := x
    have hp := hU k p inv rfl
    have h₀ : MgGrow s (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
      split
      · exact ⟨RotGrow.refl s, id⟩
      · exact ⟨RotGrow.plain rfl (new := []) (by simp) (by simp), fun hB => backward_append_dual hB hp⟩
    refine h₀.trans ⟨pushExprs_rotGrow _ _ (by simp), fun hB => ?_⟩
    show Backward (Record.pushExprs _ _).program
    rw [Record.pushExprs_program]; exact hB

theorem backward_emitWords {ws : WordProgram} (hB : Backward ws) (m : ℕ) (o : Option ℕ) :
    Backward (ws ++ emitWords K ws.length m o) := by
  have h₁ : Backward (ws ++ [WordNode.letter (K.wire m).1 (K.wire m).2]) :=
    backward_append_letters_sb hB _ (fun n hn => by
      simp only [List.mem_singleton] at hn; exact ⟨_, _, hn⟩)
  have h₂ := backward_append_dual h₁ (p := ws.length) (by simp)
  have e : ws ++ emitWords K ws.length m o = (ws ++ [WordNode.letter (K.wire m).1 (K.wire m).2] ++
      [WordNode.dual ws.length]) ++ o.toList.map fun a => WordNode.letter (K.wire a).1 (K.wire a).2 := by
    simp [emitWords]
  rw [e]
  exact backward_append_letters_sb h₂ _ (fun n hn => by
    simp only [List.mem_map] at hn
    obtain ⟨a, -, rfl⟩ := hn
    exact ⟨_, _, rfl⟩)

theorem emitStep_mgGrow (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    MgGrow s (emitStep ops cT side s f).1 ∧
      (∀ m, f.sideWire side = some m → s.program.length + 2 ≤ (emitStep ops cT side s f).1.program.length) := by
  unfold emitStep
  split
  · exact ⟨⟨RotGrow.refl s, id⟩, fun m h => by simp_all⟩
  · next m hm =>
    refine ⟨⟨(RotGrow.plain rfl (new := []) (by simp) (by simp)).trans (pushExprs_rotGrow _ _ ?_), fun hB => ?_⟩,
      fun m' _ => ?_⟩
    · intro e he tR tL j k
      cases ho : f.sideWire !side with
      | none =>
        rw [ho] at he
        simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try split) <;> simp
      | some a =>
        rw [ho] at he
        simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try split) <;> simp
    · show Backward (Record.pushExprs _ _).program
      rw [Record.pushExprs_program]
      exact backward_emitWords hB m _
    · show _ ≤ (Record.pushExprs _ _).program.length
      rw [Record.pushExprs_program]
      simp [emitWords]

end Record

section Emission

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true)

include hinv in
/-- **The run of the emission keeps the sides of the maps of the rotations**, when the items of the reading of the
bigon before `U` and the near side of `U` lie on a program that refers backwards. -/
theorem leafRun_mgGrow (cT : ℕ → ℕ) (r : Record) (d : ℕ) (hB : Backward r.program)
    (hpre : ∀ it ∈ r.bigonPre d, it.node < r.program.length)
    (hU : ∀ it ∈ leafNear (r.leafU d), it.node < r.program.length) :
    Record.MgGrow r (r.leafRun ops cT d).1 ∧
      ∀ m, (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m →
        (r.leafAligned ops d).1.program.length + 1 < (r.leafRun ops cT d).1.program.length := by
  have g₁ := Record.wlpRotStep_mgGrow ops hinv r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
    (by intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hpre it hit) hB
  obtain ⟨g₂, hlen₂⟩ := Record.emitStep_mgGrow ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  have hB₂ := g₂.2 (g₁.2 hB)
  have hle₁ := g₁.1.length_le
  have hle₂ := g₂.1.length_le
  have g₃ := Record.wlpRotStep_mgGrow ops hinv
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
    (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1)) (by
      intro x hx
      unfold Record.emitMoved at hx
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · next hs =>
          simp only [List.mem_singleton] at hx
          subst hx
          simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hs
          obtain ⟨-, m, hm⟩ := hs
          have := hlen₂ m hm
          show _ < _
          omega
        · simp at hx
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        have := hU it hit
        have h1 : r.program.length ≤ (r.leafAligned ops d).1.program.length := hle₁
        show it.node < _
        omega) hB₂
  refine ⟨(g₁.trans g₂).trans g₃, fun m hm => ?_⟩
  have := hlen₂ m hm
  have := g₃.1.length_le
  show _ < (wlpRotStep ops _ _ _).1.program.length
  omega

end Emission

section Step

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true)

include hinv in
/-- **The term of the unshaded doubled leaf with the emission of the kit keeps the sides of the maps of the
rotations**, between the stages, at a record with the faces of the leaf. -/
theorem wlpStep_rotSides (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r r' : Record} {d : ℕ}
    (hI : StageInv K letters r) (hF : LeafFaces r d (r.leafU d)) (h : r.RotSides)
    (hstep : wlpStep ops (leafEmission ops cT dT) r d = some r') : r'.RotSides := by
  set lk := leafEmission ops cT dT
  have hU : ∀ it ∈ leafNear (r.leafU d), it.node < r.program.length := by
    intro it hit
    unfold Record.leafU at hit
    split at hit
    · next U cz th hs =>
      cases U with
      | none => simp [leafNear] at hit
      | some x =>
        obtain ⟨k, p, inv⟩ := x
        simp only [leafNear, List.mem_singleton] at hit
        subst hit
        exact hubSplit_U_lt hI hs k p inv rfl
    · simp [leafNear] at hit
  have hpre : ∀ it ∈ r.bigonPre d, it.node < r.program.length := by
    intro it hit
    unfold Record.bigonPre at hit
    split at hit
    · simp at hit
    · exact faceWith_items_lt hI hF.bigon.1 it
        (mem_flatten_of_reverse ((List.take_sublist _ _).subset hit))
  obtain ⟨g₀, hro₀⟩ := leafRun_mgGrow ops hinv cT r d hI.backward hpre hU
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d (by
    obtain ⟨⟨m, hm, -⟩, ⟨es, hes, -⟩⟩ := leafRun_grow ops cT r d
    exact ⟨⟨m, hm⟩, ⟨es, hes⟩⟩)
  set s₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d } with hs₀
  have hs₀R : s₀.RotSides := Record.rotSides_congr hp he (g₀.1.2 h)
  have hs₀B : Backward s₀.program := by rw [show s₀.program = _ from hp]; exact g₀.2 hI.backward
  have hs₀l : r.program.length ≤ s₀.program.length := by simp [hs₀]
  have hro : ∀ x, lk.readout r d = some x → x.2 < (r.program ++ lk.prog r d).length := by
    intro x hx
    simp only [lk, leafEmission, Option.map_eq_some_iff] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    have := hro₀ m hm
    show _ < s₀.program.length
    rw [show s₀.program = _ from hp]; exact this
  obtain ⟨U, cz, th, hs, -, -, -, -, hprog, hexprs, -⟩ := wlpStep_all hstep
  have hsuf := wlpNewSuf_lt hI hF hro U
  have hUp := hubSplit_U_lt hI hs
  -- the steps of the content of the face beyond
  have m₁ := Record.wlpRotStep_mgGrow ops hinv s₀ ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
      ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩) ((r.wlpPre d).map r.wlpItemPair) (by
    intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (wlpPre_lt hI hF.beyond.1 it hit) hs₀l) hs₀B
  set x₁ := wlpRotStep ops s₀ ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
      ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩) ((r.wlpPre d).map r.wlpItemPair)
  have m₂ := Record.wlpJuxtStep_mgGrow ops x₁.1 ((lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩) x₁.2
  set x₂ := wlpJuxtStep ops x₁.1 ((lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩) x₁.2
  have m₃ := Record.wlpCloseStep_mgGrow x₂.1 x₂.2 (itemsLetters s₀.program (r.wlpNew lk d)) U (fun k p inv hk =>
    lt_of_lt_of_le (hUp k p inv hk) (hs₀l.trans (m₁.trans m₂).1.length_le))
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program (r.wlpNew lk d)) U
  have m₄ := Record.wlpRotStep_mgGrow ops hinv x₃.1 x₃.2 ((r.wlpNew lk d ++ r.wlpSuf d U).map r.wlpItemPair) (by
    intro x hx; obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (hsuf it hit) ((m₁.trans m₂).trans m₃).1.length_le) (((m₁.trans m₂).trans m₃).2 hs₀B)
  have hall := ((m₁.trans m₂).trans m₃).trans m₄
  exact Record.rotSides_congr hprog hexprs (hall.1.2 hs₀R)

end Step

end SymPlGH.Paper.Section14Record
