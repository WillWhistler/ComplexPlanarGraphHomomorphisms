module

public import SymPlGH.Paper.Section14RecordMoveSizeForms
public import SymPlGH.Paper.Section14RecordMoveWLPBudget
public import SymPlGH.Paper.Section14RecordMoveWLPMembers

/-!
# The numbers written by the steps of the unshaded doubled leaf (proof of Lemma 14.23)

The steps on the contents of the faces at an unshaded doubled leaf grow the records (`Grows`) with new nodes of the
expressions of free numbers at most `X` and no detached tree: a rotation across the items `l` (`wlpRotStep`) when
`|l| 2^L ≤ X` (its letters are at most `|l| 2^L` for a program of `L` nodes), the juxtaposition (`wlpJuxtStep`) when
the labels and scalars of the gathering maps are at most `X`, the closing along `U` (`wlpCloseStep`) at a letter at
most `X`, and the emission (`emitStep`) when its fixed scalar and labels are at most `X`. So do the run of the emission
(`leafRun_grows`) and the content of the face beyond (`wlpContent_grows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Letters -/

theorem crossWord_length_le_pow (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (crossWord ws p inv).length ≤ 2 ^ ws.length := by
  unfold crossWord
  split
  · rw [SymPlGH.Record.Direct.length_dualWord]; exact word_length_le_pow ws p
  · exact word_length_le_pow ws p

theorem itemsString_length_le (ws : WordProgram) : ∀ l : List (ℕ × Bool),
    (itemsString ws l).length ≤ l.length * 2 ^ ws.length
  | [] => by simp [itemsString]
  | x :: l => by
    have h₁ := itemsString_length_le ws l
    have h₂ := crossWord_length_le_pow ws x.1 x.2
    simp only [itemsString, List.flatMap_cons, List.length_append, List.length_cons] at h₁ ⊢
    rw [Nat.succ_mul]
    omega

theorem itemsLetters_le (ws : WordProgram) : ∀ l : List RItem, itemsLetters ws l ≤ l.length * 2 ^ ws.length
  | [] => by simp [itemsLetters]
  | it :: l => by
    have h₁ := itemsLetters_le ws l
    have h₂ := word_length_le_pow ws it.node
    simp only [itemsLetters, List.map_cons, List.sum_cons, List.length_cons] at h₁ ⊢
    rw [Nat.succ_mul]
    omega

theorem pow_le_pow_of_le' {L L' : ℕ} (h : L ≤ L') : 2 ^ L ≤ 2 ^ L' := Nat.pow_le_pow_right (by norm_num) h

/-! ## The steps -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {X A L : ℕ}

theorem wlpRotStep_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (s : Record) (fm : BVForm) (l : List (ℕ × Bool)) (hl : l.length * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) s (wlpRotStep ops s fm l).1 := by
  cases l with
  | nil => exact Grows.refl L _ s
  | cons x l =>
    obtain ⟨m, hm⟩ := pushAll_ext s.program (wlpDualPairs (x :: l))
    have h₀ : Grows L (ENode.SizeOK X A) s { s with program := (wlpDualNode s.program (x :: l)).2 } := by
      have : (wlpDualNode s.program (x :: l)).2 = s.program ++ m := hm
      rw [this]
      exact Grows.push_program s m
    refine h₀.trans (Grows.pushExprs _ fun hL => rotateNodes_sizeOK ops hW hR _ _ _ _ ?_)
    have hL' : s.program.length ≤ L := by
      have : (wlpDualNode s.program (x :: l)).2 = s.program ++ m := hm
      simp only [this, List.length_append] at hL
      omega
    exact (itemsString_length_le s.program (x :: l)).trans
      ((Nat.mul_le_mul_left _ (pow_le_pow_of_le' hL')).trans hl)

theorem wlpJuxtStep_grows (s : Record) (f₁ f₂ : BVForm)
    (hT : ops.gatherTag f₁.right f₁.left f₂.right f₂.left ≤ X)
    (hC : ops.gatherConst f₁.right f₁.left f₂.right f₂.left ≤ X) :
    Grows L (ENode.SizeOK X A) s (wlpJuxtStep ops s f₁ f₂).1 := by
  refine (Grows.push_program s _).trans (Grows.pushExprs _ fun _ e he => ?_)
  simp only [juxtNodes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [ENode.FreeLe, hT, hC], fun t w h => by simp at h⟩

theorem wlpCloseStep_grows (s : Record) (fm : BVForm) (pos : ℕ) (hpos : s.program.length ≤ L → pos ≤ X) :
    ∀ U : Option (ℕ × ℕ × Bool), Grows L (ENode.SizeOK X A) s (wlpCloseStep s fm pos U).1
  | none => Grows.refl L _ s
  | some (_, p, inv) => by
    have h₀ : Grows L (ENode.SizeOK X A) s
        (if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)) := by
      split
      · exact Grows.refl L _ s
      · exact Grows.push_program s _
    refine h₀.trans (Grows.pushExprs _ fun hL e he => ?_)
    have hs : s.program.length ≤ L := le_trans h₀.program_length_le hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by simp [ENode.FreeLe, hpos hs], fun t w h => by simp at h⟩

theorem emitStep_grows (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm)
    (hc : ∀ m ∈ f.sideWire side, cT m ≤ X)
    (hb : ∀ a ∈ f.sideWire !side, ops.baseTag a ≤ X ∧ ops.holdTag (!side) a ≤ X)
    (hu : ops.unitTag ≤ X) (h1 : 1 ≤ X) : Grows L (ENode.SizeOK X A) s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact Grows.refl L _ s
  · next m hm =>
    refine (Grows.push_program s _).trans (Grows.pushExprs _ fun _ e he => ?_)
    have hcm := hc m (by rw [hm]; rfl)
    rcases ho : f.sideWire !side with _ | a
    · rw [ho] at he
      cases side <;>
      · simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false,
          ite_true] at he
        repeat' (obtain rfl | he := he)
        all_goals (try subst he)
        all_goals exact ⟨by simp [ENode.FreeLe, hcm, hu, h1], fun t w h => by simp at h⟩
    · rw [ho] at he
      have hba := hb a (by rw [ho]; rfl)
      cases side <;>
      · simp only [Bool.not_false, Bool.not_true] at hba
        simp only [emitNodes, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false,
          ite_true] at he
        repeat' (obtain rfl | he := he)
        all_goals (try subst he)
        all_goals exact ⟨by simp [ENode.FreeLe, hcm, hba.1, hba.2, h1], fun t w h => by simp at h⟩

/-! ## The wires of the forms -/

theorem wlpRotStep_wiresLe {Z : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Z) (s : Record) (fm : BVForm)
    (hf : fm.WiresLe Z) : ∀ l : List (ℕ × Bool), (wlpRotStep ops s fm l).2.WiresLe Z
  | [] => hf
  | _ :: _ => by
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;>
    · simp only [wlpRotStep, rotateForm, Option.mem_def, Option.map_eq_some_iff] at hw
      obtain ⟨b, -, rfl⟩ := hw
      exact hW _ _ _

/-! ## The run of the emission and the content of the face beyond -/

/-- **The run of the emission grows the record**, when the letters of the items before `U` are within `X`, and the
fixed scalar and the labels of the emission of the aligned form are at most `X`. -/
theorem leafRun_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (cT : ℕ → ℕ) (r : Record) (d : ℕ) (hpre : (r.bigonPre d).length * 2 ^ L ≤ X) (h2 : 2 * 2 ^ L ≤ X)
    (hc : ∀ m ∈ (r.leafAligned ops d).2.sideWire (r.hubSide d), cT m ≤ X)
    (hb : ∀ a ∈ (r.leafAligned ops d).2.sideWire !(r.hubSide d),
      ops.baseTag a ≤ X ∧ ops.holdTag (!(r.hubSide d)) a ≤ X)
    (hu : ops.unitTag ≤ X) (h1 : 1 ≤ X) : Grows L (ENode.SizeOK X A) r (r.leafRun ops cT d).1 := by
  unfold Record.leafRun
  have g₁ : Grows L (ENode.SizeOK X A) r (r.leafAligned ops d).1 :=
    wlpRotStep_grows ops hW hR r _ _ (by simpa using hpre)
  have g₂ := emitStep_grows (A := A) (L := L) ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
    hc hb hu h1
  refine g₁.trans (g₂.trans (wlpRotStep_grows ops hW hR _ _ _ ?_))
  exact (Nat.mul_le_mul_right _ (Record.emitMoved_length _ _ _ _ _)).trans h2

/-- **The content of the face beyond grows the record**, after the program and the expressions of the emission, when
the wires of the stored forms and of the emitted form are at most `Z`. -/
theorem wlpContent_grows {Z : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem)
    (hforms : ∀ g ∈ r.forms, g.WiresLe Z) (hE : ∀ g ∈ lk.forms r d, g.WiresLe Z)
    (hlk : (r.program ++ lk.prog r d).length ≤ L → ∀ e ∈ lk.exprs r d, e.SizeOK X A)
    (hpre : (r.wlpPre d).length * 2 ^ L ≤ X) (hnew : (new.length + (r.wlpSuf d U).length) * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (wlpContent ops lk r d U new).1 := by
  unfold wlpContent
  dsimp only
  set s₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d } with hs₀
  have g₀ : Grows L (ENode.SizeOK X A) r s₀ :=
    ⟨⟨lk.prog r d, rfl⟩, le_rfl, lk.exprs r d, rfl, hlk⟩
  set fρ := (r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
    ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩
  have wρ : fρ.WiresLe Z := find_getD_wiresLe hforms _ _
  set fE := (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩
  have wE : fE.WiresLe Z := by
    rcases h : lk.forms r d with _ | ⟨g, gs⟩
    · simp only [fE, h, List.getLastD_nil]; exact wiresLe_none Z _ 0
    · simp only [fE, h, List.getLastD_eq_getLast?, List.getLast?_cons, Option.getD_some]
      refine hE _ ?_
      rw [h]
      rcases e : gs.getLast? with _ | g'
      · simp
      · simp only [Option.getD_some]; exact List.mem_cons_of_mem _ (List.mem_of_getLast? e)
  have g₁ := wlpRotStep_grows (A := A) ops hW hR s₀ fρ ((r.wlpPre d).map r.wlpItemPair) (by simpa using hpre)
  set x₁ := wlpRotStep ops s₀ fρ ((r.wlpPre d).map r.wlpItemPair)
  have w₁ : x₁.2.WiresLe Z := wlpRotStep_wiresLe ops hWZ s₀ fρ wρ _
  have g₂ := wlpJuxtStep_grows (A := A) (L := L) ops x₁.1 fE x₁.2 (hT _ _ _ _ wE.1 wE.2 w₁.1 w₁.2) (hC _ _ _ _)
  set x₂ := wlpJuxtStep ops x₁.1 fE x₁.2
  have g₃ := wlpCloseStep_grows (A := A) x₂.1 x₂.2 (itemsLetters s₀.program new) (fun hL => by
    have h₁ : s₀.program.length ≤ L := le_trans (g₁.trans g₂).program_length_le hL
    exact (itemsLetters_le _ new).trans ((Nat.mul_le_mul_left _ (pow_le_pow_of_le' h₁)).trans
      (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hnew))) U
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have g₄ := wlpRotStep_grows (A := A) ops hW hR x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
    (by simpa using hnew)
  exact g₀.trans (g₁.trans (g₂.trans (g₃.trans g₄)))

end SymPlGH.Paper.Section14Record
