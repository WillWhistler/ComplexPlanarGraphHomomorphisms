module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeOccBack

/-!
# The steps of a merged content after the juxtaposition (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

A content written from the juxtaposition of two contents by a row of steps, each an optional rotation (`rotO`) then
an optional closing (`closeO`) of the crossing of a key by a node (`MgStep`): the shaded bigon rotates its merged
content item by item and closes it at each removed crossing. Through the row (`mgRunE`) the letters go back step by
step (`mgRunBack`), the ports and the lists read at the letters of the target move with them (`mgRunPorts`,
`mgRunL`), and the leaves of the old content move by `mgRunShift`. The runs (`RunRep`), the markers (`MarkRep`), the
target, the old occurrences at the target (`BackRep`) and the inherited occurrences (`FreshRep`) pass through the
row, and a port that no closing closes keeps its letters (`mgRun_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A step of a content after the juxtaposition**: an optional rotation, then an optional closing of the crossing
of the key `key` by the node `node`. -/
structure MgStep where
  rot : Option (List (ℕ × Bool) × List (ℕ × Bool))
  close : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))
  key : ℕ
  node : ℕ

namespace MgStep

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The content after the step. -/
def exp (s : MgStep) (x : CExpr P.R.signature) : CExpr P.R.signature := Cat.closeO ws s.close (Cat.rotO ws s.rot x)

/-- The letter of the content that a letter after the step goes back to. -/
def back (s : MgStep) (x : CExpr P.R.signature) : ℕ × ℕ → ℕ × ℕ :=
  Cat.rotOBack ws s.rot x ∘ Cat.closeOBack ws s.close (Cat.rotO ws s.rot x)

/-- The ports of the target after the step. -/
def ports (s : MgStep) (W : List (ℕ × Bool)) : List (ℕ × Bool) := closeOPorts s.close (rotOPorts s.rot W)

/-- A list read at the letters of the target, after the step. -/
def list {α : Type} (s : MgStep) (l : List α) : List α :=
  closeOTgt Cat ws s.close (l.rotate (Cat.rotOLen ws s.rot))

/-- The leaves before the content, after the step. -/
def shift (s : MgStep) : ℕ := Cat.rotOShift ws s.rot

/-- The step reads the ports `W`. -/
def Fits (s : MgStep) (W : List (ℕ × Bool)) : Prop :=
  RotFits s.rot W ∧ CloseFits (Cat := Cat) (ws := ws) s.close (rotOPorts s.rot W)

/-- The closed pairs of the step, carried by `β`. -/
def cut (s : MgStep) (x : CExpr P.R.signature) (β : ℕ × ℕ → WPos) : List (WPos × WPos) :=
  closeOCut Cat ws s.close (Cat.rotO ws s.rot x) (β ∘ Cat.rotOBack ws s.rot x)

/-- The step closes the key `κ`. -/
def Closes (s : MgStep) (κ : ℕ) : Prop := (∃ t, s.close = some t) ∧ s.key = κ

end MgStep

section Run

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The content after a row of steps.** -/
def mgRunE : List MgStep → CExpr P.R.signature → CExpr P.R.signature
  | [], x => x
  | s :: ss, x => mgRunE ss (s.exp Cat ws x)

/-- **The letter of the content that a letter after a row of steps goes back to.** -/
def mgRunBack : List MgStep → CExpr P.R.signature → ℕ × ℕ → ℕ × ℕ
  | [], _ => id
  | s :: ss, x => s.back Cat ws x ∘ mgRunBack ss (s.exp Cat ws x)

/-- The ports of the target after a row of steps. -/
def mgRunPorts : List MgStep → List (ℕ × Bool) → List (ℕ × Bool)
  | [], W => W
  | s :: ss, W => mgRunPorts ss (s.ports W)

/-- A list read at the letters of the target, after a row of steps. -/
def mgRunL {α : Type} : List MgStep → List α → List α
  | [], l => l
  | s :: ss, l => mgRunL ss (s.list Cat ws l)

/-- The leaves before the content, after a row of steps. -/
def mgRunShift : List MgStep → ℕ
  | [] => 0
  | s :: ss => s.shift Cat ws + mgRunShift ss

/-- Every step of the row reads the ports before it. -/
def MgRunFits : List MgStep → List (ℕ × Bool) → Prop
  | [], _ => True
  | s :: ss, W => s.Fits Cat ws W ∧ MgRunFits ss (s.ports W)

/-- The closed pairs of a row of steps, carried by `β`. -/
def mgRunCut : List MgStep → CExpr P.R.signature → (ℕ × ℕ → WPos) → List (WPos × WPos)
  | [], _, _ => []
  | s :: ss, x, β => s.cut Cat ws x β ++ mgRunCut ss (s.exp Cat ws x) (β ∘ s.back Cat ws x)

end Run

/-- **The keys closed by a row of steps.** -/
def mgRunGone (ss : List MgStep) (κ : ℕ) : Prop := ∃ s ∈ ss, s.Closes κ

/-- **The places of the closed sides** through a row of steps: at each closing, the letters of the reading are those
of items with the near side and then the far side of the crossing of its key by its node next to each other, the
closing reading the letters before them and then those of the two sides. -/
def MgRunRegions {P : PlusData} (Cat : PlusCatalogue P) (r : Record) : List MgStep → List (ℕ × ℕ × ℕ) → Prop
  | [], _ => True
  | s :: ss, S => (∀ t, s.close = some t → ∃ X₁ X₂ : List RItem, (s.key, s.node) ∈ Record.crossingItems r ∧
        S.rotate (Cat.rotOLen r.program s.rot) =
          Record.itemSlots Cat r (X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂) ∧
        Cat.pLen r.program t.1 = (Record.itemSlots Cat r X₁).length ∧
        2 * Cat.plen r.program t.2.1 =
          (Record.itemSlots Cat r [⟨s.key, some false, s.node⟩, ⟨s.key, some true, s.node⟩]).length) ∧
      MgRunRegions Cat r ss (s.list Cat r.program S)

section Lemmas

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## Rows -/

theorem mgRunE_append (ss ss' : List MgStep) (x : CExpr P.R.signature) :
    mgRunE Cat ws (ss ++ ss') x = mgRunE Cat ws ss' (mgRunE Cat ws ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem mgRunBack_append (ss ss' : List MgStep) (x : CExpr P.R.signature) :
    mgRunBack Cat ws (ss ++ ss') x = mgRunBack Cat ws ss x ∘ mgRunBack Cat ws ss' (mgRunE Cat ws ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    show s.back Cat ws x ∘ mgRunBack Cat ws (ss ++ ss') (s.exp Cat ws x) = _
    rw [ih]; rfl

theorem mgRunPorts_append (ss ss' : List MgStep) (W : List (ℕ × Bool)) :
    mgRunPorts (ss ++ ss') W = mgRunPorts ss' (mgRunPorts ss W) := by
  induction ss generalizing W with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem mgRunL_append {α : Type} (ss ss' : List MgStep) (l : List α) :
    mgRunL Cat ws (ss ++ ss') l = mgRunL Cat ws ss' (mgRunL Cat ws ss l) := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem mgRunShift_append (ss ss' : List MgStep) :
    mgRunShift Cat ws (ss ++ ss') = mgRunShift Cat ws ss + mgRunShift Cat ws ss' := by
  induction ss with
  | nil => simp [mgRunShift]
  | cons s ss ih => simp only [List.cons_append, mgRunShift, ih]; omega

theorem mgRunFits_append {ss ss' : List MgStep} {W : List (ℕ × Bool)} (h : MgRunFits Cat ws (ss ++ ss') W) :
    MgRunFits Cat ws ss W ∧ MgRunFits Cat ws ss' (mgRunPorts ss W) := by
  induction ss generalizing W with
  | nil => exact ⟨trivial, h⟩
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨⟨h1, h3⟩, h4⟩

theorem mgRunCut_append (ss ss' : List MgStep) (x : CExpr P.R.signature) (β : ℕ × ℕ → WPos) :
    mgRunCut Cat ws (ss ++ ss') x β =
      mgRunCut Cat ws ss x β ++ mgRunCut Cat ws ss' (mgRunE Cat ws ss x) (β ∘ mgRunBack Cat ws ss x) := by
  induction ss generalizing x β with
  | nil => simp [mgRunCut, mgRunE, mgRunBack]
  | cons s ss ih =>
    simp only [List.cons_append, mgRunCut, ih, List.append_assoc]
    rfl

theorem mgRunRegions_append {r : Record} {ss ss' : List MgStep} {S : List (ℕ × ℕ × ℕ)}
    (h : MgRunRegions Cat r (ss ++ ss') S) :
    MgRunRegions Cat r ss S ∧ MgRunRegions Cat r ss' (mgRunL Cat r.program ss S) := by
  induction ss generalizing S with
  | nil => exact ⟨trivial, h⟩
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨⟨h1, h3⟩, h4⟩

theorem mgRunGone_cons {s : MgStep} {ss : List MgStep} {κ : ℕ} :
    mgRunGone (s :: ss) κ ↔ s.Closes κ ∨ mgRunGone ss κ := by
  simp [mgRunGone]

theorem mgRunGone_append {ss ss' : List MgStep} {κ : ℕ} :
    mgRunGone (ss ++ ss') κ ↔ mgRunGone ss κ ∨ mgRunGone ss' κ := by
  simp only [mgRunGone, List.mem_append]
  constructor
  · rintro ⟨s, hs | hs, h⟩
    · exact .inl ⟨s, hs, h⟩
    · exact .inr ⟨s, hs, h⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, .inl hs, h⟩
    · exact ⟨s, .inr hs, h⟩

/-! ## Lists read at the letters -/

theorem MgStep.list_map {α β : Type} (s : MgStep) (f : α → β) (l : List α) :
    (s.list Cat ws l).map f = s.list Cat ws (l.map f) := by
  unfold MgStep.list
  cases s.close with
  | none => simp [closeOTgt, List.map_rotate]
  | some t => simp [closeOTgt, List.map_rotate, List.map_take, List.map_drop]

theorem mgRunL_map {α β : Type} (ss : List MgStep) (f : α → β) (l : List α) :
    (mgRunL Cat ws ss l).map f = mgRunL Cat ws ss (l.map f) := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih => simp only [mgRunL]; rw [ih, MgStep.list_map]

theorem MgStep.mem_list {α : Type} {s : MgStep} {l : List α} {z : α} (h : z ∈ s.list Cat ws l) : z ∈ l :=
  List.mem_rotate.mp (mem_of_mem_closeOTgt h)

theorem mem_mgRunL {α : Type} : ∀ {ss : List MgStep} {l : List α} {z : α}, z ∈ mgRunL Cat ws ss l → z ∈ l
  | [], _, _, h => h
  | _ :: _, _, _, h => MgStep.mem_list (mem_mgRunL h)

theorem MgStep.nodup_list {α : Type} {s : MgStep} {l : List α} (h : l.Nodup) : (s.list Cat ws l).Nodup := by
  unfold MgStep.list
  exact ((List.rotate_perm _ _).nodup_iff.mpr h).sublist (closeOTgt_sublist s.close _)

theorem nodup_mgRunL {α : Type} : ∀ {ss : List MgStep} {l : List α}, l.Nodup → (mgRunL Cat ws ss l).Nodup
  | [], _, h => h
  | _ :: ss, _, h => nodup_mgRunL (ss := ss) (MgStep.nodup_list h)

theorem length_closeOTgt_any {α : Type} {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}
    {W : List (ℕ × Bool)} {T : List α} (hf : CloseFits (Cat := Cat) (ws := ws) o W) (hT : T.length = Cat.pLen ws W) :
    (closeOTgt Cat ws o T).length = Cat.pLen ws (closeOPorts o W) := by
  cases o with
  | none => exact hT
  | some t =>
    obtain ⟨M, hWM, hM⟩ := hf _ rfl
    simp only [closeOTgt, closeOPorts, List.length_append, List.length_take, List.length_drop]
    rw [hT, hWM, pLen_append, pLen_append, pLen_append]
    omega

theorem MgStep.length_list {α : Type} {s : MgStep} {W : List (ℕ × Bool)} {l : List α} (hf : s.Fits Cat ws W)
    (hl : l.length = Cat.pLen ws W) : (s.list Cat ws l).length = Cat.pLen ws (s.ports W) := by
  unfold MgStep.list MgStep.ports
  refine length_closeOTgt_any hf.2 ?_
  rw [List.length_rotate, hl, pLen_rotOPorts hf.1]

theorem length_mgRunL {α : Type} : ∀ {ss : List MgStep} {W : List (ℕ × Bool)} {l : List α},
    MgRunFits Cat ws ss W → l.length = Cat.pLen ws W → (mgRunL Cat ws ss l).length = Cat.pLen ws (mgRunPorts ss W)
  | [], _, _, _, hl => hl
  | _ :: ss, _, _, hf, hl => length_mgRunL (ss := ss) hf.2 (MgStep.length_list hf.1 hl)

/-! ## The expressions -/

variable {x : CExpr P.R.signature} {W : List (ℕ × Bool)}

theorem MgStep.stepState {s : MgStep} (h : StepState (Cat := Cat) (ws := ws) x W) (hf : s.Fits Cat ws W) :
    StepState (Cat := Cat) (ws := ws) (s.exp Cat ws x) (s.ports W) :=
  (h.rotO hf.1).closeO hf.2

theorem mgRun_stepState : ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)},
    StepState (Cat := Cat) (ws := ws) x W → MgRunFits Cat ws ss W →
    StepState (Cat := Cat) (ws := ws) (mgRunE Cat ws ss x) (mgRunPorts ss W)
  | [], _, _, h, _ => h
  | _ :: ss, _, _, h, hf => mgRun_stepState (ss := ss) (MgStep.stepState h hf.1) hf.2

theorem MgStep.runRep {s : MgStep} {R : WPos → WPos → Prop} {Dom L : WPos → Prop} {β : ℕ × ℕ → WPos}
    (h : RunRep Cat ws x R Dom L β) (hs : StepState (Cat := Cat) (ws := ws) x W) (hf : s.Fits Cat ws W) :
    RunRep Cat ws (s.exp Cat ws x) (fun a b => R a b ∨ (a, b) ∈ s.cut Cat ws x β) Dom L (β ∘ s.back Cat ws x) :=
  (h.rotO' hs hf.1).closeO' (hs.rotO hf.1) hf.2

/-- **The runs pass through a row of steps**, the closed pairs of the row added. -/
theorem mgRun_runRep : ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)}
    {R : WPos → WPos → Prop} {Dom L : WPos → Prop} {β : ℕ × ℕ → WPos},
    RunRep Cat ws x R Dom L β → StepState (Cat := Cat) (ws := ws) x W → MgRunFits Cat ws ss W →
    RunRep Cat ws (mgRunE Cat ws ss x) (fun a b => R a b ∨ (a, b) ∈ mgRunCut Cat ws ss x β) Dom L
      (β ∘ mgRunBack Cat ws ss x)
  | [], _, _, _, _, _, _, h, _, _ => h.congrRel fun a b => by simp [mgRunCut]
  | s :: ss, x, W, R, Dom, L, β, h, hs, hf => by
    have h1 := mgRun_runRep (ss := ss) (MgStep.runRep h hs hf.1) (MgStep.stepState hs hf.1) hf.2
    refine h1.congrRel fun a b => ?_
    simp only [mgRunCut, List.mem_append, or_assoc]

theorem mgRun_markRep {OM : WPos → ℕ → Prop} : ∀ {ss : List MgStep} {x : CExpr P.R.signature} {β : ℕ × ℕ → WPos},
    MarkRep x β OM → MarkRep (mgRunE Cat ws ss x) (β ∘ mgRunBack Cat ws ss x) OM
  | [], _, _, h => h
  | s :: ss, _, _, h => mgRun_markRep (ss := ss) ((h.rotO (ws := ws) s.rot).closeO s.close)

/-- The target after a step, carried back. -/
theorem MgStep.tgt {β : ℕ × ℕ → WPos} {s : MgStep} (hs : StepState (Cat := Cat) (ws := ws) x W)
    (hf : s.Fits Cat ws W) :
    (tgtL (Cat.plusProgram ws) (s.exp Cat ws x) 0).map (β ∘ s.back Cat ws x) =
      s.list Cat ws ((tgtL (Cat.plusProgram ws) x 0).map β) := by
  unfold MgStep.exp MgStep.back MgStep.list
  have e1 := tgtL_closeO_back' (β := β ∘ Cat.rotOBack ws s.rot x) (hs.rotO hf.1) hf.2
  rw [tgtL_rotO_back' hs hf.1] at e1
  exact e1

/-- **The target after a row of steps, carried back**, is the old target carried back, read through the steps. -/
theorem mgRun_tgt {β : ℕ × ℕ → WPos} : ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)},
    StepState (Cat := Cat) (ws := ws) x W → MgRunFits Cat ws ss W →
    (tgtL (Cat.plusProgram ws) (mgRunE Cat ws ss x) 0).map (β ∘ mgRunBack Cat ws ss x) =
      mgRunL Cat ws ss ((tgtL (Cat.plusProgram ws) x 0).map β)
  | [], _, _, _, _ => rfl
  | s :: ss, x, W, hs, hf => by
    have h1 := mgRun_tgt (β := β ∘ s.back Cat ws x) (ss := ss) (MgStep.stepState hs hf.1) hf.2
    have h2 := MgStep.tgt (β := β) hs hf.1
    show (tgtL (Cat.plusProgram ws) (mgRunE Cat ws ss (s.exp Cat ws x)) 0).map
      ((β ∘ s.back Cat ws x) ∘ mgRunBack Cat ws ss (s.exp Cat ws x)) = _
    rw [h1, h2]; rfl

theorem MgStep.markers_exp (s : MgStep) (x : CExpr P.R.signature) :
    markers (s.exp Cat ws x) = (markers x).map fun e => (e.1 + s.shift Cat ws, e.2) := by
  unfold MgStep.exp MgStep.shift
  have hc : markers (Cat.closeO ws s.close (Cat.rotO ws s.rot x)) = markers (Cat.rotO ws s.rot x) := by
    cases s.close with
    | none => rfl
    | some t => exact PlusCatalogue.markers_capStep _ _ _ _
  rw [hc]
  cases s.rot with
  | none => simp [PlusCatalogue.rotO, PlusCatalogue.rotOShift]
  | some YC => exact markers_rotE Cat ws x YC.1 YC.2

/-- **The markers after a row of steps** are the old ones, moved by the leaves before the content. -/
theorem markers_mgRunE : ∀ (ss : List MgStep) (x : CExpr P.R.signature),
    markers (mgRunE Cat ws ss x) = (markers x).map fun e => (e.1 + mgRunShift Cat ws ss, e.2)
  | [], x => by simp [mgRunE, mgRunShift]
  | s :: ss, x => by
    simp only [mgRunE, mgRunShift]
    rw [markers_mgRunE ss, MgStep.markers_exp, List.map_map]
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    omega

theorem MgStep.runSrc_exp {s : MgStep} (hx : runSrc (Cat.plusProgram ws) x 0 = []) :
    runSrc (Cat.plusProgram ws) (s.exp Cat ws x) 0 = [] := by
  unfold MgStep.exp
  rw [runSrc_closeO]; exact runSrc_rotO s.rot x hx

/-! ## Leaves -/

theorem MgStep.leafCount_exp (s : MgStep) (x : CExpr P.R.signature) :
    s.shift Cat ws + leafCount x ≤ leafCount (s.exp Cat ws x) :=
  le_trans (leafCount_rotO_ge s.rot x) (leafCount_closeO_ge s.close _)

theorem leafCount_mgRunE : ∀ (ss : List MgStep) (x : CExpr P.R.signature),
    mgRunShift Cat ws ss + leafCount x ≤ leafCount (mgRunE Cat ws ss x)
  | [], _ => by simp [mgRunShift, mgRunE]
  | s :: ss, x => by
    have h1 := MgStep.leafCount_exp (Cat := Cat) (ws := ws) s x
    have h2 := leafCount_mgRunE ss (s.exp Cat ws x)
    simp only [mgRunShift, mgRunE]
    omega

theorem MgStep.back_shift (s : MgStep) (x : CExpr P.R.signature) {w : ℕ × ℕ} (hw : w.1 < leafCount x) :
    s.back Cat ws x (shiftL (s.shift Cat ws) w) = w := by
  unfold MgStep.back MgStep.shift
  have h1 := leafCount_rotO_ge (Cat := Cat) (ws := ws) s.rot x
  simp only [Function.comp_apply]
  rw [closeOBack_lt s.close _ (by simp only [shiftL]; omega), rotOBack_shift s.rot x hw]

/-- **A letter of the old content, moved by the leaves before it, goes back to itself.** -/
theorem mgRunBack_shift : ∀ (ss : List MgStep) (x : CExpr P.R.signature) {w : ℕ × ℕ}, w.1 < leafCount x →
    mgRunBack Cat ws ss x (shiftL (mgRunShift Cat ws ss) w) = w
  | [], _, w, _ => by simp [mgRunBack, mgRunShift, shiftL]
  | s :: ss, x, w, hw => by
    have h1 := MgStep.leafCount_exp (Cat := Cat) (ws := ws) s x
    have e : shiftL (mgRunShift Cat ws (s :: ss)) w = shiftL (mgRunShift Cat ws ss) (shiftL (s.shift Cat ws) w) := by
      simp only [mgRunShift, shiftL, Prod.mk.injEq, and_true]; omega
    rw [e]
    show s.back Cat ws x (mgRunBack Cat ws ss (s.exp Cat ws x) (shiftL (mgRunShift Cat ws ss) (shiftL (s.shift Cat ws) w))) = w
    rw [mgRunBack_shift ss _ (by simp only [shiftL]; omega), MgStep.back_shift s x hw]

/-! ## Occurrences -/

theorem MgStep.embeds (s : MgStep) (x : CExpr P.R.signature) :
    Embeds (Cat.plusProgram ws) x (s.shift Cat ws) (s.exp Cat ws x) := by
  have := (embeds_rotO (Cat := Cat) (ws := ws) s.rot x).trans (embeds_closeO (Cat := Cat) (ws := ws) s.close _)
  rwa [Nat.add_zero] at this

/-- **The old content inside the content after a row of steps.** -/
theorem embeds_mgRunE : ∀ (ss : List MgStep) (x : CExpr P.R.signature),
    Embeds (Cat.plusProgram ws) x (mgRunShift Cat ws ss) (mgRunE Cat ws ss x)
  | [], x => Embeds.refl x
  | s :: ss, x => (MgStep.embeds s x).trans (embeds_mgRunE ss _)

/-- **Old occurrences at the target pass through a row of steps.** -/
theorem mgRun_backRep {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) {Old : (ℕ → WPos) → Prop} :
    ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Inh : OccBlock → Prop} {T : List WPos},
    StepState (Cat := Cat) (ws := ws) x W → MgRunFits Cat ws ss W → T.length = Cat.pLen ws W →
    BackRep (Cat := Cat) (ws := ws) x W Q Inh T Old →
    BackRep (Cat := Cat) (ws := ws) (mgRunE Cat ws ss x) (mgRunPorts ss W) Q
      (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (mgRunShift Cat ws ss) B₀) (mgRunL Cat ws ss T) Old
  | [], _, _, _, _, _, _, _, h => h.mono fun B hB => ⟨B, hB, rfl⟩
  | s :: ss, x, W, Inh, T, hs, hf, hT, h => by
    have h1 : BackRep (Cat := Cat) (ws := ws) (s.exp Cat ws x) (s.ports W) Q
        (fun B => ∃ B₀, Inh B₀ ∧ B = shiftB (s.shift Cat ws) B₀) (s.list Cat ws T) Old := by
      have hr := h.rotO' hQ hs hf.1.1 hT
      exact hr.closeO' hf.1.2 (by rw [List.length_rotate, hT, pLen_rotOPorts hf.1.1])
    have h2 := mgRun_backRep hQ (ss := ss) (MgStep.stepState hs hf.1) hf.2 (MgStep.length_list hf.1 hT) h1
    refine h2.mono fun B hB => ?_
    obtain ⟨B₁, ⟨B₀, hB₀, rfl⟩, rfl⟩ := hB
    exact ⟨B₀, hB₀, by simp only [shiftB_shiftB, mgRunShift]⟩

variable (Cat ws) in
/-- **The inherited occurrences after a row of steps**: those before it moved by the rotations, and the bends of
the closings. -/
def mgRunInh (Q : ℕ) : List MgStep → CExpr P.R.signature → (OccBlock → Prop) → OccBlock → Prop
  | [], _, I => I
  | s :: ss, x, I => mgRunInh Q ss (s.exp Cat ws x) (fun B =>
      (∃ B₀, I B₀ ∧ B = shiftB (s.shift Cat ws) B₀) ∨ ∃ t, s.close = some t ∧ ∃ kd',
        kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧ B = capBlock (Cat := Cat) (ws := ws) (Cat.rotO ws s.rot x) t.1 kd')

variable (Cat ws) in
/-- **The closings of a row of steps meet their bends**: at each closing, an occurrence at the target in the
closed ports steps to the bend of the closing, or is inherited. -/
def MgRunCaps (Q : ℕ) : List MgStep → CExpr P.R.signature → List (ℕ × Bool) → (OccBlock → Prop) → Prop
  | [], _, _, _ => True
  | s :: ss, x, W, I =>
    (∀ t, s.close = some t → ∃ M, rotOPorts s.rot W = t.1 ++ M ++ t.2.2 ∧ Cat.pLen ws M = 2 * Cat.plen ws t.2.1 ∧
      ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) (Cat.rotO ws s.rot x) (rotOPorts s.rot W) Q TB L w R kd →
        (∃ L' R', L = t.1 ++ L' ∧ M = L' ++ w :: R') → (∃ kd', kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
          StepO Cat ws (.comp (Cat.rotO ws s.rot x) (Cat.capStepM ws t.1 t.2.1 t.2.2)) 0 Q TB
            (capBlock (Cat := Cat) (ws := ws) (Cat.rotO ws s.rot x) t.1 kd')) ∨
          ∃ B', (∃ B₀, I B₀ ∧ B' = shiftB (s.shift Cat ws) B₀) ∧ ChainO Cat ws (Cat.rotO ws s.rot x) 0 Q TB B') ∧
    MgRunCaps Q ss (s.exp Cat ws x) (s.ports W) (fun B =>
      (∃ B₀, I B₀ ∧ B = shiftB (s.shift Cat ws) B₀) ∨ ∃ t, s.close = some t ∧ ∃ kd',
        kd' ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧ B = capBlock (Cat := Cat) (ws := ws) (Cat.rotO ws s.rot x) t.1 kd')

/-- **Every occurrence after a row of steps is inherited or chained to the target.** -/
theorem mgRun_freshRep {Q : ℕ} (hQ : 0 < Cat.qLen ws Q) :
    ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {I : OccBlock → Prop},
    StepState (Cat := Cat) (ws := ws) x W → MgRunFits Cat ws ss W → MgRunCaps Cat ws Q ss x W I →
    FreshRep (Cat := Cat) (ws := ws) x I W Q →
    FreshRep (Cat := Cat) (ws := ws) (mgRunE Cat ws ss x) (mgRunInh Cat ws Q ss x I) (mgRunPorts ss W) Q
  | [], _, _, _, _, _, _, h => h
  | s :: ss, x, W, I, hs, hf, hc, h => by
    have h1 := FreshRep.rotO' hQ hs hf.1.1 h
    have h2 := FreshRep.closeO hQ s.close (fun t ht => hc.1 t ht) h1
    exact mgRun_freshRep hQ (ss := ss) (MgStep.stepState hs hf.1) hf.2 hc.2 h2

/-! ## Places -/

/-- **A port that no closing closes keeps its letters through a row of steps** (see the head of the file). -/
theorem mgRun_place {α : Type} {r : Record} : ∀ {ss : List MgStep} {W L R : List (ℕ × Bool)} {w : ℕ × Bool}
    {Z : List ((ℕ × ℕ × ℕ) × α)}, MgRunFits Cat r.program ss W → Z.length = Cat.pLen r.program W →
    W = L ++ w :: R → MgRunRegions Cat r ss (Z.map Prod.fst) → ∀ {i₀ : ℕ}, i₀ < Cat.plen r.program w →
    (∀ z, Z[Cat.pLen r.program L + i₀]? = some z → ¬ mgRunGone ss z.1.1) →
    ∃ L' R', mgRunPorts ss W = L' ++ w :: R' ∧ ∀ i < Cat.plen r.program w,
      (mgRunL Cat r.program ss Z)[Cat.pLen r.program L' + i]? = Z[Cat.pLen r.program L + i]?
  | [], W, L, R, w, Z, _, _, hW, _, _, _, _ => ⟨L, R, hW, fun _ _ => rfl⟩
  | s :: ss, W, L, R, w, Z, hf, hZ, hW, hM, i₀, hi₀, hkey => by
    -- the rotation
    obtain ⟨L₁, R₁, hW₁, h1⟩ := rotO_place (Cat := Cat) (ws := r.program) (T := Z) hf.1.1 hZ hW
    have lZ1 : (Z.rotate (Cat.rotOLen r.program s.rot)).length = Cat.pLen r.program (rotOPorts s.rot W) := by
      rw [List.length_rotate, hZ, pLen_rotOPorts hf.1.1]
    obtain ⟨z₀, hz₀⟩ : ∃ z, Z[Cat.pLen r.program L + i₀]? = some z := by
      cases e : Z[Cat.pLen r.program L + i₀]? with
      | some z => exact ⟨z, rfl⟩
      | none =>
        exfalso
        rw [List.getElem?_eq_none_iff, hZ, hW, pLen_append, pLen_cons_place] at e; omega
    have hg := hkey z₀ hz₀
    -- the closing
    obtain ⟨L₂, R₂, hW₂, h2⟩ := closeO_place (Cat := Cat) (ws := r.program) (T := Z.rotate (Cat.rotOLen r.program s.rot))
      hf.1.2 lZ1 hW₁ (fun t ht M hM' ⟨L', R', hL, hM''⟩ => by
        obtain ⟨X₁, X₂, -, hS, hA, hm⟩ := hM.1 t ht
        obtain ⟨M₀, hWM, hM₀⟩ := hf.1.2 t ht
        have hMM : M = M₀ := by
          have h' := hM'.symm.trans hWM
          simp only [List.append_assoc] at h'
          exact List.append_cancel_right (List.append_cancel_left h')
        subst hMM
        have hpM : Cat.pLen r.program M = Cat.pLen r.program L' + Cat.plen r.program w + Cat.pLen r.program R' := by
          rw [hM'', pLen_append, pLen_cons_place]; omega
        have e1 : Cat.pLen r.program L₁ = Cat.pLen r.program t.1 + Cat.pLen r.program L' := by rw [hL, pLen_append]
        obtain ⟨sl, hs, hks⟩ := itemSlots_mid_key (Cat := Cat) (r := r) (X₁ := X₁) (X₂ := X₂)
          (a := ⟨s.key, some false, s.node⟩) (b := ⟨s.key, some true, s.node⟩) (j := Cat.pLen r.program L₁ + i₀)
          (by omega) (by omega)
        rw [← hS, ← List.map_rotate, List.getElem?_map, h1 i₀ hi₀, hz₀] at hs
        simp only [Option.map_some, Option.some.injEq] at hs
        apply hg
        refine mgRunGone_cons.mpr (.inl ⟨⟨t, ht⟩, ?_⟩)
        rw [hs]; rcases hks with h | h <;> exact h.symm)
    have lZ2 : (s.list Cat r.program Z).length = Cat.pLen r.program (s.ports W) := MgStep.length_list hf.1 hZ
    have h12 : ∀ i < Cat.plen r.program w, (s.list Cat r.program Z)[Cat.pLen r.program L₂ + i]? = Z[Cat.pLen r.program L + i]? :=
      fun i hi => (h2 i hi).trans (h1 i hi)
    -- the rest of the row
    obtain ⟨L₃, R₃, hW₃, h3⟩ := mgRun_place (ss := ss) (Z := s.list Cat r.program Z) hf.2 lZ2 hW₂
      (by rw [MgStep.list_map]; exact hM.2) hi₀ (fun z hz hz' => by
        rw [h12 i₀ hi₀, hz₀] at hz
        cases hz
        exact hg (mgRunGone_cons.mpr (.inr hz')))
    exact ⟨L₃, R₃, hW₃, fun i hi => (h3 i hi).trans (h12 i hi)⟩

end Lemmas

end SymPlGH.Paper.Section14Record
