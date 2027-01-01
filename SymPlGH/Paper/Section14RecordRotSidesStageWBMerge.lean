module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsJuxt
public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved
public import SymPlGH.Paper.Section14RecordRotSidesMoveWB
public import SymPlGH.Paper.Section14RecordRotSidesWB

/-!
# The host visit and the merge keep the sides of the maps of the rotations (proof of Theorem 14.10, `The diagram`)

The host visit rotates each content past items of the readings of the record and back past the dual of a node, and
places cups (`WBVisitKeys.contentStep`); the merge rotates the two contents past items of the readings, juxtaposes
them and closes the content (`Record.mgContent`). The items of the readings lie on the program
(`StageInv.itemsOfTrees`, `StageInv.treesBelow`), so both keep the sides of the maps of the rotations
(`Record.visitRec_rotSides`, `Record.mergeOp_rotSides`, `wbVisitRotSpec_holds`, `wbMergeRotSpec_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The string of a dual node appended to the program, for any earlier address. -/
theorem word_push_dual_any (ws : WordProgram) (p : ℕ) :
    (ws ++ [WordNode.dual p]).word ws.length = WordNode.dualWord (ws.word p) := by
  rw [efWord_at (ws ++ [WordNode.dual p]) ws.length (by simp)]
  simp [WordNode.read]

/-- **A rotation of a content back past the dual of a node** keeps the sides of the maps of the rotations. -/
theorem Record.rotItemFace_dual_rotGrow {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
    (hinv : ops.rotInv = true) (r : Record) (fi p : ℕ) : r.RotGrow (r.rotItemFace ops fi (.node p false)) := by
  refine ⟨Record.rotItemFace_program r ops fi _, fun h => ?_⟩
  exact Record.rotFace_rotSides ops hinv (Record.pushWord_rotSides h _) fi (by simp [Record.pushWord])
    (by simp only [Record.pushWord]; rw [word_push_dual_any, length_dualWord'])

/-- **An item of the readings of a record between the stages has its node on the program.** -/
theorem StageInv.item_node_lt {K : RecordKit} {letters : List ℕ} {r : Record} (hs : StageInv K letters r)
    {it : RItem} (hit : it ∈ r.allItems) : it.node < r.program.length := by
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hs.itemsOfTrees it hit)
  exact (RTree.mem_ritems t (hs.treesBelow t ht) it hit').2

/-- An item of the entries of a face of the record, by its place. -/
theorem Record.mem_allItems_getD {r : Record} {j : ℕ} {it : RItem}
    (h : it ∈ (r.faces.getD j ([], [], 0)).2.1.flatten) : it ∈ r.allItems := by
  by_cases hj : j < r.faces.length
  · rw [List.getD_eq_getElem _ _ hj] at h
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

theorem mem_flatten_of_reverse {α : Type} {L : List (List α)} {x : α} (h : x ∈ L.reverse.flatten) : x ∈ L.flatten := by
  simp only [List.mem_flatten, List.mem_reverse] at h ⊢; exact h

theorem mem_flatten_of_drop {α : Type} {L : List (List α)} {k : ℕ} {x : α} (h : x ∈ (L.drop k).flatten) :
    x ∈ L.flatten := by
  simp only [List.mem_flatten] at h ⊢
  obtain ⟨l, hl, hx⟩ := h; exact ⟨l, List.mem_of_mem_drop hl, hx⟩

theorem mem_flatten_of_take {α : Type} {L : List (List α)} {k : ℕ} {x : α} (h : x ∈ (L.take k).flatten) :
    x ∈ L.flatten := by
  simp only [List.mem_flatten] at h ⊢
  obtain ⟨l, hl, hx⟩ := h; exact ⟨l, List.mem_of_mem_take hl, hx⟩

theorem mem_flatten_of_getD {α : Type} {L : List (List α)} {k : ℕ} {x : α} (h : x ∈ L.getD k []) :
    x ∈ L.flatten := by
  by_cases hk : k < L.length
  · rw [List.getD_eq_getElem _ _ hk] at h
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hk, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

/-! ## The host visit -/

namespace WBVisitKeys

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (r : Record) (V : WBVisitKeys)

include hinv in
theorem contentStep_rotGrow (hb : ∀ it ∈ r.allItems, it.node < r.program.length) (fi : ℕ) (s : Record)
    (hs : r.program.length ≤ s.program.length) : s.RotGrow (V.contentStep (K := K) r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have g₁ := Record.rotItems_rotGrow ops hinv fi
    (((Record.faceReading (r.faces.getD fi ([], [], 0))).take (V.shift r (V.faceCups r (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))).map r.itemOf) s (by
    intro p b hp
    obtain ⟨it, hit, e⟩ := List.mem_map.mp hp
    have hit' : it ∈ r.allItems := Record.mem_allItems_getD
      (mem_flatten_of_reverse (List.mem_of_mem_take hit))
    obtain ⟨b', hn⟩ : ∃ b', r.itemOf it = .node it.node b' := by
      unfold Record.itemOf; split <;> exact ⟨_, rfl⟩
    rw [hn] at e
    simp only [Item.node.injEq] at e
    rw [← e.1]
    exact lt_of_lt_of_le (hb it hit') hs)
  split
  · exact (g₁.trans (Record.cupsAt_rotGrow _ _ _ _)).trans (Record.rotItemFace_dual_rotGrow ops hinv _ fi V.PQ)
  · exact g₁.trans (Record.cupsAt_rotGrow _ _ _ _)

include hinv in
theorem contentSteps_rotGrow (hb : ∀ it ∈ r.allItems, it.node < r.program.length) :
    ∀ (l : List ℕ) (s : Record), r.program.length ≤ s.program.length →
      s.RotGrow (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s, _ => Record.RotGrow.refl s
  | fi :: l, s, hs => by
    have g := V.contentStep_rotGrow ops hinv r hb fi s hs
    exact g.trans (contentSteps_rotGrow hb l _ (hs.trans g.length_le))

include hinv in
theorem visitRecord_rotSides (hb : ∀ it ∈ r.allItems, it.node < r.program.length) (h : r.RotSides) :
    (V.visitRecord r ops).RotSides := by
  unfold WBVisitKeys.visitRecord
  refine (V.contentSteps_rotGrow ops hinv r hb (List.range r.faces.length) _ ?_).2 ?_
  · exact le_rfl
  · exact Record.rotSides_congr rfl rfl h

end WBVisitKeys

/-- **The host visit keeps the sides of the maps of the rotations** between the stages. -/
theorem Record.visitRec_rotSides {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hinv : ops.rotInv = true) {r : Record} (hs : StageInv K letters r) (h : r.RotSides) (i : ℕ) :
    (Record.visitRec ops r i).RotSides := by
  unfold Record.visitRec
  split
  · exact (r.wbVisitKeys i).visitRecord_rotSides ops hinv r (fun it hit => hs.item_node_lt hit) h
  · exact h

/-! ## The merge -/

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- A step of the merge: it grows the program, keeps the sides of the maps of the rotations, and keeps the program
referring backwards. -/
def MgGrow (s s' : Record) : Prop := s.RotGrow s' ∧ (Backward s.program → Backward s'.program)

theorem MgGrow.trans {a b c : Record} (h : MgGrow a b) (h' : MgGrow b c) : MgGrow a c :=
  ⟨h.1.trans h'.1, h'.2 ∘ h.2⟩

theorem rotBy_mgGrow (hinv : ops.rotInv = true) (s : Record) (fi : ℕ) (l : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1 < s.program.length) (hB : Backward s.program) : MgGrow s (s.rotBy ops fi l) := by
  have hdl : ∀ x ∈ Record.dualPairs l, x.1 < s.program.length := fun x hx => by
    obtain ⟨y, hy, e⟩ := mem_dualPairs hx; rw [← e]; exact hl y hy
  obtain ⟨⟨more, hm⟩, hB', -, -, -⟩ := pushAll_spec hB (Record.dualPairs l) hdl
  have hp : (s.rotBy ops fi l).program = s.program ∨ (s.rotBy ops fi l).program = (pushAll s.program (dualPairs l)).2 := by
    unfold Record.rotBy
    split
    · next p ws hpa => right; rw [program_rotFace, hpa]
    · left; rfl
  refine ⟨⟨?_, fun h => (rotBy_rotSides ops hinv hB h fi l hl).1⟩, fun _ => ?_⟩
  · rcases hp with e | e
    · exact ⟨[], by rw [e, List.append_nil]⟩
    · exact ⟨more, by rw [e, hm]⟩
  · rcases hp with e | e
    · rw [e]; exact hB
    · rw [e]; exact hB'

theorem mgJuxt_mgGrow (s : Record) (fB fD : ℕ) : MgGrow s (s.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · dsimp only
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
      exact backward_append_wireNodes hB K _
  · exact ⟨RotGrow.refl s, id⟩

theorem backward_append_dual {ws : WordProgram} (hB : Backward ws) {p : ℕ} (hp : p < ws.length) :
    Backward (ws ++ [WordNode.dual p]) := by
  intro i hi
  by_cases h₁ : i < ws.length
  · have := hB i h₁
    rw [List.getElem_append_left h₁]
    exact this
  · have e : i = ws.length := by simp at hi; omega
    subst e
    rw [List.getElem_append_right (by omega)]
    simpa using hp

theorem mgClose_mgGrow (s : Record) (fi pos p : ℕ) (inv : Bool) (hp : p < s.program.length) :
    MgGrow s (s.mgClose fi pos p inv) := by
  have h₀ : MgGrow s (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) := by
    split
    · exact ⟨RotGrow.plain rfl (new := []) (by simp) (by simp), fun hB => backward_append_dual hB hp⟩
    · exact ⟨RotGrow.refl s, id⟩
  unfold Record.mgClose
  dsimp only
  split
  · refine h₀.trans ⟨((pushExprs_rotGrow _ _ (by simp)).trans (setContent_rotGrow _ _ _)).trans
      (setForm_rotGrow _ _ _), fun hB => ?_⟩
    show Backward (Record.pushExprs _ _).program
    rw [Record.pushExprs_program]; exact hB
  · exact h₀

/-- **The merge keeps the sides of the maps of the rotations** between the stages. -/
theorem mergeOp_rotSides (hinv : ops.rotInv = true) {r : Record} (hs : StageInv K letters r) (h : r.RotSides)
    (i : ℕ) (vis : Bool) : (r.mergeOp i vis ops).RotSides := by
  have hb : ∀ it ∈ r.allItems, it.node < r.program.length := fun it hit => hs.item_node_lt hit
  have hFB : ∀ it ∈ (r.mgFB i).2.1.flatten, it.node < r.program.length :=
    fun it hit => hb it (Record.mem_allItems_getD hit)
  have hEnt : ∀ it ∈ r.mgEntry i, it.node < r.program.length := fun it hit => hFB it (mem_flatten_of_getD hit)
  have hU : ∀ it ∈ r.mgU i, it.node < r.program.length := by
    intro it hit
    rcases List.mem_append.mp hit with h₁ | h₁
    · exact hFB it (mem_flatten_of_drop (mem_flatten_of_reverse h₁))
    · exact hEnt it (List.mem_of_mem_take h₁)
  have hS : ∀ it ∈ r.mgS i vis, it.node < r.program.length :=
    fun it hit => hEnt it (List.mem_of_mem_drop (List.mem_of_mem_take hit))
  have hV : ∀ it ∈ r.mgV i vis, it.node < r.program.length := by
    intro it hit
    rcases List.mem_append.mp hit with h₁ | h₁
    · exact hEnt it (List.mem_of_mem_drop (List.mem_of_mem_drop h₁))
    · exact hFB it (mem_flatten_of_take (mem_flatten_of_reverse h₁))
  have hD : ∀ it ∈ r.mgDiskPre i vis, it.node < r.program.length := by
    intro it hit
    unfold Record.mgDiskPre at hit
    split at hit
    · exact hb it (Record.mem_allItems_getD (mem_flatten_of_reverse ((List.takeWhile_sublist _).subset hit)))
    · simp at hit
  have hpairs : ∀ (L : List RItem), (∀ it ∈ L, it.node < r.program.length) → ∀ (b : ℕ),
      r.program.length ≤ b → ∀ x ∈ L.map r.itemPair, x.1 < b := by
    intro L hL b hb' x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    exact lt_of_lt_of_le (hL it hit) hb'
  unfold Record.mergeOp Record.mgContent
  dsimp only
  have m₁ := rotBy_mgGrow ops hinv r (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair)
    (hpairs _ (fun it hit => (List.mem_append.mp hit).elim (hU it) (hS it)) _ le_rfl) hs.backward
  set r₁ := r.rotBy ops (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair)
  have m₂ := rotBy_mgGrow ops hinv r₁ (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
    (hpairs _ hD _ m₁.1.length_le) (m₁.2 hs.backward)
  set r₂ := r₁.rotBy ops (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
  have m₃ := (m₁.trans m₂).trans (mgJuxt_mgGrow ops r₂ (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i))
  set r₃ := r₂.mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)
  have m₄ : MgGrow r (match r.mgS i vis with
      | [it] => r₃.mgClose (r.faceIdx (r.graph.mgKz i))
          (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node (r.itemInv it)
      | _ => r₃) := by
    split
    · next it hit =>
      exact m₃.trans (mgClose_mgGrow r₃ _ _ _ _ (lt_of_lt_of_le (hS it (by rw [hit]; simp)) m₃.1.length_le))
    · exact m₃
  have m₅ := m₄.trans (rotBy_mgGrow ops hinv _ (r.faceIdx (r.graph.mgKz i)) ((r.mgV i vis).map r.itemPair)
    (hpairs _ hV _ m₄.1.length_le) (m₄.2 hs.backward))
  exact Record.rotSides_congr rfl rfl (m₅.1.2 h)

end Record

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem mgClose_rotGrow (s : Record) (fi pos p : ℕ) (inv : Bool) : s.RotGrow (s.mgClose fi pos p inv) := by
  have h₀ : s.RotGrow (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) := by
    split
    · exact RotGrow.plain rfl (new := []) (by simp) (by simp)
    · exact RotGrow.refl s
  unfold Record.mgClose
  dsimp only
  split
  · exact h₀.trans (((pushExprs_rotGrow _ _ (by simp)).trans (setContent_rotGrow _ _ _)).trans
      (setForm_rotGrow _ _ _))
  · exact h₀

theorem rootCloseOp_rotGrow (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) : s.RotGrow (s.rootCloseOp fi pos v ρ) :=
  (s.mgClose_rotGrow fi pos ρ.2.1 (!ρ.2.2)).trans (RotGrow.of_eq rfl rfl)

/-- **The merge with the dead root closed keeps the sides of the maps of the rotations** between the stages. -/
theorem mergeCloseRoot_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (hs : StageInv K letters r) (h : r.RotSides) (i : ℕ) (vis : Bool) : (r.mergeCloseRoot ops i vis).RotSides := by
  have hm := mergeOp_rotSides ops hinv hs h i vis
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (rootCloseOp_rotGrow _ _ _ _ _).2 hm
    · exact hm
  · exact hm

end Record

section Specs

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The host visit on records keeps the sides of the maps of the rotations.** -/
theorem wbVisitRotSpec_holds
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) :
    WBVisitRotSpec Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (Record.visitRec ops₀) := by
  intro _ _ _ _ _ _ _ Dt _ _ st r nm e ds c d τ _ _ _ _ _ _ _ _ hs _ _ _ _ _ hRS
  exact Record.visitRec_rotSides ops₀ hrot₀ hs hRS _

/-- **The merge of a term on records keeps the sides of the maps of the rotations.** -/
theorem wbMergeRotSpec_holds
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot₀ : ops₀.rotInv = true) (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm →
      Record → Naming → ℕ → Bool → Prop) :
    WBMergeRotSpec Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) VOut
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro _ _ _ _ _ _ _ Dt _ _ st r nm e ds c d τ _ _ _ _ _ _ _ _ hs _ vis _ _ hRS
  exact Record.mergeCloseRoot_rotSides ops₀ hrot₀ hs hRS _ vis

end Specs

end SymPlGH.Paper.Section14Record
