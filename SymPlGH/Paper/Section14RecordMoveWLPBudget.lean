module

public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordMoveShadedCounts
public import SymPlGH.Paper.Section14RecordMoveShadedTally

/-!
# The budget of the unshaded doubled leaf (proof of Lemma 14.23, Table 14.count)

The move at an unshaded doubled leaf (`wlpStep`) with the emission of the kit (`leafEmission`) writes, besides a fixed
number of nodes, two program nodes for each item of the strings it rotates across (`pushAll`): the items of the
reading of the bigon before `U`, at most two items moved by the last rotation of the emission, the items of the face
beyond around the far side of `U` with those of the stretch on the edge before `P_z`, and the new items (those of the
hanging trees of the leaf and the readout of (B2)). Each rotation, juxtaposition and closing writes at most five
expression nodes, the emission at most eight.

The items of the bigon and of the face beyond are items of two different faces, so together at most the items of the
record, two for each crossing and one for each readout leaf (`Record.items_le`); the items of the stretch on the edge
before `P_z` and of the hanging trees of the leaf are items of different trees, so together at most two for each
crossing and one for each readout leaf. The move does not add crossings (`wlpStep_treeCrossings_le`). Hence the
program nodes with three for each crossing grow by at most eight for each crossing, four for each readout leaf and
sixteen, and the expression nodes by at most `36` (`wlpStep_budget`); with at most `4λ` crossings and `λ` readout
leaves this is within `termProgramBound λ` and `termExprBound λ` (`wlpStep_termBounds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Lists of entries -/

section Lists

variable {α : Type}

/-- The entries before, at and after a place hold all items. -/
theorem flatten_take_getD_drop_length : ∀ (E : List (List α)) (i : ℕ),
    (E.take i).flatten.length + (E.getD i []).length + (E.drop (i + 1)).flatten.length = E.flatten.length
  | [], i => by simp
  | a :: E, 0 => by simp
  | a :: E, i + 1 => by
    have := flatten_take_getD_drop_length E i
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getD_cons_succ,
      List.drop_succ_cons] at this ⊢
    omega

theorem reverse_flatten_length' (L : List (List α)) : L.reverse.flatten.length = L.flatten.length := by
  simp [List.length_flatten, List.sum_reverse]

/-- The sum of a function over a block of a `flatMap` is at most its sum over all. -/
theorem sum_map_le_flatMap {β : Type} (f : α → List β) (g : β → ℕ) :
    ∀ {l : List α} {a : α}, a ∈ l → ((f a).map g).sum ≤ ((l.flatMap f).map g).sum
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.flatMap_cons, List.map_append, List.sum_append]
    · have := sum_map_le_flatMap f g h
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
      omega

end Lists

/-! ## The steps of the content -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem wlpRotStep_program_le (s : Record) (fm : BVForm) :
    ∀ l : List (ℕ × Bool), (wlpRotStep ops s fm l).1.program.length ≤ s.program.length + 2 * l.length
  | [] => by simp [wlpRotStep]
  | x :: l => by
    simp only [wlpRotStep, Record.pushExprs_program, wlpDualNode]
    have := pushAll_length s.program (wlpDualPairs (x :: l))
    simp only [wlpDualPairs, List.length_map, List.length_reverse] at this
    exact this

theorem wlpRotStep_exprs_le (s : Record) (fm : BVForm) :
    ∀ l : List (ℕ × Bool), (wlpRotStep ops s fm l).1.exprs.length ≤ s.exprs.length + 5
  | [] => by simp [wlpRotStep]
  | x :: l => by
    simp only [wlpRotStep, Record.pushExprs_length, rotateNodes, List.length_cons, List.length_nil]
    omega

private theorem wlpOptWires_length (R L : Option ℕ) : (wlpOptWires R L).length ≤ 2 := by
  cases R <;> cases L <;> simp [wlpOptWires]

theorem wlpJuxtStep_program_le (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).1.program.length ≤ s.program.length + 6 := by
  simp only [wlpJuxtStep, Record.pushExprs_program, List.length_append, wlpWireNodes, List.length_map]
  have h₁ := wlpOptWires_length (ops.gatherR f₁.right f₁.left f₂.right f₂.left)
    (ops.gatherL f₁.right f₁.left f₂.right f₂.left)
  have h₂ := wlpOptWires_length f₁.right f₁.left
  have h₃ := wlpOptWires_length f₂.right f₂.left
  omega

theorem wlpJuxtStep_exprs_le (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).1.exprs.length ≤ s.exprs.length + 5 := by
  simp only [wlpJuxtStep, Record.pushExprs_length, juxtNodes, List.length_append, List.length_cons,
    List.length_nil]
  omega

theorem wlpCloseStep_program_le (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    (wlpCloseStep s fm pos U).1.program.length ≤ s.program.length + 1 := by
  rcases U with _ | ⟨k, p, inv⟩
  · simp [wlpCloseStep]
  · cases inv <;> simp [wlpCloseStep, Record.pushExprs_program]

theorem wlpCloseStep_exprs_le (s : Record) (fm : BVForm) (pos : ℕ) (U : Option (ℕ × ℕ × Bool)) :
    (wlpCloseStep s fm pos U).1.exprs.length ≤ s.exprs.length + 2 := by
  rcases U with _ | ⟨k, p, inv⟩
  · simp [wlpCloseStep]
  · cases inv <;> simp [wlpCloseStep, Record.pushExprs_length]

theorem emitStep_program_le (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    (emitStep ops cT side s f).1.program.length ≤ s.program.length + 3 := by
  unfold emitStep
  split
  · simp
  · simp only [Record.pushExprs_program, emitWords, List.length_append, List.length_cons, List.length_nil,
      List.length_map]
    rcases f.sideWire !side with _ | a <;> simp

theorem emitStep_exprs_le (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    (emitStep ops cT side s f).1.exprs.length ≤ s.exprs.length + 9 := by
  unfold emitStep
  split
  · simp
  · simp only [Record.pushExprs_length]
    rcases f.sideWire !side with _ | a <;> simp [emitNodes]

theorem Record.emitMoved_length (r : Record) (d : ℕ) (side : Bool) (M : Option ℕ) (pD : ℕ) :
    (r.emitMoved d side M pD).length ≤ 2 := by
  unfold Record.emitMoved
  have : (leafNear (r.leafU d)).length ≤ 1 := by
    rcases r.leafU d with _ | ⟨k, p, b⟩ <;> simp [leafNear]
  simp only [List.length_append, List.length_map]
  split <;> simp <;> omega

/-- **The program and the expressions of the run of the emission.** -/
theorem Record.leafRun_le (cT : ℕ → ℕ) (r : Record) (d : ℕ) :
    (r.leafRun ops cT d).1.program.length ≤ r.program.length + 2 * (r.bigonPre d).length + 7 ∧
      (r.leafRun ops cT d).1.exprs.length ≤ r.exprs.length + 19 := by
  unfold Record.leafRun Record.leafAligned
  have a₁ := wlpRotStep_program_le ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  have a₂ := wlpRotStep_exprs_le ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  set A := wlpRotStep ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  have b₁ := emitStep_program_le ops cT (r.hubSide d) A.1 A.2
  have b₂ := emitStep_exprs_le ops cT (r.hubSide d) A.1 A.2
  set B := emitStep ops cT (r.hubSide d) A.1 A.2
  have m := r.emitMoved_length d (r.hubSide d) (A.2.sideWire (r.hubSide d)) (A.1.program.length + 1)
  have c₁ := wlpRotStep_program_le ops B.1 B.2
    (r.emitMoved d (r.hubSide d) (A.2.sideWire (r.hubSide d)) (A.1.program.length + 1))
  have c₂ := wlpRotStep_exprs_le ops B.1 B.2
    (r.emitMoved d (r.hubSide d) (A.2.sideWire (r.hubSide d)) (A.1.program.length + 1))
  simp only [List.length_map] at a₁
  constructor <;> omega

/-- **The emission writes at most two program nodes for each item of the bigon before `U`, and seven more, and at
most `19` expression nodes.** -/
theorem leafEmission_le (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) :
    ((leafEmission ops cT dT).prog r d).length ≤ 2 * (r.bigonPre d).length + 7 ∧
      ((leafEmission ops cT dT).exprs r d).length ≤ 19 := by
  obtain ⟨h₁, h₂⟩ := r.leafRun_le ops cT d
  simp only [leafEmission, List.length_drop]
  constructor <;> omega

/-- **The content of the face beyond writes two program nodes for each item it rotates across, and seven more, and
`17` expression nodes**, after the emission. -/
theorem wlpContent_le (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    (wlpContent ops lk r d U new).1.program.length ≤ r.program.length + (lk.prog r d).length +
        2 * (r.wlpPre d).length + 2 * (new.length + (r.wlpSuf d U).length) + 7 ∧
      (wlpContent ops lk r d U new).1.exprs.length ≤ r.exprs.length + (lk.exprs r d).length + 17 := by
  unfold wlpContent
  simp only []
  set s₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
  have e₁ : s₀.program.length = r.program.length + (lk.prog r d).length := by simp [s₀]
  have e₂ : s₀.exprs.length = r.exprs.length + (lk.exprs r d).length := by simp [s₀]
  set fρ := (r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
    ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩
  set fE := (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩
  have a₁ := wlpRotStep_program_le ops s₀ fρ ((r.wlpPre d).map r.wlpItemPair)
  have a₂ := wlpRotStep_exprs_le ops s₀ fρ ((r.wlpPre d).map r.wlpItemPair)
  set x₁ := wlpRotStep ops s₀ fρ ((r.wlpPre d).map r.wlpItemPair)
  have b₁ := wlpJuxtStep_program_le ops x₁.1 fE x₁.2
  have b₂ := wlpJuxtStep_exprs_le ops x₁.1 fE x₁.2
  set x₂ := wlpJuxtStep ops x₁.1 fE x₁.2
  have c₁ := wlpCloseStep_program_le x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have c₂ := wlpCloseStep_exprs_le x₂.1 x₂.2 (itemsLetters s₀.program new) U
  set x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  have d₁ := wlpRotStep_program_le ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  have d₂ := wlpRotStep_exprs_le ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)
  simp only [List.length_map, List.length_append] at a₁ d₁
  constructor <;> omega

end Steps

/-! ## The items -/

section Items

variable (r : Record) (d : ℕ)

theorem Record.bigonPre_length_le : (r.bigonPre d).length ≤ (r.faceWith d).2.1.flatten.length := by
  unfold Record.bigonPre
  split
  · simp
  · rw [List.length_take]
    have : (Record.faceReading (r.faceWith d)).length = (r.faceWith d).2.1.flatten.length := by
      unfold Record.faceReading; exact reverse_flatten_length' _
    omega

/-- The items of the face beyond on both sides of the far side of `U`, with those of the stretch on the edge before
`P_z`. -/
theorem Record.wlpPre_wlpSuf_le (U : Option (ℕ × ℕ × Bool)) :
    (r.wlpPre d).length + (r.wlpSuf d U).length ≤
      (r.faceWith (r.graph.leafKi d)).2.1.flatten.length + (r.stretchItems (r.graph.R (r.graph.leafKi d))).length := by
  unfold Record.wlpPre Record.wlpSuf
  have := flatten_take_getD_drop_length (r.faceWith (r.graph.leafKi d)).2.1
    ((r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d))
  simp only [List.length_append, reverse_flatten_length', List.length_drop]
  omega

theorem readoutItems_length (ro : Option (ℕ × ℕ × ℕ)) : (readoutItems ro).length ≤ 1 := by
  rcases ro with _ | ⟨a, b, c⟩ <;> simp [readoutItems]

end Items

/-! ## The budget -/

section Budget

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

theorem Record.treeCrossings_eq_rtrees (r : Record) : r.treeCrossings = (r.rtrees.map RTree.crossings).sum := rfl

/-- The items of all trees: two for each crossing and one for each readout leaf. -/
theorem Record.rtrees_ritems (r : Record) :
    (r.rtrees.map fun t => t.ritems.length).sum = 2 * r.treeCrossings + r.treeReadouts := by
  have e₁ : r.treeCrossings = (r.rtrees.map fun t => t.crossingKeys.length).sum := rfl
  have e₂ : r.treeReadouts = (r.rtrees.map fun t => t.readoutKeys.length).sum := rfl
  rw [e₁, e₂]
  induction r.rtrees with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, RTree.ritems_length] at ih ⊢
    omega

/-- **The move adds no crossing**: the hub loses that of `U`. -/
theorem wlpStep_treeCrossings_le (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    r'.treeCrossings ≤ r.treeCrossings := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hp := hS.trees.perm hI h hs
  rw [Record.treeCrossings_eq_rtrees, Record.treeCrossings_eq_rtrees, (hp.map RTree.crossings).sum_eq,
    wlpStep_rtrees h hs]
  simp only [List.map_cons, List.sum_cons]
  have h₁ : (hubAfter (r.leafReadout lk d) th).crossings = th.crossingKeys.length := by
    unfold RTree.crossings; rw [hubAfter_crossingKeys]
  have h₂ : (r.vertexTreeAt (r.graph.leafR₂ d)).crossings = (leafUKey U).length + th.crossingKeys.length := by
    unfold RTree.crossings; rw [(hubSplit_keys_items hs).1, List.length_append]
  omega

/-- **The items of the stretch on the edge before `P_z` and of the hanging trees of the leaf** are items of different
trees. -/
theorem stretch_interval_items_le (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    (r.stretchItems (r.graph.R (r.graph.leafKi d))).length +
        ((r.leafInterval d).flatMap fun t => t.2.ritems).length ≤ 2 * r.treeCrossings + r.treeReadouts := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hT := hS.trees
  have hp := hT.perm hI h hs
  rw [← Record.rtrees_ritems, (hp.map fun t => t.ritems.length).sum_eq]
  set ki := r.graph.leafKi d
  have hmem : r.graph.R ki ∈ r.graph.leafKept d :=
    DartCode.mem_leafKept.mpr ⟨hT.fromMap.R_lt _ (DartCode.leafKi_lt hT.fromMap hT.dart), hT.keepBefore.1,
      hT.keepBefore.2⟩
  have hle := sum_map_le_flatMap (fun i => if i = r.graph.R ki then r.stretchAt i ++ r.leafInterval d
    else r.stretchAt i) (fun t : Bool × RTree => t.2.ritems.length) hmem
  simp only [↓reduceIte] at hle
  have e₁ : (r.stretchItems (r.graph.R ki)).length = ((r.stretchAt (r.graph.R ki)).map fun t => t.2.ritems.length).sum := by
    simp [Record.stretchItems, Record.stretchAt, List.length_flatMap]
  have e₂ : ((r.leafInterval d).flatMap fun t => t.2.ritems).length =
      ((r.leafInterval d).map fun t => t.2.ritems.length).sum := by
    simp [List.length_flatMap]
  have e₃ : ((((r.graph.leafKept d).flatMap fun i => if i = r.graph.R ki then r.stretchAt i ++ r.leafInterval d
      else r.stretchAt i).map Prod.snd).map fun t => t.ritems.length).sum =
      (((r.graph.leafKept d).flatMap fun i => if i = r.graph.R ki then r.stretchAt i ++ r.leafInterval d
      else r.stretchAt i).map fun t => t.2.ritems.length).sum := by
    rw [List.map_map]; rfl
  rw [List.map_append, List.sum_append] at hle
  rw [leafStretches_trees, List.map_cons, List.sum_cons, List.map_append, List.sum_append, e₃]
  omega

/-- **The budget of the move at an unshaded doubled leaf** with the emission of the kit: the program nodes with three
for each crossing grow by at most eight for each crossing, four for each readout leaf and sixteen, and the
expression nodes by at most `36`. -/
theorem wlpStep_budget {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank' : Bool → ℕ → Prop}
    {Gen' : NVal → Prop} (ops' : KitFormOps K' Kt' letters' bank' Gen') (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hI : StageInv K letters r) (hS : LeafShape r d) (h : wlpStep ops (leafEmission ops' cT dT) r d = some r') :
    r'.programNodes + 3 * r'.treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + (8 * r.treeCrossings + 4 * r.treeReadouts + 16) ∧
      r'.exprNodes ≤ r.exprNodes + 36 := by
  have hX := wlpStep_treeCrossings_le hI h hS
  have hTI := stretch_interval_items_le hI h hS
  have hF := hS.faces
  have hperm := allItems_perm hI hF
  have hI₁ := Record.items_le r hI.keyed
  rw [Record.items_eq_length] at hI₁
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hB := r.bigonPre_length_le d
  have hPS := r.wlpPre_wlpSuf_le d (r.leafU d)
  obtain ⟨l₁, l₂⟩ := leafEmission_le ops' cT dT r d
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · rw [hs] at h
    injection h with h
    have hU : r.leafU d = U := leafU_eq hs
    rw [hU] at hPS
    set new := (r.leafInterval d).flatMap (fun t => t.2.ritems) ++
      readoutItems (((leafEmission ops' cT dT).readout r d).map fun x => (r.freshKey, x.1, x.2))
    have hnew : new.length ≤ ((r.leafInterval d).flatMap fun t => t.2.ritems).length + 1 := by
      simp only [new, List.length_append]
      have := readoutItems_length (((leafEmission ops' cT dT).readout r d).map fun x => (r.freshKey, x.1, x.2))
      omega
    obtain ⟨c₁, c₂⟩ := wlpContent_le ops (leafEmission ops' cT dT) r d U new
    have ep : r'.programNodes = (wlpContent ops (leafEmission ops' cT dT) r d U new).1.program.length := by
      rw [← h]; rfl
    have ee : r'.exprNodes = (wlpContent ops (leafEmission ops' cT dT) r d U new).1.exprs.length := by
      rw [← h]; rfl
    unfold Record.programNodes at ep ⊢
    unfold Record.exprNodes at ee ⊢
    constructor <;> omega

/-- **The move at an unshaded doubled leaf stays within the printed increments of the term** (Table 14.count): with
at most `4λ` crossings and at most `λ` readout leaves, the program nodes with three for each crossing grow by at most
`termProgramBound λ` with five more for every dart, and the expression nodes by at most `termExprBound λ` with six
more for every dart. -/
theorem wlpStep_termBounds {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank' : Bool → ℕ → Prop}
    {Gen' : NVal → Prop} (ops' : KitFormOps K' Kt' letters' bank' Gen') (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hI : StageInv K letters r) (hS : LeafShape r d) (h : wlpStep ops (leafEmission ops' cT dT) r d = some r')
    {lam : ℕ} (hX : r.treeCrossings ≤ 4 * lam) (hro : r.treeReadouts ≤ lam) :
    r'.programNodes + 3 * r'.treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + termProgramBound lam + 5 * r.graph.count ∧
      r'.exprNodes ≤ r.exprNodes + termExprBound lam + 6 * r.graph.count := by
  obtain ⟨h₁, h₂⟩ := wlpStep_budget ops' cT dT hI hS h
  unfold termProgramBound termExprBound
  constructor <;> omega

end Budget

end SymPlGH.Paper.Section14Record
