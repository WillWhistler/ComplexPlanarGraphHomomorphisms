module

public import SymPlGH.Paper.Section14RecordReadoutDepthsBase
public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearFlipTrees
public import SymPlGH.Paper.Section14RecordMoveWBClearEmptyStretch
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexKeys
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec
public import SymPlGH.Paper.Section14RecordMoveWBBareMain
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvParts
public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesRest
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistKeep
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The depths of the readout leaves through the clearing of a white bigon (proof of Theorem 14.10, `Clearing`)

Clearing a tree below a stack (`RTree.bare`) keeps a readout leaf, or lets it absorb the stack on three appended
nodes with its depth raised by one (`RTree.bare_readoutDepths`); so the clearing of a vertex keeps the readout depths
below the program (`Record.clearVertex_readoutDepths`). The passes, the change of listing of a face and the reading of
the crossing on a stem keep the readout leaves of the trees and append nodes. So the clearing of a white bigon on
records keeps the readout depths below the program (`Record.wbClearRec_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Clearing a tree below a stack -/

theorem pushNode_grow_depths (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNode ws acc p inv).2 = ws ++ more := by
  cases acc <;> cases inv
  · exact ⟨[], by simp [pushNode]⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

mutual
/-- **Clearing a tree below a stack appends nodes to the program.** -/
theorem RTree.bare_grow_depths : ∀ (t : RTree) (acc : Option ℕ) (s : BState),
    ∃ more, (t.bare acc s).2.1 = s.1 ++ more
  | .equality .nil, none, s => ⟨[], by simp [RTree.bare]⟩
  | .equality .nil, some P, s => ⟨[], by simp [RTree.bare]⟩
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]
    exact RForest.bare_grow_depths (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]
    obtain ⟨m₁, h₁⟩ := pushNode_grow_depths s.1 acc p inv
    obtain ⟨m₂, h₂⟩ := RTree.bare_grow_depths c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    refine ⟨m₁ ++ m₂, ?_⟩
    rw [h₂]
    simp only
    rw [h₁, List.append_assoc]
  | .readout _ _ _ _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .readout _ _ z _, some P, s => ⟨absorbNodes s.1 P z false, by simp only [RTree.bare]⟩
  | .corner _, none, s => ⟨[], by simp [RTree.bare]⟩
  | .corner _, some P, s => ⟨[], by simp [RTree.bare]⟩

/-- Clearing a forest below a stack appends nodes to the program. -/
theorem RForest.bare_grow_depths : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    ∃ more, (cs.bare acc s).2.1 = s.1 ++ more
  | .nil, _, s => ⟨[], by simp [RForest.bare]⟩
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    obtain ⟨m₁, h₁⟩ := RTree.bare_grow_depths t acc s
    obtain ⟨m₂, h₂⟩ := RForest.bare_grow_depths rest acc (t.bare acc s).2
    exact ⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩
end

mutual
/-- **Clearing a tree below a stack keeps the readout depths below the program**: a readout leaf that absorbs the
stack has its depth raised by one on three appended nodes. -/
theorem RTree.bare_readoutDepths : ∀ (t : RTree) (acc : Option ℕ) (s : BState),
    (∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ s.1.length) →
    ∀ c ∈ (t.bare acc s).1, ∀ y ∈ c.readoutLeaves, y.2.2.2 ≤ (t.bare acc s).2.1.length
  | .equality .nil, none, s, _ => by
    intro c hc y hy
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    simp [RTree.readoutLeaves, RForest.readoutLeaves] at hy
  | .equality .nil, some P, s, _ => by
    intro c hc y hy
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    simp [RTree.readoutLeaves, RForest.readoutLeaves] at hy
  | .equality (.cons t rest), acc, s, h => by
    rw [RTree.bare_equality_cons]
    exact RForest.bare_readoutDepths (.cons t rest) acc s fun y hy => h y (by simpa only [RTree.readoutLeaves] using hy)
  | .crossing _ p inv c, acc, s, h => by
    rw [RTree.bare_crossing]
    obtain ⟨m₁, h₁⟩ := pushNode_grow_depths s.1 acc p inv
    refine RTree.bare_readoutDepths c _ _ fun y hy => ?_
    have := h y (by simpa only [RTree.readoutLeaves] using hy)
    show y.2.2.2 ≤ (pushNode s.1 acc p inv).2.length
    rw [h₁, List.length_append]
    omega
  | .readout key k z d, none, s, h => by
    intro c hc y hy
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    exact h y hy
  | .readout key k z d, some P, s, h => by
    intro c hc y hy
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    simp only [RTree.readoutLeaves, List.mem_singleton] at hy
    subst hy
    have := h (key, k, z, d) (by simp [RTree.readoutLeaves])
    show d + 1 ≤ (s.1 ++ absorbNodes s.1 P z false).length
    simp only at this
    simp only [List.length_append, absorbNodes, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]
    omega
  | .corner _, none, s, _ => by
    intro c hc y hy
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    simp [RTree.readoutLeaves] at hy
  | .corner _, some P, s, _ => by
    intro c hc y hy
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    simp [RTree.readoutLeaves] at hy

/-- Clearing a forest below a stack keeps the readout depths below the program. -/
theorem RForest.bare_readoutDepths : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    (∀ y ∈ cs.readoutLeaves, y.2.2.2 ≤ s.1.length) →
    ∀ c ∈ (cs.bare acc s).1, ∀ y ∈ c.readoutLeaves, y.2.2.2 ≤ (cs.bare acc s).2.1.length
  | .nil, _, _, _ => by simp [RForest.bare]
  | .cons t rest, acc, s, h => by
    obtain ⟨m₁, h₁⟩ := RTree.bare_grow_depths t acc s
    obtain ⟨m₂, h₂⟩ := RForest.bare_grow_depths rest acc (t.bare acc s).2
    rw [RForest.bare_cons]
    intro c hc y hy
    rcases List.mem_append.mp hc with hc | hc
    · have := RTree.bare_readoutDepths t acc s
        (fun y hy => h y (by simp only [RForest.readoutLeaves]; exact List.mem_append_left _ hy)) c hc y hy
      simp only
      rw [h₂, List.length_append]
      omega
    · refine RForest.bare_readoutDepths rest acc _ (fun y hy => ?_) c hc y hy
      have := h y (by simp only [RForest.readoutLeaves]; exact List.mem_append_right _ hy)
      rw [h₁, List.length_append]
      omega
end

/-! ## The clearing of a vertex -/

/-- **The clearing of a vertex keeps the readout depths below the program.** -/
theorem Record.clearVertex_readoutDepths {r : Record} (x : ℕ) (h : r.ReadoutDepths) :
    (r.clearVertex x).ReadoutDepths := by
  by_cases hi : r.hubIndex x < r.vertexTrees.length
  swap
  · unfold Record.clearVertex Record.clearData
    simp only [hi, ↓reduceDIte]
    exact h
  have hd := Record.clearData_eq hi
  set ch := ((r.cvTree x).bare none r.cvState).1
  set gp := (r.cvTree x).bareGaps none r.cvState
  set ws := ((r.cvTree x).bare none r.cvState).2.1
  have hmem : r.hubTree x ∈ r.rtrees := by
    unfold Record.rtrees Record.hubTree
    rw [Record.hubRec_eq hi]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))
  obtain ⟨more, hmore⟩ := RTree.bare_grow_depths (r.cvTree x) none r.cvState
  have hws : ws = r.program ++ more := hmore
  have hT : ∀ y ∈ (r.cvTree x).readoutLeaves, y.2.2.2 ≤ r.cvState.1.length := by
    intro y hy
    show y.2.2.2 ≤ r.program.length
    unfold Record.cvTree Section14Record.rerootAt at hy
    split_ifs at hy with hc
    · rcases RTree.readoutLeaves_rerootIn_sub _ _ _ _ y hy with h' | h'
      · exact h _ hmem y h'
      · simp [RTree.readoutLeaves] at h'
    · exact h _ hmem y hy
  have hch : ∀ c ∈ ch, ∀ y ∈ c.readoutLeaves, y.2.2.2 ≤ ws.length :=
    RTree.bare_readoutDepths (r.cvTree x) none r.cvState hT
  have hprog : (r.clearVertex x).program = ws := Record.clearVertex_program hd
  intro t ht y hy
  change t ∈ (r.clearVertex x).rtrees at ht
  rw [Record.clearVertex_rtrees hd, ((clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).mem_iff)] at ht
  rw [hprog]
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht
  · have := ((rtrees_perm_hub hi).mem_iff).mpr (List.mem_cons_of_mem _ ht)
    have := h t this y hy
    rw [hws, List.length_append]
    omega
  · rw [RTree.readoutLeaves_collapse_m2d] at hy
    obtain ⟨c, hc, hyc⟩ := List.mem_flatMap.mp hy
    exact hch c ((List.dropWhile_sublist _).subset hc) y hyc
  · exact hch t ((List.takeWhile_sublist _).subset ht) y hy

/-! ## The passes -/

theorem passCrossing_grow_depths (ws : WordProgram) (Y K' : ℕ) (o : Option (ℕ × ℕ × Bool)) :
    ∃ more, (passCrossing ws Y K' o).1 = ws ++ more := by
  match o with
  | none => exact ⟨[], by simp [passCrossing]⟩
  | some (_, _, true) => exact ⟨_, rfl⟩
  | some (_, _, false) => exact ⟨_, rfl⟩

/-- **The plain pass keeps the readout depths below the program.** -/
theorem Record.passRec_readoutDepths {r : Record} (k : ℕ) (h : r.ReadoutDepths) : (r.passRec k).ReadoutDepths := by
  by_cases hz : r.passFz k = []
  · rw [passRec_of_eq r k hz]; exact h
  obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.passFz k))
  obtain ⟨m₂, h₂⟩ := passCrossing_grow_depths (r.passWy k).1 (r.passWy k).2 r.keyBound (r.passFound k)
  refine h.of_leaves ⟨m₁ ++ m₂, ?_⟩ ?_
  · rw [passRec_program hz]
    show (passCrossing (r.passWy k).1 (r.passWy k).2 r.keyBound (r.passFound k)).1 = _
    rw [h₂]
    show (writePieces r.program (intervalPieces (r.passFz k))).1 ++ m₂ = _
    rw [h₁, List.append_assoc]
  · intro t ht o ho
    unfold Record.trees at ht
    rw [passRec_vertexTrees hz, passRec_stretches hz] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
      simp only [Record.passTree] at ho
      split at ho
      · rwa [RTree.substCorner_readoutLeaves] at ho
      · rwa [RTree.setNode_readoutLeaves] at ho
    · obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hts
      obtain ⟨s₀, hs₀, hg₀⟩ := moveStretch_mem s hs g hg
      exact ⟨g.2, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem hg₀⟩), ho⟩

/-- Nodes appended to the program keep the readout depths below it. -/
theorem Record.pushWords_readoutDepths {s : Record} (more : WordProgram) (h : s.ReadoutDepths) :
    (s.pushWords more).ReadoutDepths :=
  h.of_trees (fun _ ht => ht) (by simp [Record.pushWords])

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The fix of a relisted content keeps the trees and the program. -/
theorem Record.wrapFix_readoutDepths {s : Record} (fm : BVForm) (n p : ℕ) (h : s.ReadoutDepths) :
    (s.wrapFix ops fm n p).ReadoutDepths :=
  h.of_trees (fun _ ht => ht) le_rfl

/-- The change of listing of a face keeps the trees and the program. -/
theorem Record.relistPlain_readoutDepths {r : Record} (fi j : ℕ) (h : r.ReadoutDepths) :
    (r.relistPlain fi j).ReadoutDepths :=
  h.of_trees (fun _ ht => ht) le_rfl

/-- **The change of listing of a face keeps the readout depths below the program.** -/
theorem Record.relistAuto_readoutDepths {r : Record} (fi j : ℕ) (h : r.ReadoutDepths) :
    (r.relistAuto ops fi j).ReadoutDepths := by
  unfold Record.relistAuto
  split
  · exact h.of_trees (fun _ ht => ht) le_rfl
  · unfold Record.relistFix
    exact Record.wrapFix_readoutDepths ops _ _ _
      (Record.pushWords_readoutDepths _ (Record.relistPlain_readoutDepths fi j h))

/-- **The wrapped pass keeps the readout depths below the program.** -/
theorem Record.wrapPassRec_readoutDepths {r : Record} (k fi : ℕ) (h : r.ReadoutDepths) :
    (r.wrapPassRec k fi ops).ReadoutDepths := by
  unfold Record.wrapPassRec Record.wrapMid
  exact Record.wrapFix_readoutDepths ops _ _ _
    (Record.pushWords_readoutDepths _ (Record.passRec_readoutDepths k (Record.relistPlain_readoutDepths fi _ h)))

/-- **The pass at the face of a dart keeps the readout depths below the program.** -/
theorem Record.passAuto_readoutDepths {r : Record} (k i : ℕ) (h : r.ReadoutDepths) :
    (r.passAuto ops k i).ReadoutDepths := by
  unfold Record.passAuto
  split
  · exact Record.passRec_readoutDepths k h
  · exact Record.wrapPassRec_readoutDepths ops k _ h

theorem Record.wbPassFirst_readoutDepths {r : Record} (k i : ℕ) (h : r.ReadoutDepths) :
    (r.wbPassFirst ops k i).ReadoutDepths := by
  unfold Record.wbPassFirst
  split
  · exact h
  · exact Record.passAuto_readoutDepths ops k i h

theorem Record.wbPassLast_readoutDepths {r : Record} (k i : ℕ) (h : r.ReadoutDepths) :
    (r.wbPassLast ops k i).ReadoutDepths := by
  unfold Record.wbPassLast
  split
  · split
    · exact h
    · exact Record.relistAuto_readoutDepths ops _ _ h
  · exact Record.passAuto_readoutDepths ops k i h

/-! ## The crossing on the stem -/

/-- **The crossing on a stem read by the passage keeps the readout depths below the program.** -/
theorem Record.flipStem_readoutDepths {r : Record} (j : ℕ) (h : r.ReadoutDepths) : (r.flipStem j).ReadoutDepths := by
  unfold Record.flipStem
  split
  · rename_i x _
    unfold Record.flipCrossing Record.renameKey
    refine h.of_leaves ⟨[.dual x.2], rfl⟩ fun t ht o ho => ?_
    unfold Record.trees at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
      simpa only [RTree.readoutLeaves_flipKey] using ho
    · obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hts
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      refine ⟨g₀.2, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem hg₀⟩), ?_⟩
      simpa only [RTree.readoutLeaves_flipKey] using ho
  · exact h

/-! ## The clearing -/

/-- **The clearing of a white bigon on records keeps the readout depths below the program.** -/
theorem Record.wbClearRec_readoutDepths {r : Record} (i : ℕ) (h : r.ReadoutDepths) :
    (Record.wbClearRec ops r i).ReadoutDepths := by
  unfold Record.wbClearRec
  exact Record.flipStem_readoutDepths _ (Record.wbPassLast_readoutDepths ops _ _
    (Record.wbPassFirst_readoutDepths ops _ _
      (Record.clearVertex_readoutDepths _ (Record.clearVertex_readoutDepths _ h))))

end SymPlGH.Paper.Section14Record
