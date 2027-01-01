module

public import SymPlGH.Paper.Section14RecordMoveSizeUbVac
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBase
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitOp

/-!
# The numbers written by the host visit of the unshaded bigon (proof of Lemma 14.23)

The host visit at the dart `i` (`Record.visitRec`) rotates the content of each face to its new reading, places the
cups at their letter positions and rotates back when a cup wraps. It grows the record (`visitRec_grows`) with new
nodes of free numbers at most `X` when `2^L` and the items of the record after it, times `2^L`, are at most `X` and
the rotations stay within `X`; it keeps the wires of the stored forms below `Z` (`visitRec_formsWiresLe`), the dart
code, the exponent and the number of faces (`visitRec_fields`). Its trees get the crossings of the visit, with keys
above the old keys by at most the darts times the hanging trees plus two (`visitRec_trees`), with at most five times
the tokens (`visitRec_treesCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Letter positions -/

theorem itemsLen_le (ws : WordProgram) : ∀ l : List RItem, itemsLen ws l ≤ l.length * 2 ^ ws.length
  | [] => by simp [itemsLen]
  | it :: l => by
    have h₁ := itemsLen_le ws l
    have h₂ := word_length_le_pow ws it.node
    simp only [itemsLen, List.map_cons, List.sum_cons, List.length_cons] at h₁ ⊢
    rw [Nat.succ_mul]
    omega

theorem items_eq_shape (s : Record) :
    s.items = ((s.faces.map fun f => (f.1, f.2.1)).map fun p => p.2.flatten.length).sum := by
  simp [Record.items, List.map_map, Function.comp_def]

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

theorem startReading_length (C : List (RItem × RItem)) (N : List RItem) : (startReading C N).length = N.length := by
  unfold startReading
  split
  · exact List.length_rotate _ _
  · rfl

theorem cupPositions_le (C : List (RItem × RItem)) (N' : List RItem) :
    ∀ pos ∈ cupPositions r C N', pos ≤ N'.length * 2 ^ r.program.length := by
  intro pos hpos
  unfold cupPositions at hpos
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hpos
  exact (itemsLen_le _ _).trans (Nat.mul_le_mul_right _ (List.length_take_le' _ _))

/-- **The reading after the visit of a face** has at most the items of the record after the visit. -/
theorem faceAfter_reading_le {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))).length ≤ (V.visitRecord r ops).items := by
  rw [faceReading_length, items_eq_shape, V.visitRecord_shape r ops, List.map_map, List.map_map]
  rcases getD_mem_or r.faces fi ([], [], 0) with h | h
  · exact List.le_sum_of_mem (List.mem_map_of_mem (f := (fun p : List ℕ × List (List RItem) => p.2.flatten.length) ∘
      (fun f : List ℕ × List (List RItem) × ℕ => (f.1, f.2.1)) ∘ V.faceAfter r) h)
  · rw [h]; simp [faceAfter]

end WBVisitKeys

/-! ## The steps grow the record -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {X A L Z : ℕ}

theorem cupsAt_grows (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record), (s.program.length ≤ L → ∀ pos ∈ ps, pos ≤ X) →
    Grows L (ENode.SizeOK X A) s (Record.cupsAt P fi ps s)
  | [], s, _ => Grows.refl L _ s
  | pos :: ps, s, h =>
    (cupFace_grows s P fi pos fun hL => h hL pos List.mem_cons_self).trans
      (cupsAt_grows P fi ps _ fun hL p hp => h (by rwa [cupFace_program_eq] at hL) p (List.mem_cons_of_mem _ hp))

theorem cupsAt_program (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record), (Record.cupsAt P fi ps s).program = s.program
  | [], _ => rfl
  | pos :: ps, s => (cupsAt_program P fi ps _).trans (cupFace_program_eq s P fi pos)

theorem cupsAt_formsWiresLe (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record), s.FormsWiresLe Z →
    (Record.cupsAt P fi ps s).FormsWiresLe Z
  | [], _, h => h
  | pos :: ps, _, h => cupsAt_formsWiresLe P fi ps _ (cupFace_formsWiresLe h P fi pos)

theorem contentStep_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (V : WBVisitKeys) (r : Record) (fi : ℕ) (s : Record)
    (hr : r.program.length ≤ s.program.length)
    (hN : (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))).length * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) s (V.contentStep r ops fi s) := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have g₁ := rotItems_grows (A := A) ops hW hR h2 fi
    (((Record.faceReading (r.faces.getD fi ([], [], 0))).take
      (V.shift r (V.faceCups r (r.faces.getD fi ([], [], 0))) (Record.faceReading (r.faces.getD fi ([], [], 0)))
        (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))).map r.itemOf) s
  have g₂ := cupsAt_grows (A := A) (L := L) (X := X) V.PQ fi
    (WBVisitKeys.cupPositions r (V.faceCups r (r.faces.getD fi ([], [], 0)))
      (WBVisitKeys.startReading (V.faceCups r (r.faces.getD fi ([], [], 0)))
        (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))) _ (fun hL pos hpos => by
      have hp := WBVisitKeys.cupPositions_le r _ _ pos hpos
      rw [WBVisitKeys.startReading_length] at hp
      have hl : r.program.length ≤ L := le_trans hr (le_trans g₁.program_length_le hL)
      exact hp.trans ((Nat.mul_le_mul_left _ (pow_le_pow_of_le' hl)).trans hN))
  split
  · exact g₁.trans (g₂.trans (rotItemFace_grows ops hW hR h2 _ fi _))
  · exact g₁.trans g₂

theorem contentStep_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (V : WBVisitKeys) (r : Record) (fi : ℕ)
    (s : Record) (h : s.FormsWiresLe Z) : (V.contentStep r ops fi s).FormsWiresLe Z := by
  unfold WBVisitKeys.contentStep
  dsimp only
  have h₂ : ∀ its ps, (Record.cupsAt V.PQ fi ps (Record.rotItems ops fi its s)).FormsWiresLe Z := fun its ps =>
    cupsAt_formsWiresLe V.PQ fi ps _ (rotItems_formsWiresLe ops hWZ fi its s h)
  split
  · exact rotItemFace_formsWiresLe ops hWZ (h₂ _ _) fi _
  · exact h₂ _ _

theorem visitFold_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (V : WBVisitKeys) (r : Record)
    (hN : ∀ fi, (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))).length * 2 ^ L ≤ X) :
    ∀ (l : List ℕ) (s : Record), r.program.length ≤ s.program.length →
      Grows L (ENode.SizeOK X A) s (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s, _ => Grows.refl L _ s
  | fi :: l, s, hr => by
    have g := contentStep_grows (A := A) ops hW hR h2 V r fi s hr (hN fi)
    exact g.trans (visitFold_grows hW hR h2 V r hN l _ (le_trans hr g.program_length_le))

theorem visitFold_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (V : WBVisitKeys) (r : Record) :
    ∀ (l : List ℕ) (s : Record), s.FormsWiresLe Z →
      (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s).FormsWiresLe Z
  | [], _, h => h
  | fi :: l, s, h => visitFold_formsWiresLe hWZ V r l _ (contentStep_formsWiresLe ops hWZ V r fi s h)

theorem visitRecord_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (V : WBVisitKeys) (r : Record) (hX : (V.visitRecord r ops).items * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (V.visitRecord r ops) := by
  have hN := fun fi => (Nat.mul_le_mul_right (2 ^ L) (V.faceAfter_reading_le r ops fi)).trans hX
  unfold WBVisitKeys.visitRecord
  exact (Grows.of_eq rfl rfl le_rfl).trans (visitFold_grows ops hW hR h2 V r hN _ _ le_rfl)

theorem visitRecord_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (V : WBVisitKeys) (r : Record)
    (h : r.FormsWiresLe Z) : (V.visitRecord r ops).FormsWiresLe Z :=
  visitFold_formsWiresLe ops hWZ V r _ _ (formsWiresLe_of_forms rfl h)

end Steps

/-! ## The host visit -/

section Visit

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {X A L Z : ℕ}

/-- **The host visit grows the record** (proof of Lemma 14.23): when `2^L` and the items of the record after the
visit, times `2^L`, are at most `X` and the rotations stay within `X`, its new nodes of the expressions have their
free numbers at most `X` and no detached tree, once the program after it has at most `L` nodes. -/
theorem visitRec_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (h2 : 2 ^ L ≤ X) (r : Record) (i : ℕ) (hX : (Record.visitRec ops r i).items * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (Record.visitRec ops r i) := by
  unfold Record.visitRec at hX ⊢
  split
  · next h => simp only [h, ↓reduceIte] at hX; exact visitRecord_grows ops hW hR h2 _ r hX
  · exact Grows.refl L _ r

/-- **The host visit keeps the wires of the stored forms at most `Z`**, when the rotations do. -/
theorem visitRec_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (i : ℕ) (h : r.FormsWiresLe Z) :
    (Record.visitRec ops r i).FormsWiresLe Z := by
  unfold Record.visitRec
  split
  · exact visitRecord_formsWiresLe ops hWZ _ r h
  · exact h

/-- **The host visit keeps the dart code, the exponent and the number of faces**; its trees are those of the record
after the visit of the trees (`WBVisitKeys.visitBase`), or the old ones when no stack stands on the stem. -/
theorem visitRec_fields (r : Record) (i : ℕ) :
    (Record.visitRec ops r i).graph = r.graph ∧ (Record.visitRec ops r i).q = r.q ∧
      (Record.visitRec ops r i).faces.length = r.faces.length ∧
      ((Record.visitRec ops r i).rtrees = r.rtrees ∨
        (r.hasQ i = true ∧ (Record.visitRec ops r i).rtrees = ((r.wbVisitKeys i).visitBase r).rtrees)) := by
  unfold Record.visitRec
  split
  · next h =>
    have hk := (r.wbVisitKeys i).shapeKept_visitRecord r ops
    have hl := congrArg List.length ((r.wbVisitKeys i).visitRecord_shape r ops)
    simp only [List.length_map] at hl
    refine ⟨hk.graph, hk.q, hl, Or.inr ⟨h, ?_⟩⟩
    unfold Record.rtrees; rw [hk.vertexTrees, hk.stretches]
  · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩

end Visit

/-! ## The trees -/

theorem RTree.two_le_code : ∀ t : RTree, 2 ≤ t.code.length
  | .equality _ => by simp [RTree.code]
  | .crossing _ _ _ _ => by simp [RTree.code]
  | .readout _ _ _ _ => by simp [RTree.code]
  | .corner _ => by simp [RTree.code]

mutual
theorem RTree.payload_dropKey {P : ℕ} (κ : ℕ) : ∀ t : RTree, t.Payload P → (t.dropKey κ).Payload P
  | .equality cs, h => RForest.payload_dropKey κ cs h
  | .crossing _ _ _ c, h => by
      simp only [RTree.dropKey]
      split
      · exact RTree.payload_dropKey κ c h.2.2
      · exact ⟨h.1, h.2.1, RTree.payload_dropKey κ c h.2.2⟩
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.payload_dropKey {P : ℕ} (κ : ℕ) : ∀ cs : RForest, cs.Payload P → (cs.dropKey κ).Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_dropKey κ t h.1, RForest.payload_dropKey κ rest h.2⟩
end

mutual
theorem RTree.code_dropKey (κ : ℕ) : ∀ t : RTree, (t.dropKey κ).code.length ≤ t.code.length
  | .equality cs => by
      have h₁ := RForest.code_dropKey κ cs
      have h₂ := RForest.length_dropKey κ cs
      simp only [RTree.dropKey, RTree.code, List.length_cons, h₂]
      omega
  | .crossing _ _ _ c => by
      have h₁ := RTree.code_dropKey κ c
      simp only [RTree.dropKey]
      split <;> (try simp only [RTree.code, List.length_cons]) <;> omega
  | .readout _ _ _ _ => by simp [RTree.dropKey, RTree.code]
  | .corner _ => by simp [RTree.dropKey, RTree.code]

theorem RForest.code_dropKey (κ : ℕ) : ∀ cs : RForest, (cs.dropKey κ).code.length ≤ cs.code.length
  | .nil => by simp [RForest.dropKey, RForest.code]
  | .cons t rest => by
      have h₁ := RTree.code_dropKey κ t
      have h₂ := RForest.code_dropKey κ rest
      simp only [RForest.dropKey, RForest.code, List.length_append]
      omega

theorem RForest.length_dropKey (κ : ℕ) : ∀ cs : RForest, (cs.dropKey κ).length = cs.length
  | .nil => rfl
  | .cons _ rest => by simp [RForest.dropKey, RForest.length, RForest.length_dropKey κ rest]
end

mutual
theorem RTree.payload_visitLeaves {P : ℕ} (g : ℕ → Option ℕ) (PQ : ℕ) (hg : ∀ c κ, g c = some κ → κ ≤ P)
    (hP : PQ ≤ P) : ∀ t : RTree, t.Payload P → (t.visitLeaves g PQ).Payload P
  | .equality cs, h => RForest.payload_visitLeaves g PQ hg hP cs h
  | .crossing _ _ _ c, h => ⟨h.1, h.2.1, RTree.payload_visitLeaves g PQ hg hP c h.2.2⟩
  | .readout _ _ _ _, h => h
  | .corner c, h => by
      simp only [RTree.visitLeaves]
      split
      · next κ hκ => exact ⟨hg c κ hκ, hP, h⟩
      · exact h

theorem RForest.payload_visitLeaves {P : ℕ} (g : ℕ → Option ℕ) (PQ : ℕ) (hg : ∀ c κ, g c = some κ → κ ≤ P)
    (hP : PQ ≤ P) : ∀ cs : RForest, cs.Payload P → (cs.visitLeaves g PQ).Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_visitLeaves g PQ hg hP t h.1, RForest.payload_visitLeaves g PQ hg hP rest h.2⟩
end

mutual
theorem RTree.code_visitLeaves (g : ℕ → Option ℕ) (PQ : ℕ) :
    ∀ t : RTree, (t.visitLeaves g PQ).code.length ≤ 3 * t.code.length
  | .equality cs => by
      have h₁ := RForest.code_visitLeaves g PQ cs
      have h₂ := RForest.length_visitLeaves g PQ cs
      simp only [RTree.visitLeaves, RTree.code, List.length_cons, h₂]
      omega
  | .crossing _ _ _ c => by
      have h₁ := RTree.code_visitLeaves g PQ c
      simp only [RTree.visitLeaves, RTree.code, List.length_cons]
      omega
  | .readout _ _ _ _ => by simp [RTree.visitLeaves, RTree.code]
  | .corner c => by
      simp only [RTree.visitLeaves]
      split <;> simp [RTree.code]

theorem RForest.code_visitLeaves (g : ℕ → Option ℕ) (PQ : ℕ) :
    ∀ cs : RForest, (cs.visitLeaves g PQ).code.length ≤ 3 * cs.code.length
  | .nil => by simp [RForest.visitLeaves, RForest.code]
  | .cons t rest => by
      have h₁ := RTree.code_visitLeaves g PQ t
      have h₂ := RForest.code_visitLeaves g PQ rest
      simp only [RForest.visitLeaves, RForest.code, List.length_append]
      omega

theorem RForest.length_visitLeaves (g : ℕ → Option ℕ) (PQ : ℕ) :
    ∀ cs : RForest, (cs.visitLeaves g PQ).length = cs.length
  | .nil => rfl
  | .cons _ rest => by simp [RForest.visitLeaves, RForest.length, RForest.length_visitLeaves g PQ rest]
end

theorem treesCode_append (l₁ l₂ : List RTree) : treesCode (l₁ ++ l₂) = treesCode l₁ + treesCode l₂ := by
  simp [treesCode, List.sum_append]

theorem treesCode_flatMap {α : Type} (f : α → List RTree) :
    ∀ l : List α, treesCode (l.flatMap f) = (l.map fun a => treesCode (f a)).sum
  | [] => by simp [treesCode]
  | a :: l => by rw [List.flatMap_cons, treesCode_append, treesCode_flatMap f l]; simp

theorem treesCode_map_le {α : Type} (l : List α) (f g : α → RTree) (c : ℕ)
    (h : ∀ a ∈ l, (f a).code.length ≤ c * (g a).code.length) : treesCode (l.map f) ≤ c * treesCode (l.map g) := by
  simp only [treesCode, List.map_map]
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun a ha => h a ha

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

theorem visitKeyBound_le {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P) : r.visitKeyBound ≤ P + 1 := by
  unfold Record.visitKeyBound
  have : (r.rtrees.flatMap RTree.keys).foldr max 0 ≤ P := by
    refine foldr_max_le fun x hx => ?_
    obtain ⟨t, ht', hk'⟩ := List.mem_flatMap.1 hx
    exact keys_payload t (ht t ht') x hk'
  omega

theorem leafKey_le : ∀ c κ, V.leafKey r c = some κ → κ ≤ V.b + r.graph.count := by
  intro c κ h
  unfold leafKey at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.mem_range.1 (List.mem_of_find?_eq_some hx)
  unfold cornerKey
  omega

/-- The bound of the numbers of the trees after the visit. -/
def treeBound (P : ℕ) : ℕ := P + 1 + r.graph.count * (r.hangCount + 1)

theorem vertexTree_payload {P : ℕ} (hb : V.b ≤ P + 1) (hP : V.PQ ≤ P) {v : ℕ × RTree}
    (hv : v.1 < r.graph.count) (ht : v.2.Payload P) : (V.vertexTree r v).2.Payload (treeBound r P) := by
  have hc : P + 1 + r.graph.count ≤ treeBound r P := by
    unfold treeBound; nlinarith
  have hg : ∀ c κ, V.leafKey r c = some κ → κ ≤ treeBound r P := fun c κ h =>
    (V.leafKey_le r c κ h).trans (by omega)
  have hin := RTree.payload_visitLeaves (V.leafKey r) V.PQ hg (by omega) _
    (RTree.payload_dropKey V.kQ v.2 (ht.mono (by omega)))
  unfold vertexTree
  dsimp only
  split
  · exact ⟨by unfold cornerKey; omega, by omega, hin⟩
  · exact hin

theorem le_hangCount {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) : s.2.length ≤ r.hangCount := by
  unfold Record.hangCount
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : ℕ × List (Bool × RTree) => s.2.length) hs)

theorem stretchAfter_payload {P : ℕ} (hb : V.b ≤ P + 1) (hP : V.PQ ≤ P) {s : ℕ × List (Bool × RTree)}
    (hs : s ∈ r.stretches) (hlt : s.1 < r.graph.count) (ht : ∀ t ∈ s.2, t.2.Payload P) :
    ∀ t ∈ (V.stretchAfter r s).2, t.2.Payload (treeBound r P) := by
  have hle := le_hangCount r hs
  have hPT : P ≤ treeBound r P := by unfold treeBound; omega
  unfold stretchAfter
  split
  · intro t htm
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 htm
    have hj' : j + 1 ≤ r.hangCount := by omega
    have hm : r.graph.count * (j + 1) ≤ r.graph.count * r.hangCount := Nat.mul_le_mul_left _ hj'
    refine ⟨?_, by omega, (ht _ (List.getElem_mem hj)).mono hPT⟩
    have hp : r.graph.count * (r.hangCount + 1) = r.graph.count * r.hangCount + r.graph.count := by ring
    unfold fringeKey treeBound
    omega
  · exact fun t htm => (ht t htm).mono hPT

theorem visitBase_trees {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P) (hb : V.b ≤ P + 1) (hP : V.PQ ≤ P)
    (hroot : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count) (hstr : ∀ s ∈ r.stretches, s.1 < r.graph.count) :
    ∀ t ∈ (V.visitBase r).rtrees, t.Payload (treeBound r P) := by
  intro t htm
  simp only [Record.rtrees, visitBase, List.mem_append, List.mem_map, List.mem_flatMap] at htm
  rcases htm with ⟨w, ⟨v, hv, rfl⟩, rfl⟩ | ⟨s', ⟨s, hs, rfl⟩, ⟨u, hu, rfl⟩⟩
  · exact V.vertexTree_payload r hb hP (hroot v hv) (ht _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
  · exact V.stretchAfter_payload r hb hP hs (hstr s hs) (fun t' ht' => ht _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨s, hs, List.mem_map_of_mem ht'⟩))) u hu

theorem visitBase_treesCode : treesCode (V.visitBase r).trees ≤ 5 * treesCode r.trees := by
  have e : ∀ s : Record, s.trees = s.vertexTrees.map Prod.snd ++ s.stretches.flatMap fun s => s.2.map Prod.snd :=
    fun _ => rfl
  rw [e, e, treesCode_append, treesCode_append, treesCode_flatMap, treesCode_flatMap]
  simp only [visitBase, List.map_map]
  have h₁ : treesCode (r.vertexTrees.map (Prod.snd ∘ V.vertexTree r)) ≤
      5 * treesCode (r.vertexTrees.map Prod.snd) := by
    refine treesCode_map_le _ _ _ _ fun v _ => ?_
    have h₀ := RTree.two_le_code v.2
    have hd := RTree.code_dropKey V.kQ v.2
    have hl := RTree.code_visitLeaves (V.leafKey r) V.PQ (v.2.dropKey V.kQ)
    show ((V.vertexTree r v).2).code.length ≤ 5 * v.2.code.length
    unfold vertexTree
    dsimp only
    split <;> (try simp only [RTree.code, List.length_cons]) <;> omega
  have h₂ : (r.stretches.map ((fun s => treesCode (s.2.map Prod.snd)) ∘ V.stretchAfter r)).sum ≤
      5 * (r.stretches.map fun s => treesCode (s.2.map Prod.snd)).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun s _ => ?_
    simp only [Function.comp_apply, stretchAfter]
    split
    · have hc : ((s.2.mapIdx fun j t => (t.1, RTree.crossing (V.fringeKey r s.1 j) V.PQ false t.2)).map
          Prod.snd).map (fun t => t.code.length) = s.2.map fun t => t.2.code.length + 4 := by
        refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
        simp [List.getElem_mapIdx, RTree.code]
      have : treesCode ((s.2.mapIdx fun j t => (t.1, RTree.crossing (V.fringeKey r s.1 j) V.PQ false t.2)).map
          Prod.snd) = (s.2.map fun t => t.2.code.length + 4).sum := by
        unfold treesCode; rw [hc]
      rw [this]
      unfold treesCode
      rw [List.map_map, ← List.sum_map_mul_left]
      refine List.sum_le_sum fun t _ => ?_
      have := RTree.two_le_code t.2
      simp only [Function.comp_apply]
      omega
    · omega
  omega

/-- The node of the crossing of the visit is a number of a tree. -/
theorem wbVisitKeys_PQ_le {P : ℕ} (ht : ∀ v ∈ r.vertexTrees, v.2.Payload P) (i : ℕ) : (r.wbVisitKeys i).PQ ≤ P := by
  have hT : (r.wbTreeAt (r.graph.F i)).Payload P := by
    unfold Record.wbTreeAt
    have key : ∀ o : Option (ℕ × RTree), (∀ v, o = some v → v ∈ r.vertexTrees) →
        ((o.map Prod.snd).getD (.corner 0)).Payload P := by
      intro o ho
      cases o with
      | none => exact Nat.zero_le P
      | some v => exact ht v (ho v rfl)
    exact key _ fun v hv => List.mem_of_find?_eq_some hv
  have hS : (r.stemQ i).Payload P := by
    unfold Record.stemQ
    generalize r.wbTreeAt (r.graph.F i) = T at hT ⊢
    rcases T with cs | _ | _ | _
    · rcases cs with _ | ⟨T, _⟩
      · exact hT
      · exact hT.1
    all_goals exact hT
  unfold Record.wbVisitKeys
  generalize r.stemQ i = T at hS ⊢
  rcases T with _ | _ | _ | _
  · exact Nat.zero_le P
  · exact hS.2.1
  all_goals exact Nat.zero_le P

theorem wbVisitKeys_b (i : ℕ) : (r.wbVisitKeys i).b = r.visitKeyBound := by
  unfold Record.wbVisitKeys
  split <;> rfl

end WBVisitKeys

section VisitTrees

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The trees after the host visit** have their numbers at most the bound `P` of the numbers of the trees, plus one,
plus the darts times one more than the hanging trees, when the roots of the vertices and the edges of the stretches
are darts. -/
theorem visitRec_trees {r : Record} {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P)
    (hroot : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count) (hstr : ∀ s ∈ r.stretches, s.1 < r.graph.count) (i : ℕ) :
    ∀ t ∈ (Record.visitRec ops r i).rtrees, t.Payload (P + 1 + r.graph.count * (r.hangCount + 1)) := by
  rcases (visitRec_fields ops r i).2.2.2 with h | ⟨-, h⟩
  · rw [h]; exact fun t htm => (ht t htm).mono (by omega)
  · rw [h]
    exact (r.wbVisitKeys i).visitBase_trees r ht
      (by rw [WBVisitKeys.wbVisitKeys_b]; exact WBVisitKeys.visitKeyBound_le r ht)
      (WBVisitKeys.wbVisitKeys_PQ_le r (fun v hv => ht _ (List.mem_append_left _ (List.mem_map_of_mem hv))) i)
      hroot hstr

/-- **The tokens of the trees after the host visit**: at most five times those before. -/
theorem visitRec_treesCode (r : Record) (i : ℕ) :
    treesCode (Record.visitRec ops r i).trees ≤ 5 * treesCode r.trees := by
  have e : ∀ s : Record, s.trees = s.rtrees := fun _ => rfl
  rcases (visitRec_fields ops r i).2.2.2 with h | ⟨-, h⟩
  · rw [e, h, ← e]; omega
  · rw [e, h, ← e]; exact (r.wbVisitKeys i).visitBase_treesCode r

end VisitTrees

end SymPlGH.Paper.Section14Record
