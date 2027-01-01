module

public import SymPlGH.Paper.Section14RecordMoveSizeUbWrap
public import SymPlGH.Paper.Section14RecordMoveWBClearGraph
public import SymPlGH.Paper.Section14RecordMoveSizeLeafPipe
public import SymPlGH.Paper.Section14RecordMoveM2FacesPieces

/-!
# The numbers written by the clearing of a white bigon (proof of Lemma 14.23)

The clearing of the white bigon at the dart `i` (`Record.wbClearRec`): the two vertices cleared, the two passes and
the flip. When the records between its steps keep the invariants between the stages (for the keys of their items and
their stretches), the face of `i` has its form before each pass, and the items of the records and of the moved
stretches are at most `I`, it appends to the record within the bounds of Lemma 14.23 once `3 I 2^L ≤ X`, writes at
most two more forms, keeps the faces, the dart code and the exponent, and its trees have their numbers at most
`64 Y + 24 L + 76 T + 151` and at most `1485 T + 1296` tokens, for a record of numbers at most `Y` with `T` nodes of
trees (`wbClearRec_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem treeNodes_le_treesCode (r : Record) : r.treeNodes ≤ treesCode r.trees := by
  rw [Record.treeNodes_eq_sum]
  unfold treesCode
  exact List.sum_le_sum fun t _ => RTree.nodes_le_code_length t

theorem ritems_le_code (t : RTree) : t.ritems.length ≤ 2 * t.code.length :=
  (ritems_length_le t).trans (by have := RTree.nodes_le_code_length t; omega)

theorem sum_ritems_le_treesCode (ts : List RTree) : (ts.map fun t => t.ritems.length).sum ≤ 2 * treesCode ts := by
  induction ts with
  | nil => simp [treesCode]
  | cons t ts ih =>
    have := ritems_le_code t
    simp only [List.map_cons, List.sum_cons, treesCode_cons] at ih ⊢
    omega

/-- **The items of keyed readings are at most twice the tokens of the trees.** -/
theorem items_le_treesCode {r : Record} (hk : r.ItemsKeyed) : r.items ≤ 2 * treesCode r.trees := by
  have h₁ := Record.items_le r hk
  rw [← Record.rtrees_ritems] at h₁
  exact h₁.trans (sum_ritems_le_treesCode r.rtrees)

/-- **The pieces of a moved stretch are at most twice the tokens of the trees.** -/
theorem pieces_le_treesCode (r : Record) (k : ℕ) :
    (intervalPieces (r.passFz k)).length ≤ 2 * treesCode r.trees := by
  have e : (intervalPieces (r.passFz k)).length = ((r.passFz k).map fun f => f.2.ritems.length).sum := by
    simp [intervalPieces, List.length_flatMap, RTree.length_pieces]
  rw [e]
  refine le_trans ?_ (sum_ritems_le_treesCode r.trees)
  unfold Record.passFz Record.stretchOf
  rcases h : r.stretches.lookup (r.graph.L k) with _ | ss
  · simp
  · simp only [Option.getD_some]
    have hm := mem_of_lookup_eq_some h
    have h₁ : ((ss.map Prod.snd).map fun t => t.ritems.length).sum ≤
        ((r.stretches.flatMap fun s => s.2.map Prod.snd).map fun t => t.ritems.length).sum := by
      rw [sum_flatMap_eq]
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : ℕ × List (Bool × RTree) =>
        ((s.2.map Prod.snd).map fun t => t.ritems.length).sum) hm)
    have h₂ : (r.trees.map fun t => t.ritems.length).sum = ((r.vertexTrees.map Prod.snd).map fun t => t.ritems.length).sum +
        ((r.stretches.flatMap fun s => s.2.map Prod.snd).map fun t => t.ritems.length).sum := Record.trees_sum r _
    simp only [List.map_map, Function.comp_def] at h₁ ⊢
    omega

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The parts of the clearing of a white bigon.** -/
theorem wbClearRec_partsI {r : Record} {i Y Z X L T I : ℕ} (hOld : r.Old Y) (hTN : r.treeNodes ≤ T)
    (hforms : r.FormsWiresLe Z)
    (hSa : StageInv K letters (r.clearVertex i))
    (hSb : StageInv K letters ((r.clearVertex i).clearVertex (r.graph.F i)))
    (hSc : StageInv K letters (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i))
    (hFb : ∃ g ∈ ((r.clearVertex i).clearVertex (r.graph.F i)).forms,
      g.node = (((r.clearVertex i).clearVertex (r.graph.F i)).faceGet
        (((r.clearVertex i).clearVertex (r.graph.F i)).diskIdx i)).2.2)
    (hFc : ∃ g ∈ (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).forms,
      g.node = ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).faceGet
        ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).diskIdx i)).2.2)
    (hIa : (r.clearVertex i).items ≤ I) (hIb : ((r.clearVertex i).clearVertex (r.graph.F i)).items ≤ I)
    (hIc : (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).items ≤ I)
    (hId : ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).wbPassLast
      ops (r.graph.Linv (r.graph.Linv i)) i).items ≤ I)
    (hP₁ : (intervalPieces (((r.clearVertex i).clearVertex (r.graph.F i)).passFz (r.graph.Linv (r.graph.R i)))).length
      ≤ I)
    (hP₂ : (intervalPieces ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i).passFz (r.graph.Linv (r.graph.Linv i)))).length ≤ I)
    (hL : (Record.wbClearRec ops r i).program.length ≤ L)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (hX : 3 * I * 2 ^ L ≤ X) (h2 : 2 ^ L ≤ X) :
    r.AppendsOK L X (Record.wbClearRec ops r i) ∧
      (Record.wbClearRec ops r i).forms.length ≤ r.forms.length + 2 ∧
      (Record.wbClearRec ops r i).faces.length = r.faces.length ∧
      (Record.wbClearRec ops r i).FormsWiresLe Z ∧
      (∀ t ∈ (Record.wbClearRec ops r i).rtrees, t.Payload (64 * Y + 24 * L + 76 * T + 151)) ∧
      treesCode (Record.wbClearRec ops r i).trees ≤ 1485 * T + 1296 ∧
      treesCode (r.clearVertex i).trees ≤ 15 * T + 12 ∧
      treesCode ((r.clearVertex i).clearVertex (r.graph.F i)).trees ≤ 165 * T + 144 ∧
      treesCode (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).trees
        ≤ 495 * T + 432 ∧
      treesCode ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).wbPassLast
        ops (r.graph.Linv (r.graph.Linv i)) i).trees ≤ 1485 * T + 1296 := by
  set ra := r.clearVertex i with hra
  set rb := ra.clearVertex (r.graph.F i) with hrb
  set rc := rb.wbPassFirst ops (r.graph.Linv (r.graph.R i)) i with hrc
  set rd := rc.wbPassLast ops (r.graph.Linv (r.graph.Linv i)) i with hrd
  have e₁ : Record.wbClearRec ops r i = rd.flipStem (r.graph.F i) := rfl
  rw [e₁] at hL ⊢
  -- the steps append
  have a₁ : r.AppendsOK L X ra :=
    Record.AppendsOK.of_grows (clearVertex_grows r i ((Nat.mul_le_mul_right _ hIa).trans (by nlinarith)))
  have a₂ : ra.AppendsOK L X rb :=
    Record.AppendsOK.of_grows (clearVertex_grows ra _ ((Nat.mul_le_mul_right _ hIb).trans (by nlinarith)))
  have hX₃ : (rc.items + rb.items + (intervalPieces (rb.passFz (r.graph.Linv (r.graph.R i)))).length) * 2 ^ L ≤ X :=
    (Nat.mul_le_mul_right (2 ^ L) (show rc.items + rb.items +
      (intervalPieces (rb.passFz (r.graph.Linv (r.graph.R i)))).length ≤ 3 * I by omega)).trans hX
  have hX₄ : (rd.items + rc.items + (intervalPieces (rc.passFz (r.graph.Linv (r.graph.Linv i)))).length) * 2 ^ L ≤ X :=
    (Nat.mul_le_mul_right (2 ^ L) (show rd.items + rc.items +
      (intervalPieces (rc.passFz (r.graph.Linv (r.graph.Linv i)))).length ≤ 3 * I by omega)).trans hX
  have a₃ : rb.AppendsOK L X rc := wbPassFirst_appends ops hW hR h2 rb (r.graph.Linv (r.graph.R i)) i hX₃
  have a₄ : rc.AppendsOK L X rd := wbPassLast_appends ops hW hR h2 rc (r.graph.Linv (r.graph.Linv i)) i hX₄
  have a₅ : rd.AppendsOK L X (rd.flipStem (r.graph.F i)) := flipStem_appends rd _
  have hLd : rd.program.length ≤ L := le_trans a₅.program_length_le hL
  have hLc : rc.program.length ≤ L := le_trans a₄.program_length_le hLd
  have hLb : rb.program.length ≤ L := le_trans a₃.program_length_le hLc
  have hLa : ra.program.length ≤ L := le_trans a₂.program_length_le hLb
  -- the forms
  have f₁ : ra.forms.length = r.forms.length := (clearVertex_forms r i).1
  have f₂ : rb.forms.length = ra.forms.length := (clearVertex_forms ra _).1
  have f₃ : rc.forms.length ≤ rb.forms.length + 1 := wbPassFirst_forms_le ops rb (r.graph.Linv (r.graph.R i)) i hFb
  have f₄ : rd.forms.length ≤ rc.forms.length + 1 := wbPassLast_forms_le ops rc (r.graph.Linv (r.graph.Linv i)) i hFc
  have f₅ := flipStem_forms rd (r.graph.F i)
  -- the wires
  have w₁ : ra.FormsWiresLe Z := fun g hg => by
    obtain ⟨g₀, hg₀, e₁, e₂⟩ := (clearVertex_forms r i).2 g hg
    exact ⟨e₁ ▸ (hforms g₀ hg₀).1, e₂ ▸ (hforms g₀ hg₀).2⟩
  have w₂ : rb.FormsWiresLe Z := fun g hg => by
    obtain ⟨g₀, hg₀, e₁, e₂⟩ := (clearVertex_forms ra _).2 g hg
    exact ⟨e₁ ▸ (w₁ g₀ hg₀).1, e₂ ▸ (w₁ g₀ hg₀).2⟩
  have w₃ : rc.FormsWiresLe Z := wbPassFirst_formsWiresLe ops hWZ rb (r.graph.Linv (r.graph.R i)) i w₂
  have w₄ : rd.FormsWiresLe Z := wbPassLast_formsWiresLe ops hWZ rc (r.graph.Linv (r.graph.Linv i)) i w₃
  -- the graphs
  have g₁ : ra.graph = r.graph := Record.clearVertex_graph r i
  have g₂ : rb.graph = r.graph := (Record.clearVertex_graph ra _).trans g₁
  have g₃ : rc.graph = r.graph := (Record.wbPassFirst_graph ops rb (r.graph.Linv (r.graph.R i)) i).trans g₂
  have hn₀ : ∀ j, r.graph.cornerNames.getD j 0 ≤ Y := fun j => hOld.name_le j
  -- the trees
  have hfk : r.freshKey ≤ Y + 1 := freshKey_le hOld.tree_payload hOld.items_key
  have hta0 : ∀ t ∈ ra.trees, t.Payload (Y + 3 * r.freshKey + 2 + ra.program.length + r.treeNodes) :=
    clearVertex_trees hOld.tree_payload hn₀ i
  have hta : ∀ t ∈ ra.rtrees, t.Payload (4 * Y + L + T + 5) := fun t ht => (hta0 t ht).mono (by omega)
  have hca : treesCode ra.trees ≤ 15 * T + 12 := by
    have : treesCode ra.trees ≤ treesCode r.trees + 10 * r.treeNodes + 12 := clearVertex_treesCode r i
    have a₃ := treesCode_le r.trees
    rw [← Record.treeNodes_eq_sum] at a₃
    omega
  have hka : ∀ it ∈ ra.allItems, it.key ≤ 4 * Y + L + T + 5 := keys_le_of_items hSa.itemsOfTrees hta
  have hfka : ra.freshKey ≤ 4 * Y + L + T + 6 := freshKey_le hta hka
  have hna : ∀ j, ra.graph.cornerNames.getD j 0 ≤ 4 * Y + L + T + 5 := fun j => by
    rw [g₁]; have := hn₀ j; omega
  have hTa : ra.treeNodes ≤ 15 * T + 12 := (treeNodes_le_treesCode ra).trans hca
  have htb0 : ∀ t ∈ rb.trees, t.Payload (4 * Y + L + T + 5 + 3 * ra.freshKey + 2 + rb.program.length + ra.treeNodes) :=
    clearVertex_trees hta hna _
  have htb : ∀ t ∈ rb.rtrees, t.Payload (16 * Y + 5 * L + 19 * T + 37) := fun t ht => (htb0 t ht).mono (by omega)
  have hcb : treesCode rb.trees ≤ 165 * T + 144 := by
    have : treesCode rb.trees ≤ treesCode ra.trees + 10 * ra.treeNodes + 12 := clearVertex_treesCode ra (r.graph.F i)
    omega
  have hkb : ∀ it ∈ rb.allItems, it.key ≤ 16 * Y + 5 * L + 19 * T + 37 := keys_le_of_items hSb.itemsOfTrees htb
  have hnb : ∀ j, rb.graph.cornerNames.getD j 0 ≤ 16 * Y + 5 * L + 19 * T + 37 := fun j => by
    rw [g₂]; have := hn₀ j; omega
  have htc0 : ∀ t ∈ rc.rtrees, t.Payload (2 * (16 * Y + 5 * L + 19 * T + 37) + 1 + rc.program.length) :=
    wbPassFirst_trees ops rb (r.graph.Linv (r.graph.R i)) i htb hnb hkb
  have htc : ∀ t ∈ rc.rtrees, t.Payload (32 * Y + 11 * L + 38 * T + 75) := fun t ht => (htc0 t ht).mono (by omega)
  have hcc : treesCode rc.trees ≤ 495 * T + 432 := by
    have : treesCode rc.trees ≤ 3 * treesCode rb.trees :=
      wbPassFirst_treesCode ops rb (r.graph.Linv (r.graph.R i)) i hSb.stretchesKeyed.1
    omega
  have hkc : ∀ it ∈ rc.allItems, it.key ≤ 32 * Y + 11 * L + 38 * T + 75 := keys_le_of_items hSc.itemsOfTrees htc
  have hnc : ∀ j, rc.graph.cornerNames.getD j 0 ≤ 32 * Y + 11 * L + 38 * T + 75 := fun j => by
    rw [g₃]; have := hn₀ j; omega
  have htd0 : ∀ t ∈ rd.rtrees, t.Payload (2 * (32 * Y + 11 * L + 38 * T + 75) + 1 + rd.program.length) :=
    wbPassLast_trees ops rc (r.graph.Linv (r.graph.Linv i)) i htc hnc hkc
  have htd : ∀ t ∈ rd.rtrees, t.Payload (64 * Y + 23 * L + 76 * T + 151) := fun t ht => (htd0 t ht).mono (by omega)
  have hcd : treesCode rd.trees ≤ 1485 * T + 1296 := by
    have : treesCode rd.trees ≤ 3 * treesCode rc.trees :=
      wbPassLast_treesCode ops rc (r.graph.Linv (r.graph.Linv i)) i hSc.stretchesKeyed.1
    omega
  refine ⟨((((a₁.trans a₂).trans a₃).trans a₄).trans a₅), by rw [f₅]; omega, ?_, by
      intro g hg; rw [f₅] at hg; exact w₄ g hg,
    fun t ht => (flipStem_trees rd _ htd t ht).mono (by omega), by rw [flipStem_treesCode]; exact hcd, hca, hcb, hcc,
    hcd⟩
  rw [flipStem_faces_length, wbPassLast_faces_length, wbPassFirst_faces_length, faces_length_clearVertex,
    faces_length_clearVertex]

/-- **The parts of the clearing of a white bigon**, the items counted by the tokens of the trees. -/
theorem wbClearRec_parts {r : Record} {i Y Z X L T : ℕ} (hOld : r.Old Y) (hTN : r.treeNodes ≤ T)
    (hforms : r.FormsWiresLe Z)
    (hSa : StageInv K letters (r.clearVertex i))
    (hSb : StageInv K letters ((r.clearVertex i).clearVertex (r.graph.F i)))
    (hSc : StageInv K letters (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i))
    (hSd : StageInv K letters ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
      (r.graph.Linv (r.graph.R i)) i).wbPassLast ops (r.graph.Linv (r.graph.Linv i)) i))
    (hFb : ∃ g ∈ ((r.clearVertex i).clearVertex (r.graph.F i)).forms,
      g.node = (((r.clearVertex i).clearVertex (r.graph.F i)).faceGet
        (((r.clearVertex i).clearVertex (r.graph.F i)).diskIdx i)).2.2)
    (hFc : ∃ g ∈ (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).forms,
      g.node = ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).faceGet
        ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).diskIdx i)).2.2)
    (hL : (Record.wbClearRec ops r i).program.length ≤ L)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (hX : 3 * (2970 * T + 2592) * 2 ^ L ≤ X) (h2 : 2 ^ L ≤ X) :
    r.AppendsOK L X (Record.wbClearRec ops r i) ∧
      (Record.wbClearRec ops r i).forms.length ≤ r.forms.length + 2 ∧
      (Record.wbClearRec ops r i).faces.length = r.faces.length ∧
      (Record.wbClearRec ops r i).FormsWiresLe Z ∧
      (∀ t ∈ (Record.wbClearRec ops r i).rtrees, t.Payload (64 * Y + 24 * L + 76 * T + 151)) ∧
      treesCode (Record.wbClearRec ops r i).trees ≤ 1485 * T + 1296 := by
  obtain ⟨I₀, hI₀⟩ : ∃ I₀, I₀ = (r.clearVertex i).items + ((r.clearVertex i).clearVertex (r.graph.F i)).items +
      (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).items +
      ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops (r.graph.Linv (r.graph.R i)) i).wbPassLast
        ops (r.graph.Linv (r.graph.Linv i)) i).items +
      (intervalPieces (((r.clearVertex i).clearVertex (r.graph.F i)).passFz (r.graph.Linv (r.graph.R i)))).length +
      (intervalPieces ((((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
        (r.graph.Linv (r.graph.R i)) i).passFz (r.graph.Linv (r.graph.Linv i)))).length := ⟨_, rfl⟩
  obtain ⟨-, -, -, -, -, -, ca, cb, cc, cd⟩ := wbClearRec_partsI ops (I := I₀) (X := 3 * I₀ * 2 ^ L + 2 ^ L + X)
    hOld hTN hforms hSa hSb hSc hFb hFc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hL
    (fun s Q b => (hW s Q b).trans (Nat.le_add_left _ _)) (fun R L Q => (hR R L Q).trans (Nat.le_add_left _ _)) hWZ
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have ia := items_le_treesCode hSa.keyed
  have ib := items_le_treesCode hSb.keyed
  have ic := items_le_treesCode hSc.keyed
  have id := items_le_treesCode hSd.keyed
  have p₁ := pieces_le_treesCode ((r.clearVertex i).clearVertex (r.graph.F i)) (r.graph.Linv (r.graph.R i))
  have p₂ := pieces_le_treesCode (((r.clearVertex i).clearVertex (r.graph.F i)).wbPassFirst ops
    (r.graph.Linv (r.graph.R i)) i) (r.graph.Linv (r.graph.Linv i))
  obtain ⟨a, f, g, w, t, c, -⟩ := wbClearRec_partsI ops (I := 2970 * T + 2592) hOld hTN hforms hSa hSb hSc hFb hFc
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hL hW hR hWZ hX h2
  exact ⟨a, f, g, w, t, c⟩

end SymPlGH.Paper.Section14Record
