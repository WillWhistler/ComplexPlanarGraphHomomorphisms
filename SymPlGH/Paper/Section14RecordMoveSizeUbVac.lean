module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedPipe
public import SymPlGH.Paper.Section14RecordMoveSizeLeafSteps
public import SymPlGH.Paper.Section14RecordMoveSizeClear
public import SymPlGH.Paper.Section14RecordMoveSizeUbWrap
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvCounts

/-!
# The numbers written by the vacuum step of the unshaded bigon (proof of Lemma 14.23)

The vacuum step at the dart `i` of the unshaded bigon (`Record.vacRec`) joins the letter of the left wire of the
stored form of the disk to the crossing on the leg of the deleted `Q`, writes the emitted vector of the disk, and
places the base vector in the face beyond the stem by a rotation, a juxtaposition and a rotation back. It grows the
record (`vacRec_grows`) with new nodes of free numbers at most `X` when the items of the record plus three, times
`2^L`, are at most `X`, the rotations, the gathering maps, the unit and the base vectors of wires at most `Z` stay
within `X`, and the wires of the stored forms are at most `Z`; it keeps these wires below `Z`
(`vacRec_formsWiresLe`), the dart code, the exponent and the number of faces (`vacRec_fields`). Its trees have their
numbers at most the old bound plus the nodes of the program plus two (`vacRec_trees`), with at most three times the
tokens (`vacRec_treesCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Letters and items -/

theorem itemsLetters'_le (r : Record) (Y : List RItem) : itemsLetters' r Y ≤ Y.length * 2 ^ r.program.length :=
  flatMap_itemWord_length_le r Y

theorem getD_mem_or {α : Type} (l : List α) (n : ℕ) (d : α) : l.getD n d ∈ l ∨ l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[n]? with _ | x
  · simp
  · exact Or.inl (List.mem_of_getElem? h)

theorem modify_flatten_le {α : Type} (h : List α → List α) (hh : ∀ x, (h x).length ≤ x.length + 1) :
    ∀ (ls : List (List α)) (n : ℕ), (ls.modify n h).flatten.length ≤ ls.flatten.length + 1
  | [], _ => by simp
  | l :: ls, 0 => by
    have := hh l
    simp only [List.modify_zero_cons, List.flatten_cons, List.length_append]
    omega
  | l :: ls, n + 1 => by
    have := modify_flatten_le h hh ls n
    simp only [List.modify_succ_cons, List.flatten_cons, List.length_append]
    omega

theorem vacInsert_items_le (r : Record) (i κQ pQ : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    (vacInsert r i κQ pQ f).2.1.flatten.length ≤ f.2.1.flatten.length + 2 := by
  have hA : ∀ (ls : List (List RItem)) (n : ℕ),
      (ls.modify n fun x => x ++ [⟨κQ, some false, pQ⟩]).flatten.length ≤ ls.flatten.length + 1 :=
    modify_flatten_le _ (fun x => by simp)
  have hB : ∀ (m : ℕ) (ls : List (List RItem)) (n : ℕ),
      (ls.modify n fun l => l.take m ++ ⟨κQ, some true, pQ⟩ :: l.drop m).flatten.length ≤ ls.flatten.length + 1 :=
    fun m => modify_flatten_le _ (fun x => by
      simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]; omega)
  unfold vacInsert
  dsimp only
  split_ifs <;> try dsimp only
  · exact (hB _ _ _).trans (by have := hA f.2.1 (f.1.idxOf (r.graph.vacPhi i)); omega)
  · exact (hA _ _).trans (by omega)
  · exact (hB _ _ _).trans (by omega)
  · omega

/-- **The reading of a face of the record after the joined crossing** has at most two more items than the record. -/
theorem vacTrees_reading_le (r : Record) (i : ℕ) (M : Letter) (fj : ℕ) :
    (Record.faceReading ((r.vacTrees i M).faces.getD fj ([], [], 0))).length ≤ r.items + 2 := by
  rw [faceReading_length]
  rcases getD_mem_or (r.vacTrees i M).faces fj ([], [], 0) with h | h
  · generalize (r.vacTrees i M).faces.getD fj ([], [], 0) = x at h ⊢
    unfold Record.vacTrees at h
    dsimp only at h
    split at h
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
      have := items_le_of_mem hf
      simp only [← List.map_flatten, List.length_map]
      omega
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
      have := items_le_of_mem hf
      have := vacInsert_items_le r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) f
      omega
  · rw [h]; simp

theorem vacSplit_length_le (r : Record) (i : ℕ) (M : Letter) :
    (r.vacSplit i M).1.length ≤ r.items + 3 ∧ (r.vacSplit i M).2.length ≤ r.items + 3 := by
  have h := vacTrees_reading_le r i M (r.vacFaceIdx (r.graph.vacKb i))
  unfold Record.vacSplit
  dsimp only
  constructor
  · rw [List.length_take]; omega
  · rcases r.vacCross i with _ | x <;> simp only [Option.map_none, Option.map_some, Option.toList_none,
      Option.toList_some, List.nil_append, List.singleton_append, List.length_cons, List.length_drop] <;> omega

/-! ## The steps grow the record -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {X A L Z : ℕ}

theorem vacPushWords_grows (s : Record) (ns : List (WordNode ℕ ℕ)) :
    Grows L (ENode.SizeOK X A) s (s.vacPushWords ns) :=
  Grows.push_program s ns

theorem vacSetContent_grows (s : Record) (fi c : ℕ) : Grows L (ENode.SizeOK X A) s (s.vacSetContent fi c) :=
  Grows.of_eq rfl rfl le_rfl

theorem vacSetForm_grows (s : Record) (c : ℕ) (g : BVForm) : Grows L (ENode.SizeOK X A) s (s.vacSetForm c g) :=
  Grows.of_eq rfl rfl (by simp [Record.vacSetForm])

theorem vacDiskStep_grows (uTag pA fi : ℕ) (fm : BVForm) (s : Record) (hu : uTag ≤ X)
    (hb : ∀ b ∈ fm.right, ops.baseTag b ≤ X ∧ ops.holdTag true b ≤ X) (h1 : 1 ≤ X) :
    Grows L (ENode.SizeOK X A) s (vacDiskStep ops uTag pA fi fm s) := by
  unfold vacDiskStep
  dsimp only
  refine (vacPushWords_grows s _).trans ((Grows.pushExprs _ fun _ e he => ?_).trans
    ((vacSetContent_grows _ _ _).trans (vacSetForm_grows _ _ _)))
  rcases hr : fm.right with _ | b
  · rw [hr] at he
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    repeat' (obtain rfl | he := he)
    all_goals (try subst he)
    all_goals exact ⟨by simp [ENode.FreeLe, hu], fun t w h => by simp at h⟩
  · rw [hr] at he
    have hbb := hb b hr
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    repeat' (obtain rfl | he := he)
    all_goals (try subst he)
    all_goals exact ⟨by simp [ENode.FreeLe, hbb.1, hbb.2, h1], fun t w h => by simp at h⟩

theorem vacRotStep_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (r₀ : Record) (Y : List RItem) (rf : Record × BVForm)
    (hk : rf.1.program.length ≤ L → itemsLetters' r₀ Y ≤ X) :
    Grows L (ENode.SizeOK X A) rf.1 (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact Grows.refl L _ _
  · refine (vacPushWords_grows _ _).trans (Grows.pushExprs _ fun hL => rotateNodes_sizeOK ops hW hR _ _ _ _ ?_)
    refine hk (le_trans ?_ hL)
    simp [Record.vacPushWords]

theorem vacRotStep_wiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) (hf : rf.2.WiresLe Z) : (vacRotStep ops r₀ Y rf).2.WiresLe Z := by
  unfold vacRotStep
  split
  · exact hf
  · exact rotateForm_wiresLe ops hWZ _ _ _

theorem vacRotStep_forms (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    (vacRotStep ops r₀ Y rf).1.forms = rf.1.forms := by
  unfold vacRotStep
  split
  · rfl
  · simp [Record.pushExprs_eq, Record.vacPushWords]

theorem vacJuxtStep_grows
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (hbt : ∀ a, a ≤ Z → ops.baseTag a ≤ X) (N pA : ℕ) (hN : N ≤ Z) (rf : Record × BVForm)
    (hf : rf.2.WiresLe Z) : Grows L (ENode.SizeOK X A) rf.1 (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  dsimp only
  have hNs : ∀ w ∈ (some N : Option ℕ), w ≤ Z := fun w hw => by
    simp only [Option.mem_def, Option.some.injEq] at hw; omega
  have hno : ∀ w ∈ (none : Option ℕ), w ≤ Z := fun w hw => by simp at hw
  refine (Grows.pushExprs _ fun _ e he => ?_).trans ((vacPushWords_grows _ _).trans
    ((Grows.pushExprs (l := [_]) _ fun _ e he => ?_).trans (Grows.pushExprs _ fun _ e he => ?_)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have hhN : ops.holdTag false N ≤ X := by
      unfold KitFormOps.holdTag
      exact hT _ _ _ _ (by simp [holdR]) (by simp [holdL, hN]) hno hno
    rcases he with rfl | rfl <;> exact ⟨by simp [ENode.FreeLe, hbt N hN, hhN], fun t w h => by simp at h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨hT _ _ _ _ hf.1 hf.2 hno hNs, fun t w h => by simp at h⟩
  · exact juxtNodes_sizeOK _ _ _ _ _ (hC _ _ _ _) e he

theorem vacJuxtStep_wiresLe
    (hGW : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      (∀ w ∈ ops.gatherR R₁ L₁ R₂ L₂, w ≤ Z) ∧ ∀ w ∈ ops.gatherL R₁ L₁ R₂ L₂, w ≤ Z)
    (N pA : ℕ) (hN : N ≤ Z) (rf : Record × BVForm) (hf : rf.2.WiresLe Z) :
    (vacJuxtStep ops N pA rf).2.WiresLe Z := by
  have hNs : ∀ w ∈ (some N : Option ℕ), w ≤ Z := fun w hw => by
    simp only [Option.mem_def, Option.some.injEq] at hw; omega
  have hno : ∀ w ∈ (none : Option ℕ), w ≤ Z := fun w hw => by simp at hw
  exact hGW _ _ _ _ hf.1 hf.2 hno hNs

theorem vacJuxtStep_forms (N pA : ℕ) (rf : Record × BVForm) : (vacJuxtStep ops N pA rf).1.forms = rf.1.forms := by
  unfold vacJuxtStep
  simp [Record.pushExprs_eq, Record.vacPushWords, Record.pushExpr]

theorem vacBeyondStep_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (hbt : ∀ a, a ≤ Z → ops.baseTag a ≤ X) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem)
    (s : Record) (hN : N ≤ Z) (hfm : fm.WiresLe Z) (hr₀ : r₀.program.length ≤ s.program.length)
    (hY₁ : Y₁.length * 2 ^ L ≤ X) (hY₂ : Y₂.length * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) s (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s) := by
  have hk : ∀ (Y : List RItem) (t : Record), Y.length * 2 ^ L ≤ X → s.program.length ≤ t.program.length →
      t.program.length ≤ L → itemsLetters' r₀ Y ≤ X := fun Y t hY hst hL =>
    (itemsLetters'_le r₀ Y).trans ((Nat.mul_le_mul_left _ (pow_le_pow_of_le' (by omega))).trans hY)
  unfold vacBeyondStep
  dsimp only
  have g₁ := vacRotStep_grows (A := A) (L := L) ops hW hR r₀ Y₁ (s, fm) (hk Y₁ s hY₁ le_rfl)
  have w₁ := vacRotStep_wiresLe ops hWZ r₀ Y₁ (s, fm) hfm
  have g₂ := vacJuxtStep_grows (A := A) (L := L) ops hT hC hbt N pA hN _ w₁
  have g₃ := vacRotStep_grows (A := A) (L := L) ops hW hR r₀ Y₂ _
    (hk Y₂ _ hY₂ (g₁.trans g₂).program_length_le)
  exact g₁.trans (g₂.trans (g₃.trans ((vacSetContent_grows _ _ _).trans (vacSetForm_grows _ _ _))))

end Steps

/-! ## The vacuum step -/

section Vac

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {X A L Z : ℕ}

theorem vacTrees_grows (r : Record) (i : ℕ) (M : Letter) : Grows L (ENode.SizeOK X A) r (r.vacTrees i M) :=
  ⟨⟨_, rfl⟩, le_rfl, [], by simp [Record.vacTrees], fun _ e h => by simp at h⟩

/-- **The vacuum step grows the record** (proof of Lemma 14.23): with the wires of the stored forms at most `Z`, the
rotations, the gathering maps, the unit and the base vectors of wires at most `Z` within `X`, and the items of the
record plus three, times `2^L`, at most `X`, its new nodes of the expressions have their free numbers at most `X`
and no detached tree, once the program after it has at most `L` nodes. -/
theorem vacRec_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (hu : ops.unitTag ≤ X) (hbt : ∀ a, a ≤ Z → ops.baseTag a ≤ X) (h1 : 1 ≤ X) (r : Record) (i : ℕ)
    (hF : r.FormsWiresLe Z) (hX : (r.items + 3) * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (Record.vacRec ops r i) := by
  unfold Record.vacRec Record.vacFull
  dsimp only
  rcases h₁ : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 with _ | fm
  · exact Grows.refl L _ r
  · have hw := formOfNode_wiresLe hF h₁
    dsimp only
    rcases h₂ : fm.left with _ | N
    · exact Grows.refl L _ r
    · dsimp only
      have hN : N ≤ Z := hw.2 N h₂
      have g₂ := (vacTrees_grows (X := X) (A := A) (L := L) r i (K.wire N)).trans
        (vacDiskStep_grows (A := A) (L := L) ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
          (r.vacTrees i (K.wire N)) hu (fun b hb => ⟨hbt b (hw.1 b hb), by
            unfold KitFormOps.holdTag
            exact hT _ _ _ _ (by simp [holdR, hw.1 b hb]) (by simp [holdL]) (by simp) (by simp)⟩) h1)
      rcases h₃ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 with _ | fm₂
      · exact g₂
      · dsimp only
        obtain ⟨hY₁, hY₂⟩ := vacSplit_length_le r i (K.wire N)
        exact g₂.trans (vacBeyondStep_grows ops hW hR hWZ hT hC hbt r N r.program.length _ fm₂ _ _ _ hN
          (formOfNode_wiresLe hF h₃) g₂.program_length_le ((Nat.mul_le_mul_right _ hY₁).trans hX)
          ((Nat.mul_le_mul_right _ hY₂).trans hX))

theorem vacSetForm_eq_setForm (s : Record) (c : ℕ) (g : BVForm) : s.vacSetForm c g = s.setForm c g := rfl

/-- **The vacuum step keeps the wires of the stored forms at most `Z`**, when the rotations and the gathering maps
do. -/
theorem vacRec_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hGW : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      (∀ w ∈ ops.gatherR R₁ L₁ R₂ L₂, w ≤ Z) ∧ ∀ w ∈ ops.gatherL R₁ L₁ R₂ L₂, w ≤ Z)
    (r : Record) (i : ℕ) (hF : r.FormsWiresLe Z) : (Record.vacRec ops r i).FormsWiresLe Z := by
  unfold Record.vacRec Record.vacFull
  dsimp only
  rcases h₁ : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 with _ | fm
  · exact hF
  · have hw := formOfNode_wiresLe hF h₁
    dsimp only
    rcases h₂ : fm.left with _ | N
    · exact hF
    · dsimp only
      have hN : N ≤ Z := hw.2 N h₂
      have hD : (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
          (r.vacTrees i (K.wire N))).FormsWiresLe Z := by
        unfold vacDiskStep
        dsimp only
        rw [vacSetForm_eq_setForm]
        refine setForm_formsWiresLe (formsWiresLe_of_forms ?_ hF) _ ⟨hw.1, fun w hw' => by simp at hw'⟩
        simp [Record.vacSetContent, Record.pushExprs_eq, Record.vacPushWords, Record.vacTrees]
      rcases h₃ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 with _ | fm₂
      · exact hD
      · dsimp only
        unfold vacBeyondStep
        dsimp only
        rw [vacSetForm_eq_setForm]
        refine setForm_formsWiresLe (formsWiresLe_of_forms ?_ hD) _ (vacRotStep_wiresLe ops hWZ _ _ _
          (vacJuxtStep_wiresLe ops hGW N _ hN _ (vacRotStep_wiresLe ops hWZ _ _ _ (formOfNode_wiresLe hF h₃))))
        simp only [Record.vacSetContent, vacRotStep_forms, vacJuxtStep_forms]

/-! ## The fields kept -/

theorem vacDiskStep_fields (uTag pA fi : ℕ) (fm : BVForm) (s : Record) :
    (vacDiskStep ops uTag pA fi fm s).graph = s.graph ∧ (vacDiskStep ops uTag pA fi fm s).vertexTrees = s.vertexTrees ∧
      (vacDiskStep ops uTag pA fi fm s).stretches = s.stretches ∧ (vacDiskStep ops uTag pA fi fm s).q = s.q ∧
      (vacDiskStep ops uTag pA fi fm s).faces.length = s.faces.length := by
  unfold vacDiskStep
  simp [Record.vacSetForm, Record.vacSetContent, Record.pushExprs_eq, Record.vacPushWords]

theorem vacRotStep_fields (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    (vacRotStep ops r₀ Y rf).1.graph = rf.1.graph ∧ (vacRotStep ops r₀ Y rf).1.vertexTrees = rf.1.vertexTrees ∧
      (vacRotStep ops r₀ Y rf).1.stretches = rf.1.stretches ∧ (vacRotStep ops r₀ Y rf).1.q = rf.1.q ∧
      (vacRotStep ops r₀ Y rf).1.faces = rf.1.faces := by
  unfold vacRotStep
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp [Record.pushExprs_eq, Record.vacPushWords]

theorem vacJuxtStep_fields (N pA : ℕ) (rf : Record × BVForm) :
    (vacJuxtStep ops N pA rf).1.graph = rf.1.graph ∧ (vacJuxtStep ops N pA rf).1.vertexTrees = rf.1.vertexTrees ∧
      (vacJuxtStep ops N pA rf).1.stretches = rf.1.stretches ∧ (vacJuxtStep ops N pA rf).1.q = rf.1.q ∧
      (vacJuxtStep ops N pA rf).1.faces = rf.1.faces := by
  unfold vacJuxtStep
  simp [Record.pushExprs_eq, Record.vacPushWords, Record.pushExpr]

theorem vacBeyondStep_fields (r₀ : Record) (N pA fj : ℕ) (fm : BVForm) (Y₁ Y₂ : List RItem) (s : Record) :
    (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s).graph = s.graph ∧
      (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s).vertexTrees = s.vertexTrees ∧
      (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s).stretches = s.stretches ∧
      (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s).q = s.q ∧
      (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s).faces.length = s.faces.length := by
  unfold vacBeyondStep
  obtain ⟨a₁, b₁, c₁, d₁, e₁⟩ := vacRotStep_fields ops r₀ Y₁ (s, fm)
  obtain ⟨a₂, b₂, c₂, d₂, e₂⟩ := vacJuxtStep_fields ops N pA (vacRotStep ops r₀ Y₁ (s, fm))
  obtain ⟨a₃, b₃, c₃, d₃, e₃⟩ := vacRotStep_fields ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (s, fm)))
  simp only [Record.vacSetForm, Record.vacSetContent, List.length_modify]
  exact ⟨by rw [a₃, a₂, a₁], by rw [b₃, b₂, b₁], by rw [c₃, c₂, c₁], by rw [d₃, d₂, d₁], by rw [e₃, e₂, e₁]⟩

/-- **The vacuum step keeps the dart code, the exponent and the number of faces**, and its trees are those of the
record or of the record after the joined crossing. -/
theorem vacRec_fields (r : Record) (i : ℕ) :
    (Record.vacRec ops r i).graph = r.graph ∧ (Record.vacRec ops r i).q = r.q ∧
      (Record.vacRec ops r i).faces.length = r.faces.length ∧
      ((Record.vacRec ops r i).rtrees = r.rtrees ∨ ∃ M, (Record.vacRec ops r i).rtrees = (r.vacTrees i M).rtrees) := by
  unfold Record.vacRec Record.vacFull
  dsimp only
  rcases h₁ : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 with _ | fm
  · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  · dsimp only
    rcases h₂ : fm.left with _ | N
    · exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · dsimp only
      obtain ⟨a₁, b₁, c₁, d₁, e₁⟩ := vacDiskStep_fields ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
        (r.vacTrees i (K.wire N))
      have hfl : (r.vacTrees i (K.wire N)).faces.length = r.faces.length := by
        unfold Record.vacTrees; dsimp only; split <;> simp
      rcases h₃ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 with _ | fm₂
      · refine ⟨a₁, d₁, e₁.trans hfl, Or.inr ⟨K.wire N, ?_⟩⟩
        unfold Record.rtrees; rw [b₁, c₁]
      · dsimp only
        obtain ⟨a₂, b₂, c₂, d₂, e₂⟩ := vacBeyondStep_fields ops r N r.program.length
          (r.vacFaceIdx (r.graph.vacKb i)) fm₂ (r.vacSplit i (K.wire N)).1 (r.vacSplit i (K.wire N)).2
          (vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N)))
        refine ⟨a₂.trans a₁, d₂.trans d₁, e₂.trans (e₁.trans hfl), Or.inr ⟨K.wire N, ?_⟩⟩
        unfold Record.rtrees; rw [b₂, c₂, b₁, c₁]

end Vac

/-! ## The trees -/

mutual
theorem RTree.payload_vacAt {P : ℕ} (k κQ pQ : ℕ) (hκ : κQ ≤ P) (hp : pQ ≤ P) :
    ∀ t : RTree, t.Payload P → (t.vacAt k κQ pQ).Payload P
  | .equality cs, h => RForest.payload_vacAt k κQ pQ hκ hp cs h
  | .crossing _ _ _ c, h => by
      simp only [RTree.vacAt]
      split
      · exact ⟨hκ, hp, h.2.2⟩
      · exact ⟨h.1, h.2.1, RTree.payload_vacAt k κQ pQ hκ hp c h.2.2⟩
  | .readout _ _ _ _, h => h
  | .corner c, h => by
      simp only [RTree.vacAt]
      split
      · exact ⟨hκ, hp, h⟩
      · exact h

theorem RForest.payload_vacAt {P : ℕ} (k κQ pQ : ℕ) (hκ : κQ ≤ P) (hp : pQ ≤ P) :
    ∀ cs : RForest, cs.Payload P → (cs.vacAt k κQ pQ).Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_vacAt k κQ pQ hκ hp t h.1, RForest.payload_vacAt k κQ pQ hκ hp rest h.2⟩
end

mutual
theorem RTree.code_vacAt (k κQ pQ : ℕ) : ∀ t : RTree, (t.vacAt k κQ pQ).code.length ≤ 3 * t.code.length
  | .equality cs => by
      have h₁ := RForest.code_vacAt k κQ pQ cs
      have h₂ := RForest.length_vacAt k κQ pQ cs
      simp only [RTree.vacAt, RTree.code, List.length_cons, h₂]
      omega
  | .crossing _ _ _ c => by
      have h₁ := RTree.code_vacAt k κQ pQ c
      simp only [RTree.vacAt]
      split <;> simp only [RTree.code, List.length_cons] <;> omega
  | .readout _ _ _ _ => by simp [RTree.vacAt, RTree.code]
  | .corner c => by
      simp only [RTree.vacAt]
      split <;> simp [RTree.code]

theorem RForest.code_vacAt (k κQ pQ : ℕ) : ∀ cs : RForest, (cs.vacAt k κQ pQ).code.length ≤ 3 * cs.code.length
  | .nil => by simp [RForest.vacAt, RForest.code]
  | .cons t rest => by
      have h₁ := RTree.code_vacAt k κQ pQ t
      have h₂ := RForest.code_vacAt k κQ pQ rest
      simp only [RForest.vacAt, RForest.code, List.length_append]
      omega

theorem RForest.length_vacAt (k κQ pQ : ℕ) : ∀ cs : RForest, (cs.vacAt k κQ pQ).length = cs.length
  | .nil => rfl
  | .cons _ rest => by simp [RForest.vacAt, RForest.length, RForest.length_vacAt k κQ pQ rest]
end

theorem vacFreshKey_le {r : Record} {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P)
    (hk : ∀ it ∈ r.allItems, it.key ≤ P) : r.vacFreshKey ≤ P + 1 := by
  unfold Record.vacFreshKey
  have : ((r.rtrees.flatMap RTree.keys) ++ (r.faces.flatMap fun f => f.2.1.flatten.map RItem.key)).foldr max 0 ≤ P := by
    refine foldr_max_le fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht', hk'⟩ := List.mem_flatMap.1 hx
      exact keys_payload t (ht t ht') x hk'
    · obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.1 hx
      obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx'
      exact hk it (List.mem_flatMap.2 ⟨f, hf, hit⟩)
  omega

theorem vacNode_le (n : ℕ) : ∀ cr : Option (ℕ × ℕ × Bool), vacNode n cr ≤ n + 2
  | none => by simp [vacNode]
  | some (_, _, false) => by simp [vacNode]
  | some (_, _, true) => by simp [vacNode]

theorem vacTrees_trees {r : Record} {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P)
    (hk : ∀ it ∈ r.allItems, it.key ≤ P) (i : ℕ) (M : Letter) :
    ∀ t ∈ (r.vacTrees i M).rtrees, t.Payload (P + r.program.length + 2) := by
  have hκ := vacFreshKey_le ht hk
  have hp := vacNode_le r.program.length (r.vacCross i)
  intro t htm
  simp only [Record.rtrees, Record.vacTrees, List.map_map, List.mem_append, List.mem_map, Function.comp_apply] at htm
  rcases htm with ⟨w, hw, rfl⟩ | htm
  · have hw' : w.2.Payload P := ht _ (List.mem_append_left _ (List.mem_map_of_mem hw))
    split
    · exact RTree.payload_vacAt _ _ _ (by omega) (by omega) _ (hw'.mono (by omega))
    · exact hw'.mono (by omega)
  · exact (ht t (List.mem_append_right _ htm)).mono (by omega)

theorem vacTrees_treesCode (r : Record) (i : ℕ) (M : Letter) :
    treesCode (r.vacTrees i M).trees ≤ 3 * treesCode r.trees := by
  simp only [treesCode, Record.trees, Record.vacTrees, List.map_append, List.sum_append, List.map_map]
  have h₁ : (r.vertexTrees.map ((fun t : RTree => t.code.length) ∘ Prod.snd ∘ fun w : ℕ × RTree =>
      if w.1 = r.graph.vacPhi i then
        (w.1, w.2.vacAt (r.vacCorner i) r.vacFreshKey (vacNode r.program.length (r.vacCross i))) else w)).sum ≤
      (r.vertexTrees.map fun w => 3 * w.2.code.length).sum := by
    refine List.sum_le_sum fun w _ => ?_
    simp only [Function.comp_apply]
    split
    · exact RTree.code_vacAt _ _ _ _
    · omega
  rw [List.sum_map_mul_left] at h₁
  simp only [Function.comp_def] at h₁ ⊢
  omega

section VacTrees

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The trees after the vacuum step** have their numbers at most the bound `P` of the numbers of the trees and the
keys of the items, plus the nodes of the program, plus two. -/
theorem vacRec_trees {r : Record} {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P)
    (hk : ∀ it ∈ r.allItems, it.key ≤ P) (i : ℕ) :
    ∀ t ∈ (Record.vacRec ops r i).rtrees, t.Payload (P + r.program.length + 2) := by
  rcases (vacRec_fields ops r i).2.2.2 with h | ⟨M, h⟩
  · rw [h]; exact fun t htm => (ht t htm).mono (by omega)
  · rw [h]; exact vacTrees_trees ht hk i M

/-- **The tokens of the trees after the vacuum step**: at most three times those before. -/
theorem vacRec_treesCode (r : Record) (i : ℕ) :
    treesCode (Record.vacRec ops r i).trees ≤ 3 * treesCode r.trees := by
  have e : ∀ s : Record, s.trees = s.rtrees := fun _ => rfl
  rcases (vacRec_fields ops r i).2.2.2 with h | ⟨M, h⟩
  · rw [e, h, ← e]; omega
  · rw [e, h, ← e]; exact vacTrees_treesCode r i M

end VacTrees

end SymPlGH.Paper.Section14Record
