module

public import SymPlGH.Paper.Section14RecordMoveSizeLeafStep
public import SymPlGH.Paper.Section14RecordMoveSizeClear

/-!
# The numbers written by the unshaded doubled leaf outside the residual configuration (proof of Lemma 14.23)

On a record of numbers at most `Y` (`Record.Old`) whose stored forms have their wires at most `Z`, the clearing of the
hub (`wlpClear`), the move for the term (`wlpStep` with the emission of the kit) with the stretches of a dead leaf
dropped (`wlpDead`) and the normal form of the trees (`normRec`) give a record whose dart code is `leafGraph`, with at
most as many faces and one form more, whose new nodes of the expressions have their free numbers at most `X` and no
detached tree, as soon as the items `2 X₁ + ρ₁` of the cleared record (two for each crossing and one for each readout
leaf), three times and twice more, times `2^L` are at most `X` for a program of at most `L` nodes; and whose trees have
their numbers at most an explicit bound in `Y`, `Z`, the kit, `L` and the nodes of the trees (`wlpPipe_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-! ## The emission -/

theorem emitStep_ext (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    ∃ m, (emitStep ops cT side s f).1.program = s.program ++ m := by
  unfold emitStep
  split
  · exact ⟨[], by simp⟩
  · exact ⟨_, Record.pushExprs_program' _ _⟩

theorem emitStep_wiresLe {Z : ℕ} (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) (hf : f.WiresLe Z) :
    (emitStep ops cT side s f).2.WiresLe Z := by
  unfold emitStep
  split
  · exact hf
  · have h : ∀ w ∈ f.sideWire !side, w ≤ Z := by
      unfold BVForm.sideWire; split
      · exact hf.1
      · exact hf.2
    rcases ho : f.sideWire !side with _ | a
    · exact wiresLe_none Z _ _
    · have ha : a ≤ Z := h a (by rw [ho]; rfl)
      cases side
      · refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;> simp [emitForm] at hw <;> omega
      · refine ⟨fun w hw => ?_, fun w hw => ?_⟩ <;> simp [emitForm] at hw <;> omega

theorem leafAligned_program_le (cT : ℕ → ℕ) (r : Record) (d : ℕ) :
    (r.leafAligned ops d).1.program.length ≤ (r.leafRun ops cT d).1.program.length ∧
      ∃ m, (r.leafRun ops cT d).1.program = r.program ++ m := by
  obtain ⟨⟨m₁, h₁⟩, -⟩ := wlpRotStep_ext ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair)
  obtain ⟨m₂, h₂⟩ := emitStep_ext ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  obtain ⟨⟨m₃, h₃⟩, -⟩ := wlpRotStep_ext ops (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1
    (r.leafAligned ops d).2).1 (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
    (r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
      ((r.leafAligned ops d).1.program.length + 1))
  have e : (r.leafRun ops cT d).1.program = (r.leafAligned ops d).1.program ++ m₂ ++ m₃ := by
    unfold Record.leafRun; rw [h₃, h₂]
  refine ⟨by rw [e]; simp, m₁ ++ m₂ ++ m₃, ?_⟩
  rw [e]
  have : (r.leafAligned ops d).1.program = r.program ++ m₁ := h₁
  rw [this]; simp

/-! ## Small facts -/

theorem faceWith_items_le (r : Record) (i : ℕ) : (r.faceWith i).2.1.flatten.length ≤ r.items := by
  unfold Record.faceWith
  rcases h : r.faces.find? (fun f => decide (i ∈ f.1)) with _ | f
  · simp [h]
  · rw [h, Option.getD_some]; exact items_le_of_mem (List.mem_of_find?_eq_some h)

theorem code_le_treesCode {ts : List RTree} {t : RTree} (h : t ∈ ts) : t.code.length ≤ treesCode ts :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : RTree => t.code.length) h)

theorem Record.Old.items_key {r : Record} {Y : ℕ} (h : r.Old Y) : ∀ it ∈ r.allItems, it.key ≤ Y := by
  intro it hit
  obtain ⟨f, hf, hl⟩ := List.mem_flatMap.1 hit
  obtain ⟨l, hl', hit'⟩ := List.mem_flatten.1 hl
  exact (((h.face f hf).2.2.2.1 l hl').2 it hit').1

theorem keys_le_of_items {r : Record} {P : ℕ} (hit : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems)
    (ht : ∀ t ∈ r.rtrees, t.Payload P) : ∀ it ∈ r.allItems, it.key ≤ P := by
  intro it h
  obtain ⟨t, ht', hit'⟩ := List.mem_flatMap.1 (hit it h)
  exact (ritems_payload t (ht t ht') it hit').1

/-- **The bound of the numbers of the trees** after the move for the term, from the bound `P₁` of the numbers and
`C₁` of the tokens of the trees of the cleared record. -/
def wlpStepTreeBound (P₁ Z W L C₁ : ℕ) : ℕ := 2 * (P₁ + Z + W + L + 2) + 22 * (C₁ + 7) + 10 + L

/-- **The bound of the numbers of the trees** after the unshaded doubled leaf. -/
def wlpTreeBound (Y Z W L T : ℕ) : ℕ := wlpStepTreeBound (4 * Y + 5 + L + T) Z W L (15 * T + 12)

/-! ## The pipeline -/

section Pipe

/-- **The numbers written by the move for the term and the normal form** (proof of Lemma 14.23), on a cleared record
whose trees have their numbers at most `P₁` and at most `C₁` tokens and whose stored forms have their wires at most
`Z`. -/
theorem wlpStepPipe_parts (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r₁ r₂ : Record} {d Z W L X A P₁ C₁ : ℕ}
    (htr₁ : ∀ t ∈ r₁.rtrees, t.Payload P₁) (hC₁ : treesCode r₁.trees ≤ C₁)
    (hforms₁ : ∀ g ∈ r₁.forms, g.WiresLe Z)
    (hI₁ : StageInv K letters r₁) (hS₁ : LeafShape r₁ d)
    (hstep : wlpStep ops (leafEmission ops cT dT) r₁ d = some r₂)
    (hit₃ : ∀ it ∈ (wlpDead r₁ d r₂).allItems, it ∈ (wlpDead r₁ d r₂).rtrees.flatMap RTree.ritems)
    (hL : (normRec (wlpDead r₁ d r₂)).program.length ≤ L)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ W) (hR : ∀ R L Q, ops.rotConst R L Q ≤ W) (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ W) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ W)
    (hu : ops.unitTag ≤ W) (hbt : ∀ a, ops.baseTag a ≤ a + W) (hcT : ∀ m, cT m ≤ 4 * m + W)
    (hdT : ∀ s m, dT s m ≤ m + W)
    (hX : (3 * (2 * r₁.treeCrossings + r₁.treeReadouts) + 2) * 2 ^ L ≤ X)
    (hZX : 5 * Z + W ≤ X) (h1 : 1 ≤ X) :
    (normRec (wlpDead r₁ d r₂)).graph = r₁.graph.leafGraph d ∧
      (normRec (wlpDead r₁ d r₂)).faces.length ≤ r₁.faces.length ∧
      (normRec (wlpDead r₁ d r₂)).forms.length ≤ r₁.forms.length + 1 ∧
      (normRec (wlpDead r₁ d r₂)).q = r₁.q ∧ r₁.program.length ≤ L ∧
      (∃ l, (normRec (wlpDead r₁ d r₂)).exprs = r₁.exprs ++ l ∧ ∀ e ∈ l, e.SizeOK X A) ∧
      ∀ t ∈ (normRec (wlpDead r₁ d r₂)).rtrees, t.Payload (wlpStepTreeBound P₁ Z W L C₁) := by
  set lk := leafEmission ops cT dT with hlk
  set r₃ := wlpDead r₁ d r₂ with hr₃
  obtain ⟨U, cz, th, hs, hP₂, hE₂, hF₂, hB₂, hq₂, hg₂⟩ := wlpStep_content hstep
  obtain ⟨hg₃, hq₃, hp₃, he₃, hb₃, hf₃, -⟩ := wlpDead_fields (r := r₁) (r' := r₂) (d := d)
  set I := 2 * r₁.treeCrossings + r₁.treeReadouts with hI
  have hW' : ∀ s Q b, ops.rotWire s Q b ≤ X := fun s Q b => (hW s Q b).trans (by omega)
  have hR' : ∀ R L Q, ops.rotConst R L Q ≤ X := fun R L Q => (hR R L Q).trans (by omega)
  have hWZ' : ∀ s Q b, ops.rotWire s Q b ≤ Z := hWZ
  -- the items
  have hit₁ : r₁.items ≤ I := Record.items_le r₁ hI₁.keyed
  have hsi := stretch_interval_items_le hI₁ hstep hS₁
  have hbp : (r₁.bigonPre d).length ≤ I := (r₁.bigonPre_length_le d).trans ((faceWith_items_le r₁ d).trans hit₁)
  have hps := r₁.wlpPre_wlpSuf_le d U
  have hfw := faceWith_items_le r₁ (r₁.graph.leafKi d)
  set new := (r₁.leafInterval d).flatMap (fun t => t.2.ritems) ++ readoutItems (r₁.leafReadout lk d) with hnew
  have hnl : new.length ≤ ((r₁.leafInterval d).flatMap fun t => t.2.ritems).length + 1 := by
    rw [hnew, List.length_append]; have := readoutItems_length (r₁.leafReadout lk d); omega
  have mulX : ∀ n, n ≤ 3 * I + 2 → n * 2 ^ L ≤ X := fun n hn => (Nat.mul_le_mul_right _ hn).trans hX
  -- the program lengths
  obtain ⟨more₃, hmore₃⟩ := normRec_program_ext r₃
  have hL₃ : r₃.program.length ≤ L := by rw [hmore₃, List.length_append] at hL; omega
  have hL₂ : r₂.program.length ≤ L := by rw [← hp₃]; exact hL₃
  set x := wlpContent ops lk r₁ d U new with hx
  have hLx : x.1.program.length ≤ L := by rw [← hP₂]; exact hL₂
  obtain ⟨⟨mp, hmp⟩, -⟩ := wlpContent_ext ops lk r₁ d U new
  have hLs₀ : (r₁.program ++ lk.prog r₁ d).length ≤ L := by
    have : x.1.program.length = (r₁.program ++ lk.prog r₁ d).length + mp.length := by
      rw [hx, hmp, List.length_append]
    omega
  -- the forms
  have hal : (r₁.leafAligned ops d).2.WiresLe Z :=
    wlpRotStep_wiresLe ops hWZ' _ _ (find_getD_wiresLe hforms₁ _ _) _
  have hside : ∀ s, ∀ m ∈ (r₁.leafAligned ops d).2.sideWire s, m ≤ Z := by
    intro s m hm; unfold BVForm.sideWire at hm; split at hm
    · exact hal.1 m hm
    · exact hal.2 m hm
  have hh : ∀ s a, a ≤ Z → ops.holdTag s a ≤ W := by
    intro s a ha
    unfold KitFormOps.holdTag
    apply hT <;> cases s <;> simp [holdR, holdL, ha]
  -- the run of the emission
  have hrun := leafRun_grows (A := A) (L := L) ops hW' hR' cT r₁ d (mulX _ (by omega)) (mulX _ (by omega))
    (fun m hm => (hcT m).trans (by have := hside _ m hm; omega))
    (fun a ha => ⟨(hbt a).trans (by have := hside _ a ha; omega), (hh _ a (hside _ a ha)).trans (by omega)⟩)
    (hu.trans (by omega)) h1
  obtain ⟨⟨mr, hmr⟩, -, lr, hlr, hqr⟩ := hrun
  have hlkp : lk.prog r₁ d = mr := by
    show (r₁.leafRun ops cT d).1.program.drop r₁.program.length = mr
    rw [hmr, List.drop_left]
  have hlke : lk.exprs r₁ d = lr := by
    show (r₁.leafRun ops cT d).1.exprs.drop r₁.exprs.length = lr
    rw [hlr, List.drop_left]
  have hE : ∀ g ∈ lk.forms r₁ d, g.WiresLe Z := by
    intro g hg
    simp only [hlk, leafEmission, List.mem_singleton] at hg
    subst hg
    exact wlpRotStep_wiresLe ops hWZ' _ _ (emitStep_wiresLe ops cT _ _ _ hal) _
  -- the content
  have hcont := wlpContent_grows (A := A) (L := L) (Z := Z) ops hW' hR' hWZ'
    (fun R₁ L₁ R₂ L₂ a b c e => (hT R₁ L₁ R₂ L₂ a b c e).trans (by omega)) (fun R₁ L₁ R₂ L₂ => (hC _ _ _ _).trans
    (by omega)) lk r₁ d U new hforms₁ hE
    (fun hL' e he => by rw [hlkp] at hL'; rw [hlke] at he; exact hqr (by rw [hmr]; exact hL') e he)
    (mulX _ (by omega)) (mulX _ (by omega))
  have hL₁ : r₁.program.length ≤ L := by
    have : r₁.program.length ≤ x.1.program.length := hcont.program_length_le
    omega
  obtain ⟨-, -, l, hl, hql⟩ := hcont
  -- the trees
  have hk₁ : ∀ it ∈ r₁.allItems, it.key ≤ P₁ := keys_le_of_items hI₁.itemsOfTrees htr₁
  have hfk₁ : r₁.freshKey ≤ P₁ + 1 := freshKey_le htr₁ hk₁
  set P₂ := P₁ + Z + W + L + 2 with hP₂def
  have hhub : th.Payload P₂ := by
    have : (r₁.vertexTreeAt (r₁.graph.leafR₂ d)).Payload P₁ := by
      rcases vertexTreeAt_mem_rtrees r₁ (r₁.graph.leafR₂ d) with h | h
      · exact htr₁ _ h
      · rw [h]; exact trivial
    exact ((hubSplit_payload hs this).1).mono (by omega)
  have hro : ∀ y ∈ r₁.leafReadout lk d, y.1 ≤ P₂ ∧ y.2.1 ≤ P₂ ∧ y.2.2 ≤ P₂ := by
    intro y hy
    simp only [Record.leafReadout, hlk, leafEmission, Option.mem_def, Option.map_map, Option.map_eq_some_iff,
      Function.comp_apply] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hmZ := hside _ m hm
    have hpl : (r₁.leafAligned ops d).1.program.length ≤ (r₁.leafRun ops cT d).1.program.length :=
      (leafAligned_program_le ops cT r₁ d).1
    have hrl : (r₁.leafRun ops cT d).1.program.length ≤ L := by rw [hmr]; rw [← hlkp]; exact hLs₀
    dsimp only
    refine ⟨by omega, (hdT _ m).trans (by omega), by omega⟩
  have htr₂ : ∀ t ∈ r₂.rtrees, t.Payload P₂ := by
    intro t ht
    rcases wlpStep_trees_mem hstep hs t ht with rfl | ht | rfl
    · exact hubAfter_payload _ _ hhub hro
    · exact (htr₁ t ht).mono (by omega)
    · exact trivial
  obtain ⟨hsub₃, hcode₃⟩ := wlpDead_trees hstep hS₁
  have htr₃ : ∀ t ∈ r₃.rtrees, t.Payload P₂ := fun t ht => htr₂ t (hsub₃ t ht)
  have hC₃ : treesCode r₃.trees ≤ C₁ + 7 := by
    have a₁ : treesCode r₂.trees ≤ treesCode r₁.trees + 7 := wlpStep_treesCode hI₁ hstep hS₁
    have a₄ : treesCode r₃.trees ≤ treesCode r₂.trees := hcode₃
    omega
  set M := P₂ + 5 * (C₁ + 7) + 3 with hM
  have hcodes : ∀ t ∈ r₃.trees, AllLe M t.code := by
    intro t ht
    refine (allLe_code_of_payload (htr₃ t ht)).mono ?_
    have h₁ := RTree.nodes_le_code_length t
    have h₂ := code_le_treesCode ht
    omega
  have hk₃ : ∀ it ∈ r₃.allItems, it.key ≤ M := fun it h => (keys_le_of_items hit₃ htr₃ it h).trans (by omega)
  have hpay := normRec_payload (r := r₃) (M := M) (by omega) hcodes hk₃
  refine ⟨?_, ?_, ?_, ?_, hL₁, ⟨l, ?_, hql (by rw [← hP₂]; exact hL₂)⟩, fun t ht => (hpay t ht).mono ?_⟩
  · rw [normRec_graph, hg₃, hg₂]
  · rw [normRec_faces_length, hf₃]; exact hF₂
  · rw [normRec_forms, hb₃]; exact hB₂
  · rw [normRec_q, hq₃, hq₂]
  · rw [normRec_exprs, he₃, hE₂, hl]
  · unfold wlpStepTreeBound; omega

/-- **The numbers written by the unshaded doubled leaf outside the residual configuration** (proof of Lemma 14.23). -/
theorem wlpPipe_parts (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r r₂ : Record} {d Y Z W L X A T : ℕ}
    (hOld : r.Old Y) (hformsZ : ∀ g ∈ r.forms, g.WiresLe Z) (hTN : r.treeNodes ≤ T)
    (hI₁ : StageInv K letters (wlpClear r d)) (hS₁ : LeafShape (wlpClear r d) d)
    (hstep : wlpStep ops (leafEmission ops cT dT) (wlpClear r d) d = some r₂)
    (hit₃ : ∀ it ∈ (wlpDead (wlpClear r d) d r₂).allItems,
      it ∈ (wlpDead (wlpClear r d) d r₂).rtrees.flatMap RTree.ritems)
    (hL : (normRec (wlpDead (wlpClear r d) d r₂)).program.length ≤ L)
    (hW : ∀ s Q b, ops.rotWire s Q b ≤ W) (hR : ∀ R L Q, ops.rotConst R L Q ≤ W) (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ W) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ W)
    (hu : ops.unitTag ≤ W) (hbt : ∀ a, ops.baseTag a ≤ a + W) (hcT : ∀ m, cT m ≤ 4 * m + W)
    (hdT : ∀ s m, dT s m ≤ m + W)
    (hX : (3 * (2 * (wlpClear r d).treeCrossings + (wlpClear r d).treeReadouts) + 2) * 2 ^ L ≤ X)
    (hZX : 5 * Z + W ≤ X) (h1 : 1 ≤ X) :
    (normRec (wlpDead (wlpClear r d) d r₂)).graph = r.graph.leafGraph d ∧
      (normRec (wlpDead (wlpClear r d) d r₂)).faces.length ≤ r.faces.length ∧
      (normRec (wlpDead (wlpClear r d) d r₂)).forms.length ≤ r.forms.length + 1 ∧
      (normRec (wlpDead (wlpClear r d) d r₂)).q = r.q ∧
      (∃ l, (normRec (wlpDead (wlpClear r d) d r₂)).exprs = r.exprs ++ l ∧ ∀ e ∈ l, e.SizeOK X A) ∧
      ∀ t ∈ (normRec (wlpDead (wlpClear r d) d r₂)).rtrees, t.Payload (wlpTreeBound Y Z W L T) := by
  set r₁ := wlpClear r d with hr₁
  have hforms₁ : ∀ g ∈ r₁.forms, g.WiresLe Z := by
    intro g hg
    obtain ⟨g₀, hg₀, e₁, e₂⟩ := (clearVertex_forms r _).2 g hg
    obtain ⟨w₁, w₂⟩ := hformsZ g₀ hg₀
    exact ⟨e₁ ▸ w₁, e₂ ▸ w₂⟩
  have hfk : r.freshKey ≤ Y + 1 := freshKey_le hOld.tree_payload hOld.items_key
  have htrc : ∀ t ∈ r₁.trees, t.Payload (Y + 3 * r.freshKey + 2 + r₁.program.length + r.treeNodes) :=
    clearVertex_trees hOld.tree_payload (fun i => hOld.name_le i) _
  have hC₁ : treesCode r₁.trees ≤ 15 * T + 12 := by
    have a₂ : treesCode r₁.trees ≤ treesCode r.trees + 10 * r.treeNodes + 12 :=
      clearVertex_treesCode r (r.graph.R (r.graph.L d))
    have a₃ := treesCode_le r.trees
    rw [← Record.treeNodes_eq_sum] at a₃
    omega
  have hL₁ : r₁.program.length ≤ L := by
    obtain ⟨-, -, -, -, -, -, -, ⟨m₂, hm₂⟩, -⟩ := wlpStep_parts hstep
    obtain ⟨m₃, hm₃⟩ := normRec_program_ext (wlpDead r₁ d r₂)
    have e₃ : (wlpDead r₁ d r₂).program = r₂.program := rfl
    rw [hm₃, e₃, hm₂] at hL
    simp only [List.length_append] at hL
    omega
  have htr₁ : ∀ t ∈ r₁.rtrees, t.Payload (4 * Y + 5 + L + T) := fun t ht => (htrc t ht).mono (by omega)
  obtain ⟨hg, hf, hb, hq, -, ⟨l, hl, hql⟩, hpay⟩ := wlpStepPipe_parts (A := A) ops cT dT htr₁ hC₁ hforms₁ hI₁ hS₁
    hstep hit₃ hL hW hR hWZ hT hC hu hbt hcT hdT hX hZX h1
  have hclear := clearVertex_grows (A := A) (L := L) (X := X) r (r.graph.R (r.graph.L d))
    ((Nat.mul_le_mul_right _ (Record.items_le r₁ hI₁.keyed)).trans ((Nat.mul_le_mul_right _ (by omega)).trans hX))
  obtain ⟨-, -, l₀, hl₀, hql₀⟩ := hclear
  refine ⟨?_, ?_, ?_, ?_, ⟨l₀ ++ l, ?_, ?_⟩, hpay⟩
  · rw [hg]; exact congrArg (DartCode.leafGraph · d) (Record.clearVertex_graph r _)
  · exact hf.trans (le_of_eq (faces_length_clearVertex r _))
  · have : r₁.forms.length = r.forms.length := (clearVertex_forms r (r.graph.R (r.graph.L d))).1
    omega
  · rw [hq]; exact Record.clearVertex_q r _
  · have hl₀' : r₁.exprs = r.exprs ++ l₀ := hl₀
    rw [hl, hl₀', List.append_assoc]
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hql₀ hL₁ e he
    · exact hql e he

end Pipe

end SymPlGH.Paper.Section14Record
