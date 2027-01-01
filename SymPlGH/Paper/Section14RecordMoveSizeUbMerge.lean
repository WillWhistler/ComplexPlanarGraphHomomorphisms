module

public import SymPlGH.Paper.Section14RecordMoveSizeUbVisit
public import SymPlGH.Paper.Section14RecordMoveSizeLeafStep
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootClose

/-!
# The numbers written by the merge of the unshaded bigon (proof of Lemma 14.23)

The merge at the dart `i` with the dead root closed (`Record.mergeCloseRoot`) writes the content of the merged face in
five steps (two rotations, the juxtaposition with the gathering map, the closing of the far side of `P` and the
rotation back), then the dart code `wbCode`, the trees without the chains of the deleted corners and the faces
without the disk, and closes the dead root crossing. It grows the record (`mergeCloseRoot_grows`) with new nodes of
free numbers at most `X` when the items of the record times `2^L` are at most `X`, the rotations and the gathering
maps stay within `X` and the wires of the stored forms are at most `Z`; it keeps these wires below `Z`
(`mergeCloseRoot_formsWiresLe`), has the dart code `wbCode` and at most as many faces (`mergeCloseRoot_fields`); its
trees keep their bound (`mergeCloseRoot_trees`) and have at most the tokens before (`mergeCloseRoot_treesCode`). The
entries of `wbCode` stay below a bound of those of the code, it has at most its darts, and its five lists have one
entry for each dart (`wbCode_le`, `wbCode_width`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The items of the parts -/

theorem flatten_split_length {α : Type} : ∀ (ls : List (List α)) (J : ℕ),
    (ls.drop (J + 1)).flatten.length + (ls.getD J []).length + (ls.take J).flatten.length = ls.flatten.length
  | [], _ => by simp
  | l :: ls, 0 => by simp; omega
  | l :: ls, J + 1 => by
    have := flatten_split_length ls J
    simp only [List.drop_succ_cons, List.getD_cons_succ, List.take_succ_cons, List.flatten_cons, List.length_append]
    omega

theorem getD_face_items_le (r : Record) (fi : ℕ) : (r.faces.getD fi ([], [], 0)).2.1.flatten.length ≤ r.items := by
  rcases getD_mem_or r.faces fi ([], [], 0) with h | h
  · exact items_le_of_mem h
  · rw [h]; simp

namespace Record

variable (r : Record) (i : ℕ) (vis : Bool)

theorem mg_parts_le : (r.mgU i).length + (r.mgS i vis).length + (r.mgV i vis).length ≤ r.items := by
  have h₁ := flatten_split_length (r.mgFB i).2.1 (r.mgJ i)
  have h₂ : (r.mgFB i).2.1.flatten.length ≤ r.items := getD_face_items_le r (r.faceIdx (r.graph.mgKz i))
  have hr : ∀ ls : List (List RItem), ls.reverse.flatten.length = ls.flatten.length := fun ls => by
    simp [List.length_flatten, List.sum_reverse]
  unfold mgU mgS mgV mgEntry
  simp only [List.length_append, hr, List.length_take, List.length_drop]
  omega

theorem mgDiskPre_le : (r.mgDiskPre i vis).length ≤ r.items := by
  unfold mgDiskPre
  split
  · refine (List.takeWhile_sublist _).length_le.trans ?_
    rw [faceReading_length]
    exact getD_face_items_le r _
  · simp

end Record

/-! ## The steps grow the record -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {X A L Z : ℕ}

theorem rotBy_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X) (r : Record)
    (fi : ℕ) (l : List (ℕ × Bool)) (hl : l.length * 2 ^ L ≤ X) : Grows L (ENode.SizeOK X A) r (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · next p ws h =>
    obtain ⟨m, hm⟩ := pushAll_ext r.program (Record.dualPairs l)
    rw [h] at hm
    have g₀ : Grows L (ENode.SizeOK X A) r ({ r with program := ws } : Record) :=
      ⟨⟨m, hm⟩, le_rfl, [], by simp, fun _ e h => by simp at h⟩
    refine g₀.trans (rotFace_grows ops hW hR _ fi p _ fun hL => ?_)
    have hl' : r.program.length ≤ L := le_trans g₀.program_length_le hL
    exact (itemsString_length_le r.program l).trans ((Nat.mul_le_mul_left _ (pow_le_pow_of_le' hl')).trans hl)
  · exact Grows.refl L _ r

theorem rotBy_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z) (r : Record) (fi : ℕ) (l : List (ℕ × Bool))
    (h : r.FormsWiresLe Z) : (r.rotBy ops fi l).FormsWiresLe Z := by
  unfold Record.rotBy
  split
  · next p ws _ => exact rotFace_formsWiresLe ops hWZ (r := { r with program := ws }) (formsWiresLe_of_forms rfl h) _ _ _
  · exact h

theorem mgJuxt_grows
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X)
    (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X) (r : Record) (hF : r.FormsWiresLe Z) (fB fD : ℕ) :
    Grows L (ENode.SizeOK X A) r (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · next f₁ f₂ h₁ h₂ =>
      have w₁ := formOfNode_wiresLe hF h₁
      have w₂ := formOfNode_wiresLe hF h₂
      refine Grows.trans (Grows.push_program r _) (Grows.trans (Grows.pushExprs _ fun _ e he => ?_)
        (Grows.of_eq rfl rfl ?_))
      · rcases List.mem_append.1 he with he | he
        · simp only [List.mem_singleton] at he
          subst he
          exact ⟨hT _ _ _ _ w₁.1 w₁.2 w₂.1 w₂.2, fun t w h => by simp at h⟩
        · exact juxtNodes_sizeOK _ _ _ _ _ (hG _ _ _ _) e he
      · simp only [Record.pushExprs_eq, List.length_map]
        exact List.length_filter_le _ _
  · exact Grows.refl L _ r

theorem mgJuxt_formsWiresLe
    (hGW : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      (∀ w ∈ ops.gatherR R₁ L₁ R₂ L₂, w ≤ Z) ∧ ∀ w ∈ ops.gatherL R₁ L₁ R₂ L₂, w ≤ Z)
    (r : Record) (hF : r.FormsWiresLe Z) (fB fD : ℕ) : (r.mgJuxt ops fB fD).FormsWiresLe Z := by
  unfold Record.mgJuxt
  split
  · next f₁ f₂ h₁ h₂ =>
      have w₁ := formOfNode_wiresLe hF h₁
      have w₂ := formOfNode_wiresLe hF h₂
      intro g hg
      simp only [Record.pushExprs_eq, List.mem_map, List.mem_filter] at hg
      obtain ⟨h, ⟨hh, -⟩, rfl⟩ := hg
      split
      · exact hGW _ _ _ _ w₁.1 w₁.2 w₂.1 w₂.2
      · exact hF h hh
  · exact hF

theorem mgClose_grows (r : Record) (fi pos p : ℕ) (inv : Bool) (hpos : r.program.length ≤ L → pos ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.mgClose fi pos p inv) := by
  have h₀ : Grows L (ENode.SizeOK X A) r
      (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split
    · exact Grows.push_program r _
    · exact Grows.refl L _ r
  unfold Record.mgClose
  dsimp only
  split
  · refine h₀.trans (Grows.trans (Grows.pushExprs _ fun hL e he => ?_)
      (Grows.of_eq rfl rfl (by simp [Record.setForm, Record.setContent])))
    have hL' : r.program.length ≤ L := le_trans h₀.program_length_le (by simpa only [Record.pushExprs_program] using hL)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨hpos hL', fun t w h => by simp at h⟩
  · exact h₀

theorem mgClose_formsWiresLe (r : Record) (fi pos p : ℕ) (inv : Bool) (hF : r.FormsWiresLe Z) :
    (r.mgClose fi pos p inv).FormsWiresLe Z := by
  have h₀ : (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r).FormsWiresLe Z := by
    split
    · exact formsWiresLe_of_forms rfl hF
    · exact hF
  unfold Record.mgClose
  dsimp only
  split
  · next fm hfm =>
    have w := formOfNode_wiresLe h₀ hfm
    refine setForm_formsWiresLe (formsWiresLe_of_forms ?_ h₀) _ ⟨w.1, w.2⟩
    simp [Record.setContent, Record.pushExprs_eq]
  · exact h₀

theorem mgClose_program (r : Record) (fi pos p : ℕ) (inv : Bool) :
    ∃ m, (r.mgClose fi pos p inv).program = r.program ++ m :=
  (mgClose_grows (L := 0) (X := pos) (A := 0) r fi pos p inv (fun _ => le_rfl)).1

end Steps

/-! ## The fields kept by the steps on contents -/

/-- **A step that keeps the dart code, the trees and the number of faces.** -/
def Record.KeepsTrees (s s' : Record) : Prop :=
  s'.graph = s.graph ∧ s'.vertexTrees = s.vertexTrees ∧ s'.stretches = s.stretches ∧ s'.q = s.q ∧
    s'.faces.length = s.faces.length

theorem Record.KeepsTrees.refl (s : Record) : s.KeepsTrees s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Record.KeepsTrees.trans {s₁ s₂ s₃ : Record} (h₁ : s₁.KeepsTrees s₂) (h₂ : s₂.KeepsTrees s₃) :
    s₁.KeepsTrees s₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.trans h₁.2.2.2.2⟩

section Keeps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_keepsTrees (s : Record) (fi p k : ℕ) : s.KeepsTrees (s.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact Record.KeepsTrees.refl s
  · simp [Record.KeepsTrees, Record.setForm, Record.setContent, Record.pushExprs_eq]

theorem rotBy_keepsTrees (s : Record) (fi : ℕ) (l : List (ℕ × Bool)) : s.KeepsTrees (s.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · next p ws _ =>
    have h₀ : s.KeepsTrees ({ s with program := ws } : Record) := ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact h₀.trans (rotFace_keepsTrees ops _ _ _ _)
  · exact Record.KeepsTrees.refl s

theorem mgJuxt_keepsTrees (s : Record) (fB fD : ℕ) : s.KeepsTrees (s.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · simp [Record.KeepsTrees, Record.pushExprs_eq]
  · exact Record.KeepsTrees.refl s

theorem mgClose_keepsTrees (s : Record) (fi pos p : ℕ) (inv : Bool) : s.KeepsTrees (s.mgClose fi pos p inv) := by
  have h₀ : s.KeepsTrees (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) := by
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Record.KeepsTrees.refl s
  unfold Record.mgClose
  dsimp only
  split
  · exact h₀.trans (by simp [Record.KeepsTrees, Record.setForm, Record.setContent, Record.pushExprs_eq])
  · exact h₀

theorem mgContent_keepsTrees (r : Record) (i : ℕ) (vis : Bool) : r.KeepsTrees (r.mgContent i vis ops) := by
  unfold Record.mgContent
  dsimp only
  have h₃ := (rotBy_keepsTrees ops r (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair)).trans
    ((rotBy_keepsTrees ops _ (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)).trans
      (mgJuxt_keepsTrees ops _ (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)))
  split
  · exact (h₃.trans (mgClose_keepsTrees _ _ _ _ _)).trans (rotBy_keepsTrees ops _ _ _)
  · exact h₃.trans (rotBy_keepsTrees ops _ _ _)

end Keeps

/-! ## The merge -/

section Merge

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {X A L Z : ℕ}

theorem itemsString_map_le (r : Record) (l : List RItem) (hL : r.program.length ≤ L) :
    (itemsString r.program (l.map r.itemPair)).length ≤ l.length * 2 ^ L :=
  (itemsString_length_le r.program _).trans (by
    rw [List.length_map]; exact Nat.mul_le_mul_left _ (pow_le_pow_of_le' hL))

theorem mgContent_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (r : Record) (i : ℕ) (vis : Bool) (hF : r.FormsWiresLe Z) (hX : r.items * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.mgContent i vis ops) := by
  have hp := r.mg_parts_le i vis
  have hd := r.mgDiskPre_le i vis
  have mulX : ∀ n, n ≤ r.items → n * 2 ^ L ≤ X := fun n hn => (Nat.mul_le_mul_right _ hn).trans hX
  unfold Record.mgContent
  dsimp only
  set r₁ := r.rotBy ops (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair) with hr₁
  have g₁ : Grows L (ENode.SizeOK X A) r r₁ :=
    rotBy_grows ops hW hR r _ _ (mulX _ (by simp only [List.length_map, List.length_append]; omega))
  have w₁ : r₁.FormsWiresLe Z := rotBy_formsWiresLe ops hWZ _ _ _ hF
  set r₂ := r₁.rotBy ops (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair) with hr₂
  have g₂ : Grows L (ENode.SizeOK X A) r₁ r₂ :=
    rotBy_grows ops hW hR r₁ _ _ (mulX _ (by simp only [List.length_map]; omega))
  have w₂ : r₂.FormsWiresLe Z := rotBy_formsWiresLe ops hWZ _ _ _ w₁
  set r₃ := r₂.mgJuxt ops (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i) with hr₃
  have g₃ : Grows L (ENode.SizeOK X A) r₂ r₃ := mgJuxt_grows ops hT hC r₂ w₂ _ _
  have g₁₃ := g₁.trans (g₂.trans g₃)
  have hV : ((r.mgV i vis).map r.itemPair).length * 2 ^ L ≤ X :=
    mulX _ (by simp only [List.length_map]; omega)
  split
  · next it _ =>
    have g₄ := mgClose_grows (A := A) r₃ (r.faceIdx (r.graph.mgKz i))
      (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node (r.itemInv it)
      (fun hL => (itemsString_map_le r _ (le_trans g₁₃.program_length_le hL)).trans
        (mulX _ (by simp only [List.length_append]; omega)))
    exact g₁₃.trans (g₄.trans (rotBy_grows ops hW hR _ _ _ hV))
  · exact g₁₃.trans (rotBy_grows ops hW hR _ _ _ hV)

theorem mgContent_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hGW : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      (∀ w ∈ ops.gatherR R₁ L₁ R₂ L₂, w ≤ Z) ∧ ∀ w ∈ ops.gatherL R₁ L₁ R₂ L₂, w ≤ Z)
    (r : Record) (i : ℕ) (vis : Bool) (hF : r.FormsWiresLe Z) : (r.mgContent i vis ops).FormsWiresLe Z := by
  unfold Record.mgContent
  dsimp only
  have w₃ := mgJuxt_formsWiresLe ops hGW _
    (rotBy_formsWiresLe ops hWZ _ (r.faceIdx i) ((r.mgDiskPre i vis).map r.itemPair)
      (rotBy_formsWiresLe ops hWZ r (r.faceIdx (r.graph.mgKz i)) ((r.mgU i ++ r.mgS i vis).map r.itemPair) hF))
    (r.faceIdx (r.graph.mgKz i)) (r.faceIdx i)
  refine rotBy_formsWiresLe ops hWZ _ _ _ ?_
  split
  · exact mgClose_formsWiresLe _ _ _ _ _ w₃
  · exact w₃

theorem mergeOp_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (r : Record) (i : ℕ) (vis : Bool) (hF : r.FormsWiresLe Z) (hX : r.items * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.mergeOp i vis ops) :=
  (mgContent_grows ops hW hR hWZ hT hC r i vis hF hX).trans (Grows.of_eq rfl rfl le_rfl)

theorem rootCloseOp_grows (r : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) (hpos : r.program.length ≤ L → pos ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.rootCloseOp fi pos v ρ) :=
  (mgClose_grows r fi pos _ _ hpos).trans (Grows.of_eq rfl rfl le_rfl)

end Merge

section MergeClose

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) {X A L Z : ℕ}

/-- **The merge with the dead root closed grows the record** (proof of Lemma 14.23): with the wires of the stored
forms at most `Z`, the rotations and the gathering maps within `X`, and the items of the record times `2^L` at most
`X`, its new nodes of the expressions have their free numbers at most `X` and no detached tree, once the program after
it has at most `L` nodes. -/
theorem mergeCloseRoot_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hT : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hC : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (r : Record) (i : ℕ) (vis : Bool) (hF : r.FormsWiresLe Z) (hX : r.items * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) r (r.mergeCloseRoot ops i vis) := by
  have g := mergeOp_grows (A := A) ops hW hR hWZ hT hC r i vis hF hX
  have hU := r.mg_parts_le i vis
  unfold Record.mergeCloseRoot
  split
  · split
    · exact g.trans (rootCloseOp_grows _ _ _ _ _ fun hL =>
        (itemsString_map_le r _ (le_trans g.program_length_le hL)).trans
          ((Nat.mul_le_mul_right _ (by omega)).trans hX))
    · exact g
  · exact g

/-- **The merge with the dead root closed keeps the wires of the stored forms at most `Z`**, when the rotations and
the gathering maps do. -/
theorem mergeCloseRoot_formsWiresLe (hWZ : ∀ s Q b, ops.rotWire s Q b ≤ Z)
    (hGW : ∀ R₁ L₁ R₂ L₂, (∀ w ∈ R₁, w ≤ Z) → (∀ w ∈ L₁, w ≤ Z) → (∀ w ∈ R₂, w ≤ Z) → (∀ w ∈ L₂, w ≤ Z) →
      (∀ w ∈ ops.gatherR R₁ L₁ R₂ L₂, w ≤ Z) ∧ ∀ w ∈ ops.gatherL R₁ L₁ R₂ L₂, w ≤ Z)
    (r : Record) (i : ℕ) (vis : Bool) (hF : r.FormsWiresLe Z) : (r.mergeCloseRoot ops i vis).FormsWiresLe Z := by
  have h : (r.mergeOp i vis ops).FormsWiresLe Z := mgContent_formsWiresLe ops hWZ hGW r i vis hF
  unfold Record.mergeCloseRoot
  split
  · split
    · exact mgClose_formsWiresLe _ _ _ _ _ h
    · exact h
  · exact h

end MergeClose

/-! ## The trees without the chains of the deleted corners -/

theorem RTree.payload_dropEq {P : ℕ} (k : ℕ) (t : RTree) (h : t.Payload P) : (t.dropEq k).Payload P := by
  unfold RTree.dropEq
  split
  · next a rest =>
    split
    · unfold RForest.collapseR
      split
      · next t' => exact h.2.1
      · exact h.2
    · exact h
  · split
    · trivial
    · exact h

theorem RTree.code_dropEq (k : ℕ) (t : RTree) : (t.dropEq k).code.length ≤ t.code.length := by
  have h₂ := RTree.two_le_code t
  unfold RTree.dropEq
  split
  · next a rest =>
    split
    · unfold RForest.collapseR
      split
      · next t' => simp [RTree.code, RForest.code]; omega
      · simp only [RTree.code, RForest.code, List.length_cons, List.length_append]
        have := RForest.length_le_code rest
        omega
    · exact le_rfl
  · split
    · simp only [RTree.code, RForest.code, List.length_cons, List.length_nil] at h₂ ⊢; omega
    · exact le_rfl

theorem RTree.payload_dropAt {P : ℕ} (root : Bool) (k : ℕ) (t : RTree) (h : t.Payload P) :
    (t.dropAt root k).Payload P := by
  unfold RTree.dropAt
  split
  · split
    · next κ p i c => exact ⟨h.1, h.2.1, RTree.payload_dropEq k c h.2.2⟩
    · exact RTree.payload_dropEq k _ h
  · exact RTree.payload_dropEq k t h

theorem RTree.code_dropAt (root : Bool) (k : ℕ) (t : RTree) : (t.dropAt root k).code.length ≤ t.code.length := by
  unfold RTree.dropAt
  split
  · split
    · next κ p i c =>
      have := RTree.code_dropEq k c
      simp only [RTree.code, List.length_cons]
      omega
    · exact RTree.code_dropEq k _
  · exact RTree.code_dropEq k t

section MergeTrees

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem mgVertex_snd_cases (s : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) (v : ℕ × RTree) :
    (∃ root k, (s.mgVertex i ρ v).2 = v.2.dropAt root k) ∨ (s.mgVertex i ρ v).2 = v.2 := by
  unfold Record.mgVertex
  split_ifs
  · exact Or.inl ⟨ρ.isSome, s.mgKzN i, rfl⟩
  · exact Or.inl ⟨false, s.mgKbN i, rfl⟩
  · exact Or.inr rfl

theorem mergeOp_trees {r : Record} {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P) (i : ℕ) (vis : Bool) :
    ∀ t ∈ (r.mergeOp i vis ops).rtrees, t.Payload P := by
  have hk := mgContent_keepsTrees ops r i vis
  intro t htm
  unfold Record.mergeOp Record.mgBase at htm
  simp only [Record.rtrees, hk.2.1, hk.2.2.1, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter] at htm
  rcases htm with ⟨w, ⟨v, hv, rfl⟩, rfl⟩ | ⟨s', ⟨s, ⟨hs, -⟩, rfl⟩, hts⟩
  · have hv' : v.2.Payload P := ht _ (List.mem_append_left _ (List.mem_map_of_mem hv))
    show RTree.Payload P ((r.mgContent i vis ops).mgVertex i (r.mgRoot i vis) v).2
    rcases mgVertex_snd_cases (r.mgContent i vis ops) i (r.mgRoot i vis) v with ⟨root, k, e⟩ | e
    · rw [e]; exact RTree.payload_dropAt root k _ hv'
    · rw [e]; exact hv'
  · obtain ⟨a, ha, rfl⟩ := hts
    exact ht a.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map_of_mem ha⟩))

theorem mergeOp_treesCode (r : Record) (i : ℕ) (vis : Bool) :
    treesCode (r.mergeOp i vis ops).trees ≤ treesCode r.trees := by
  have hk := mgContent_keepsTrees ops r i vis
  have e : ∀ s : Record, s.trees = s.vertexTrees.map Prod.snd ++ s.stretches.flatMap fun s => s.2.map Prod.snd :=
    fun _ => rfl
  rw [e, e, treesCode_append, treesCode_append, treesCode_flatMap, treesCode_flatMap]
  unfold Record.mergeOp Record.mgBase
  simp only [hk.2.1, hk.2.2.1, List.map_map]
  have h₁ : treesCode (r.vertexTrees.map (Prod.snd ∘ fun v =>
      (rankBelow (ubKeep (r.mgContent i vis ops).graph i) ((r.mgContent i vis ops).mgVertex i
        (r.mgRoot i vis) v).1,
        ((r.mgContent i vis ops).mgVertex i (r.mgRoot i vis) v).2))) ≤
      1 * treesCode (r.vertexTrees.map Prod.snd) := by
    refine treesCode_map_le _ _ _ _ fun v _ => ?_
    rcases mgVertex_snd_cases (r.mgContent i vis ops) i (r.mgRoot i vis) v with ⟨root, k, e⟩ | e
    · simp only [Function.comp_apply, e]; have := RTree.code_dropAt root k v.2; omega
    · simp only [Function.comp_apply, e]; omega
  have h₂ : ((r.stretches.filter fun s => ubKeep (r.mgContent i vis ops).graph i s.1).map
      ((fun s : ℕ × List (Bool × RTree) => treesCode (s.2.map Prod.snd)) ∘
        fun s : ℕ × List (Bool × RTree) => (rankBelow (ubKeep (r.mgContent i vis ops).graph i) s.1, s.2))).sum ≤
      (r.stretches.map fun s => treesCode (s.2.map Prod.snd)).sum := by
    have hc : ((fun s : ℕ × List (Bool × RTree) => treesCode (s.2.map Prod.snd)) ∘
        fun s : ℕ × List (Bool × RTree) => (rankBelow (ubKeep (r.mgContent i vis ops).graph i) s.1, s.2)) =
        fun s : ℕ × List (Bool × RTree) => treesCode (s.2.map Prod.snd) := rfl
    rw [hc]
    exact ((List.filter_sublist (l := r.stretches)).map _).sum_le_sum fun a _ => Nat.zero_le a
  omega

theorem rootCloseOp_fields (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    (s.rootCloseOp fi pos v ρ).graph = s.graph ∧ (s.rootCloseOp fi pos v ρ).faces.length = s.faces.length ∧
      (s.rootCloseOp fi pos v ρ).stretches = s.stretches ∧
      (s.rootCloseOp fi pos v ρ).vertexTrees =
        s.vertexTrees.map fun w => if w.1 = v then (w.1, .equality .nil) else w := by
  have hk := mgClose_keepsTrees s fi pos ρ.2.1 (!ρ.2.2)
  unfold Record.rootCloseOp
  simp only [List.length_map]
  exact ⟨hk.1, hk.2.2.2.2, hk.2.2.1, by rw [hk.2.1]⟩

theorem rootCloseOp_trees {s : Record} {P : ℕ} (ht : ∀ t ∈ s.rtrees, t.Payload P) (fi pos v : ℕ)
    (ρ : ℕ × ℕ × Bool) : ∀ t ∈ (s.rootCloseOp fi pos v ρ).rtrees, t.Payload P := by
  obtain ⟨-, -, hs, hv⟩ := rootCloseOp_fields s fi pos v ρ
  intro t htm
  simp only [Record.rtrees, hs, hv, List.mem_append, List.mem_map] at htm
  rcases htm with ⟨w, ⟨u, hu, rfl⟩, rfl⟩ | htm
  · split
    · trivial
    · exact ht _ (List.mem_append_left _ (List.mem_map_of_mem hu))
  · exact ht t (List.mem_append_right _ htm)

theorem rootCloseOp_treesCode (s : Record) (fi pos v : ℕ) (ρ : ℕ × ℕ × Bool) :
    treesCode (s.rootCloseOp fi pos v ρ).trees ≤ treesCode s.trees := by
  obtain ⟨-, -, hs, hv⟩ := rootCloseOp_fields s fi pos v ρ
  have e : ∀ s : Record, s.trees = s.vertexTrees.map Prod.snd ++ s.stretches.flatMap fun s => s.2.map Prod.snd :=
    fun _ => rfl
  rw [e, e, treesCode_append, treesCode_append, hs, hv, List.map_map]
  have : treesCode (s.vertexTrees.map (Prod.snd ∘ fun w => if w.1 = v then (w.1, RTree.equality .nil) else w)) ≤
      1 * treesCode (s.vertexTrees.map Prod.snd) := by
    refine treesCode_map_le _ _ _ _ fun w _ => ?_
    have := RTree.two_le_code w.2
    simp only [Function.comp_apply]
    split
    · simp [RTree.code, RForest.length, RForest.code]; omega
    · omega
  omega

end MergeTrees

section MergeCloseFields

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The merge with the dead root closed has the dart code `wbCode`** and at most the faces of the record. -/
theorem mergeCloseRoot_fields (r : Record) (i : ℕ) (vis : Bool) :
    (r.mergeCloseRoot ops i vis).graph = wbCode r.graph i ∧
      (r.mergeCloseRoot ops i vis).faces.length ≤ r.faces.length := by
  have hk := mgContent_keepsTrees ops r i vis
  have hg : (r.mergeOp i vis ops).graph = wbCode r.graph i := by
    unfold Record.mergeOp Record.mgBase; dsimp only; rw [hk.1]
  have hf : (r.mergeOp i vis ops).faces.length ≤ r.faces.length := by
    unfold Record.mergeOp Record.mgBase
    simp only [List.length_map]
    refine (List.length_eraseIdx_le _ _).trans ?_
    rw [List.length_modify, hk.2.2.2.2]
  unfold Record.mergeCloseRoot
  split
  · split
    · obtain ⟨a, b, -, -⟩ := rootCloseOp_fields (r.mergeOp i vis ops) _ _ _ _
      exact ⟨a.trans hg, b ▸ hf⟩
    · exact ⟨hg, hf⟩
  · exact ⟨hg, hf⟩

/-- **The trees after the merge with the dead root closed** keep the bound of the numbers of the trees. -/
theorem mergeCloseRoot_trees {r : Record} {P : ℕ} (ht : ∀ t ∈ r.rtrees, t.Payload P) (i : ℕ) (vis : Bool) :
    ∀ t ∈ (r.mergeCloseRoot ops i vis).rtrees, t.Payload P := by
  have h := mergeOp_trees ops ht i vis
  unfold Record.mergeCloseRoot
  split
  · split
    · exact rootCloseOp_trees h _ _ _ _
    · exact h
  · exact h

/-- **The tokens of the trees after the merge with the dead root closed**: at most those before. -/
theorem mergeCloseRoot_treesCode (r : Record) (i : ℕ) (vis : Bool) :
    treesCode (r.mergeCloseRoot ops i vis).trees ≤ treesCode r.trees := by
  have h := mergeOp_treesCode ops r i vis
  unfold Record.mergeCloseRoot
  split
  · split
    · exact (rootCloseOp_treesCode _ _ _ _ _).trans h
    · exact h
  · exact h

end MergeCloseFields

/-! ## The dart code after the merge -/

theorem firstKept_eq_L (keep : ℕ → Bool) (L : ℕ → ℕ) : ∀ (fuel i : ℕ), ∃ j, firstKept keep L fuel i = L j
  | 0, i => ⟨i, rfl⟩
  | fuel + 1, i => by
    simp only [firstKept]
    split
    · exact ⟨i, rfl⟩
    · exact firstKept_eq_L keep L fuel _

/-- **The entries of `wbCode` stay below a bound of the entries of the code**, and it has at most its darts. -/
theorem wbCode_le (c : DartCode) (d : ℕ) {Y : ℕ} (hl : ∀ x ∈ c.left, x ≤ Y) (hr : ∀ x ∈ c.right, x ≤ Y)
    (hn : ∀ x ∈ c.cornerNames, x ≤ Y) :
    (wbCode c d).count ≤ c.count ∧ (∀ x ∈ (wbCode c d).left, x ≤ Y) ∧ (∀ x ∈ (wbCode c d).right, x ≤ Y) ∧
      ∀ x ∈ (wbCode c d).cornerNames, x ≤ Y := by
  have hL : ∀ i, c.L i ≤ Y := getD_le_of_forall hl
  have hR : ∀ i, c.R i ≤ Y := getD_le_of_forall hr
  have hN : ∀ i, c.cornerNames.getD i 0 ≤ Y := getD_le_of_forall hn
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [wbCode, ubCode, DartCode.restrict]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp only [wbCode, ubCode, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    refine (rankBelow_le _ _).trans ?_
    obtain ⟨j, hj⟩ := firstKept_eq_L (ubKeep c d) c.L c.count i
    rw [hj]; exact hL j
  · simp only [wbCode, ubCode, DartCode.restrict, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (rankBelow_le _ _).trans (hR _)
  · simp only [wbCode, ubCode, DartCode.restrict] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact hN i
      · exact hN _
    · exact hN _

/-- **The five lists of `wbCode` have one entry for each dart.** -/
theorem wbCode_width (c : DartCode) (d : ℕ) : (wbCode c d).width = 5 * (wbCode c d).count := by
  simp [wbCode, ubCode, DartCode.restrict, DartCode.width]; omega

end SymPlGH.Paper.Section14Record
