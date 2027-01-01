module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitPairs

/-!
# The unshaded bigon on records: a face read dart by dart (Theorem 14.10, `The diagram`)

A face of the record listed by a cycle of the face walk of the state has an old entry at each of its darts
(`faceOld`) and a new one after the visit (`faceNew`); its old and new readings are the joins of these entries against
the walk (`faceReading_old_eq`, `faceReading_new_eq`), and each old entry names the entry of the state before the visit
(`VisitCtx.faceOld_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The old entry of a dart of a face.** -/
def faceOld (r : Record) (e : Dt ≃ Fin r.graph.count) (f : List ℕ × List (List RItem) × ℕ) (w : Dt) : List RItem :=
  f.2.1.getD (f.1.idxOf (e w).val) []

/-- **The entry of a dart of a face after the visit.** -/
def faceNew (st : OState Dt) (r : Record) (e : Dt ≃ Fin r.graph.count) (V : WBVisitKeys)
    (f : List ℕ × List (List RItem) × ℕ) (w : Dt) : List RItem :=
  V.entry r (e w).val (e ((facePerm st.S)⁻¹ w)).val (faceOld r e f w)

section Face

variable {st : OState Dt} {r : Record} {e : Dt ≃ Fin r.graph.count} {f : List ℕ × List (List RItem) × ℕ}
  (hlt : ∀ i ∈ f.1, i < r.graph.count) (hnd : f.1.Nodup) (hlen : f.2.1.length = f.1.length)
  (hcyc : IsCycleList (facePerm st.S) (dartsOf e f.1))

include hlt hnd hlen in
theorem faceOld_getElem (k : ℕ) (hk : k < (dartsOf e f.1).length) :
    faceOld r e f ((dartsOf e f.1)[k]) = f.2.1[k]'(by rw [hlen, ← vac_dartsOf_length e f.1 hlt]; exact hk) := by
  unfold faceOld
  rw [vac_dartsOf_getElem e f.1 hlt k hk, hnd.idxOf_getElem]
  rw [List.getD_eq_getElem]

include hlt hnd hlen in
/-- **The old reading of a face** is the join of its old entries against the walk. -/
theorem faceReading_old_eq : Record.faceReading f = ((dartsOf e f.1).map (faceOld r e f)).reverse.flatten := by
  unfold Record.faceReading
  congr 2
  apply List.ext_getElem (by simp [hlen, vac_dartsOf_length e f.1 hlt])
  intro k h₁ h₂
  simp only [List.getElem_map]
  rw [faceOld_getElem hlt hnd hlen k (by simpa using h₂)]

include hlt hnd hlen hcyc in
/-- **The new reading of a face** is the join of its new entries against the walk. -/
theorem faceReading_new_eq (V : WBVisitKeys) :
    Record.faceReading (V.faceAfter r f) = ((dartsOf e f.1).map (faceNew st r e V f)).reverse.flatten := by
  have hDl := vac_dartsOf_length e f.1 hlt
  unfold Record.faceReading
  congr 2
  apply List.ext_getElem (by simp [WBVisitKeys.faceAfter, hlen, hDl])
  intro k h₁ h₂
  have hk : k < (dartsOf e f.1).length := by simpa using h₂
  have hkf : k < f.1.length := by rw [← hDl]; exact hk
  simp only [List.getElem_map, WBVisitKeys.faceAfter, List.getElem_zip]
  unfold faceNew
  rw [faceOld_getElem hlt hnd hlen k hk, vac_dartsOf_getElem e f.1 hlt k hk]
  congr 1
  have hp := IsCycleList.rotate_pred hcyc k hk
  rw [← hp, List.getElem_rotate, List.getElem_rotate]
  have hlt' : ((k + ((dartsOf e f.1).length - 1)) % (dartsOf e f.1).length) < (dartsOf e f.1).length :=
    Nat.mod_lt _ (by omega)
  rw [vac_dartsOf_getElem e f.1 hlt _ hlt']
  congr 1
  rw [hDl]

end Face

/-! ## In the context of the visit -/

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

/-- A list of items with words that reads no leg is empty. -/
theorem visit_items_nil_of_legs (ws : WordProgram) (nm : Naming) {its : List RItem}
    (hw : ∀ it ∈ its, ws.word it.node ≠ []) (h : readingLegs ws nm its = []) : its = [] := by
  cases its with
  | nil => rfl
  | cons a its =>
    exfalso
    have : a.legs ws nm = [] := by
      simp only [readingLegs, List.flatMap_cons, List.append_eq_nil_iff] at h; exact h.1
    simp only [RItem.legs] at this
    have hl := congrArg List.length this
    rw [length_names, List.length_nil] at hl
    exact hw a List.mem_cons_self (List.length_eq_zero_iff.mp hl)

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **A vertex whose tree is the empty COPY vertex has degree two**, and its white corner reads nothing. -/
theorem ghost_shape {v : VRec Dt} (hv : v ∈ t.verts) (hg : v.tree = .copy .nil) :
    t.S.left⁻¹ v.root = t.S.left v.root ∧ t.seg (t.S.left⁻¹ v.root) = [] := by
  have hit := c.hu.items v hv
  rw [hg] at hit
  have hall : ∀ x ∈ v.ds, t.cornerItems x = [] := by
    intro x hx
    have h0 : (v.ds.map t.cornerItems).flatten = [] := by rw [← hit]; rfl
    exact List.flatten_eq_nil_iff.mp h0 _ (List.mem_map_of_mem hx)
  have hwhite : ∀ x ∈ v.ds, t.black x = false ∧ t.seg x = [] := by
    intro x hx
    have := hall x hx
    unfold OState.cornerItems at this
    cases hb : t.black x
    · rw [hb] at this; exact ⟨rfl, by simpa using this⟩
    · rw [hb] at this; simp at this
  have hcyc := c.hu.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)
  simp only at hcyc
  -- the root is black, so the next dart back is a further dart
  have hroot : t.black v.root = true := c.hu.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
  have hne : v.ds ≠ [] := by
    intro h
    rw [h] at hcyc
    have := hcyc.2.2 0 (by simp)
    simp at this
    have hb := visit_black_left t v.root
    rw [show t.S.left v.root = v.root by
      have : t.S.left⁻¹ v.root = v.root := this
      calc t.S.left v.root = t.S.left (t.S.left⁻¹ v.root) := by rw [this]
        _ = v.root := by simp] at hb
    rw [hroot] at hb; cases hb
  obtain ⟨x₁, ds', hds⟩ := List.exists_cons_of_ne_nil hne
  rw [hds] at hcyc
  have hx₁ : t.S.left⁻¹ v.root = x₁ := by
    have := hcyc.2.2 0 (by simp)
    simpa using this
  have hds' : ds' = [] := by
    by_contra hne'
    obtain ⟨x₂, ds'', rfl⟩ := List.exists_cons_of_ne_nil hne'
    have hx₂ : t.S.left⁻¹ x₁ = x₂ := by
      have := hcyc.2.2 1 (by simp)
      have h2 : 2 % (ds''.length + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      simpa [h2] using this
    have hb := visit_black_left t x₂
    rw [← hx₂, show t.S.left (t.S.left⁻¹ x₁) = x₁ by simp, (hwhite x₁ (by rw [hds]; simp)).1] at hb
    rw [hx₂] at hb
    have := (hwhite x₂ (by rw [hds]; simp)).1
    rw [this] at hb; cases hb
  subst hds'
  have hback : t.S.left⁻¹ x₁ = v.root := by
    have := hcyc.2.2 1 (by simp)
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [hx₁]
    calc x₁ = t.S.left (t.S.left⁻¹ x₁) := by simp
      _ = t.S.left v.root := by rw [hback]
  · rw [hx₁]; exact (hwhite x₁ (by rw [hds]; simp)).2

/-- **The old entry of a dart of a face** names the entry of the state, starts with the stretch of its edge, and is
made of items of the trees. -/
theorem faceOld_spec {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {w : Dt} (hw : w ∈ dartsOf e f.1) :
    t.deco.entry w ((facePerm t.S)⁻¹ w) = (readingLegs r.program nm (faceOld r e f w)).map Sum.inl ∧
      r.stretchItems (e (t.S.right w)).val <+: faceOld r e f w ∧
      ∀ it ∈ faceOld r e f w, it ∈ r.rtrees.flatMap RTree.ritems := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := by
    have := c.si.facesNodup.1
    exact (List.nodup_flatMap.mp this).1 f hf
  have hDl := vac_dartsOf_length e f.1 hlt
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hk2 : k < f.2.1.length := by rw [hlen, ← hDl]; exact hk
  have hold' := (List.forall₂_iff_get.mp hold).2 k (by simp; exact hk) hk2
  simp only [List.get_eq_getElem, List.getElem_zip] at hold'
  rw [IsCycleList.rotate_pred hcyc k hk] at hold'
  rw [faceOld_getElem hlt hnd hlen k hk]
  refine ⟨hold', ?_, fun it hit => c.item_of_face hf (List.getElem_mem hk2) hit⟩
  have hstart := c.si.entriesStart f hf (f.1[k]'(by omega), f.2.1[k]) (by
    rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩)
  simp only at hstart
  rw [show r.graph.right.getD (f.1[k]'(by omega)) 0 = (e (t.S.right (dartsOf e f.1)[k])).val by
    rw [← vac_dartsOf_getElem e f.1 hlt k hk]; exact (c.den_R _).symm] at hstart
  exact hstart

/-- The words of the items of the trees are not empty. -/
theorem tree_item_word_ne {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) : r.program.word it.node ≠ [] := by
  obtain ⟨T, hT, hitT⟩ := List.mem_flatMap.mp hit
  exact c.si.wordsNonempty _ (RTree.visit_ritems_node_lt T (c.si.treesBelow T hT) it hitT)

/-- **The old items of a white corner after the stretch** name the white corner two steps back. -/
theorem rest_legs {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {w : Dt} (hw : w ∈ dartsOf e f.1) :
    itemLegs (t.seg (t.S.left⁻¹ w)) =
      readingLegs r.program nm ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length) := by
  obtain ⟨h₁, ⟨rest, hrest⟩, -⟩ := c.faceOld_spec hf hold hcyc hw
  unfold Deco.entry at h₁
  rw [← hrest, readingLegs_cat, List.map_append] at h₁
  have hf' : (t.deco.fringeLegs (t.deco.right w)).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) =
      (readingLegs r.program nm (r.stretchItems (e (t.S.right w)).val)).map
        (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) := by
    rw [c.fringeLegs_old]; rfl
  rw [hf'] at h₁
  have h₂ := List.append_cancel_left h₁
  have hr : t.deco.right ((facePerm t.S)⁻¹ w) = t.S.left⁻¹ w := by
    show t.S.right _ = _
    rw [facePerm_inv_apply, t.C.pairInvolutive]
  rw [hr] at h₂
  show itemLegs (t.deco.seg _) = _
  rw [h₂, visit_itemLegs_inl, ← hrest, List.drop_left]

/-- **The entry after the visit at a ghost root**: only the stretch of its edge. -/
theorem faceNew_ghost {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {g : Dt} (hg : g ∈ dartsOf e f.1)
    {v : VRec Dt} (hv : v ∈ t.verts) (hvg : v.root = g) (hvt : v.tree = .copy .nil) (hcsd : pl.csd g = none) :
    faceNew t r e V f g = V.stretchItemsAfter r (e (t.S.right g)).val := by
  obtain ⟨hl, hseg⟩ := c.ghost_shape hv hvt
  rw [hvg] at hl hseg
  have hll : t.S.left⁻¹ (t.S.left⁻¹ g) = g := by rw [hl]; simp
  unfold faceNew
  rw [c.visit_entry_split, hcsd, hll, hcsd]
  have hrest := c.rest_legs hf hold hcyc hg
  rw [hseg] at hrest
  have hnil := visit_items_nil_of_legs r.program nm (fun it hit => c.tree_item_word_ne
    ((c.faceOld_spec hf hold hcyc hg).2.2 it (List.mem_of_mem_drop hit))) hrest.symm
  rw [hnil]
  simp

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
