module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsClose

/-!
# The unshaded bigon on records: faces and forms between the steps of the merged content (Theorem 14.10)

The invariants of a record between the stages give, for every face, the form of its content with the invariants of
a rotation (`faceRot_of_stage`); they pass to the record after a step on another face (`FaceRot.of_step`). Two values
agree when they have the same strings and the same entries at the outputs of the length of their target
(`NVal.AgreeOut`); the rotation, the tensor product and the closing respect the agreement.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Agreeing values -/

/-- **Two values agree**: the same strings, and the same entries at every output of the length of the target. -/
def NVal.AgreeOut (x y : NVal) : Prop :=
  x.src = y.src ∧ x.tgt = y.tgt ∧ ∀ o i, o.length = x.tgt.length → x.f o i = y.f o i

theorem NVal.AgreeOut.refl (x : NVal) : x.AgreeOut x := ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem NVal.AgreeOut.symm {x y : NVal} (h : x.AgreeOut y) : y.AgreeOut x :=
  ⟨h.1.symm, h.2.1.symm, fun o i ho => (h.2.2 o i (by rw [h.2.1]; exact ho)).symm⟩

theorem NVal.AgreeOut.trans {x y z : NVal} (h₁ : x.AgreeOut y) (h₂ : y.AgreeOut z) : x.AgreeOut z :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun o i ho =>
    (h₁.2.2 o i ho).trans (h₂.2.2 o i (by rw [← h₁.2.1]; exact ho))⟩

theorem NVal.AgreeOut.of_eq {x y : NVal} (h : x = y) : x.AgreeOut y := h ▸ NVal.AgreeOut.refl x

theorem NVal.AgreeOut.rotateOut {x y : NVal} (h : x.AgreeOut y) (n : ℕ) : (NVal.rotateOut n x).AgreeOut (NVal.rotateOut n y) := by
  refine ⟨h.1, by simp only [NVal.rotateOut, h.2.1], fun o i ho => ?_⟩
  simp only [NVal.rotateOut] at ho ⊢
  rw [← h.2.1]
  refine h.2.2 _ _ ?_
  simp only [List.length_append, List.length_drop, List.length_take] at ho ⊢
  omega

theorem NVal.AgreeOut.tensor {x y x' y' : NVal} (h : x.AgreeOut y) (h' : x'.AgreeOut y') : (x.tensor x').AgreeOut (y.tensor y') := by
  refine ⟨by simp only [NVal.tensor, h.1, h'.1], by simp only [NVal.tensor, h.2.1, h'.2.1], fun o i ho => ?_⟩
  simp only [NVal.tensor, List.length_append] at ho ⊢
  rw [← h.2.1, ← h.1, h.2.2 _ _ (by simp; omega), h'.2.2 _ _ (by simp; omega)]

theorem NVal.AgreeOut.closeOut {x y : NVal} (h : x.AgreeOut y) (dim : ℕ → ℕ) {n m : ℕ} (hnm : n + 2 * m ≤ x.tgt.length) :
    (NVal.closeOut dim n m x).AgreeOut (NVal.closeOut dim n m y) := by
  refine ⟨h.1, by simp only [NVal.closeOut, h.2.1], fun o i ho => ?_⟩
  simp only [NVal.closeOut, List.length_append, List.length_take, List.length_drop] at ho ⊢
  rw [← h.2.1]
  refine sumOver_congr dim _ fun u hu => h.2.2 _ _ ?_
  have hl := valid_length hu
  simp only [List.length_take, List.length_drop] at hl
  simp only [List.length_append, List.length_take, List.length_drop, List.length_reverse]
  omega

theorem NVal.AgreeOut.closeOut_zero (x : NVal) (dim : ℕ → ℕ) (n : ℕ) : (NVal.closeOut dim n 0 x).AgreeOut x := by
  refine ⟨rfl, by simp [NVal.closeOut], fun o i ho => ?_⟩
  simp only [NVal.closeOut, Nat.mul_zero, Nat.add_zero, List.take_zero, sumOver, List.append_nil,
    List.reverse_nil]
  rw [List.take_append_drop]

theorem NVal.AgreeOut.rotateOut_zero (x : NVal) : (NVal.rotateOut 0 x).AgreeOut x := by
  refine ⟨rfl, by simp [NVal.rotateOut], fun o i ho => ?_⟩
  simp only [NVal.rotateOut, List.length_drop, List.length_take, List.drop_zero, List.take_zero,
    List.append_nil, Nat.sub_zero] at ho ⊢
  rw [← ho, List.drop_length, List.take_length, List.nil_append]

/-! ## The items of the readings -/

mutual
theorem RTree.node_lt_of_ritems_mg {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.node_lt_of_ritems_mg cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.node_lt_of_ritems_mg c h.2 it hit
    · exact h.1
  | .readout key k p dd, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.node_lt_of_ritems_mg {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.node_lt_of_ritems_mg t h.1 it hit
    · exact RForest.node_lt_of_ritems_mg rest h.2 it hit
end

/-- **The items of the readings refer to the program.** -/
theorem allItems_node_lt_mg {r : Record} (hI : StageInv K letters r) : ∀ it ∈ r.allItems, it.node < r.program.length := by
  intro it hit
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
  exact RTree.node_lt_of_ritems_mg t (hI.treesBelow t ht) it hit'

theorem mem_allItems_of_reading_mg {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it : RItem}
    (hit : it ∈ Record.faceReading f) : it ∈ r.allItems := by
  unfold Record.faceReading at hit
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
  exact List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hil⟩⟩

/-! ## The forms of the faces -/

/-- **The form of the content of a face, with the invariants of a rotation**, in a record with the invariants between
the stages and sound forms; the forms have distinct nodes and the bank wires are those of the kit. -/
theorem faceRot_of_stage {r : Record} (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {fi : ℕ} (hfi : fi < r.faces.length) :
    ∃ fm, FaceRot K Kt letters (fun s b => K.bank s (K.wire b)) r fi fm := by
  have hmem : r.faces[fi] ∈ r.faces := List.getElem_mem hfi
  obtain ⟨f₀, hf₀, hf₀n⟩ := hF.2 _ hmem
  cases hfo : r.formOfNode (r.contentOf fi) with
  | none =>
    exfalso
    unfold Record.formOfNode at hfo
    rw [List.find?_eq_none] at hfo
    refine hfo f₀ hf₀ ?_
    simp only [decide_eq_true_eq]
    show f₀.node = (r.faces.getD fi ([], [], 0)).2.2
    rw [List.getD_eq_getElem _ _ hfi]; exact hf₀n
  | some fm =>
    have hfm : fm ∈ r.forms := List.mem_of_find?_eq_some hfo
    have hsound : r.FormSoundAt K Kt fm := ((formsSound_iff K Kt r).mp hF).1 fm hfm
    obtain ⟨src, tgt, hnl, hml⟩ := hS.formItems fm hfm
    have hmt : (nodeValue K r fm.map).tgt = (nodeValue K r fm.node).tgt := by
      obtain ⟨s₁, t₁, e₁, -, w₁, -⟩ := hS.typed fm.map hsound.2.1
      obtain ⟨s₂, t₂, e₂, -, w₂, -⟩ := hS.typed fm.node hsound.1
      rw [hml] at e₁; rw [hnl] at e₂
      cases e₁; cases e₂
      rw [← w₁, ← w₂]
    exact ⟨fm, hS.backward, hS.exprsBelow, hS.programOn, hfi, hfo, hfm,
      fun h hh => (((formsSound_iff K Kt r).mp hF).1 h hh).1, hsound, (hS.formsInBanks fm hfm).1,
      (hS.formsInBanks fm hfm).2, hmt⟩

/-- The content of a face is kept when the content of another face is set. -/
theorem contentOf_modify_ne_mg (faces : List (List ℕ × List (List RItem) × ℕ)) {fi fj : ℕ} (h : fi ≠ fj)
    (g : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) :
    ((faces.modify fj g).getD fi ([], [], 0)).2.2 = (faces.getD fi ([], [], 0)).2.2 := by
  have h' : fj ≠ fi := Ne.symm h
  simp [List.getD_eq_getElem?_getD, List.getElem?_modify, h']

/-- The form found for a node is kept when the form of another node is replaced by a form of a third node. -/
theorem find?_map_ite_ne (l : List BVForm) {a c : ℕ} {x : BVForm} (hca : c ≠ a) (hcx : c ≠ x.node) :
    (l.map fun h => if h.node = a then x else h).find? (fun fm => decide (fm.node = c)) =
      l.find? (fun fm => decide (fm.node = c)) := by
  rw [List.find?_map]
  have e : l.find? ((fun fm : BVForm => decide (fm.node = c)) ∘ fun h => if h.node = a then x else h) =
      l.find? (fun fm => decide (fm.node = c)) := by
    refine List.find?_congr rfl fun h _ => ?_
    simp only [Function.comp_apply]
    by_cases e : h.node = a
    · simp only [e, if_true]
      rw [decide_eq_false hcx.symm]
      have : ¬ a = c := Ne.symm hca
      simp [e, this]
    · simp [e]
  rw [e]
  cases hf : l.find? (fun fm => decide (fm.node = c)) with
  | none => rfl
  | some h =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    have hna : h.node ≠ a := by rw [this]; exact hca
    simp [hna]

/-- The nodes of the forms stay distinct when the form of a node is replaced by a form of the same or of a new node. -/
theorem nodup_map_ite_form {l : List BVForm} (hnd : (l.map BVForm.node).Nodup) (a : ℕ) {x : BVForm}
    (hx : x.node = a ∨ ∀ h ∈ l, h.node ≠ x.node) :
    ((l.map fun h => if h.node = a then x else h).map BVForm.node).Nodup := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    have ih' := ih hnd.2 (hx.imp_right fun H h hh => H h (List.mem_cons_of_mem _ hh))
    refine ⟨fun hc => ?_, ih'⟩
    rw [List.map_map, List.mem_map] at hc
    obtain ⟨d, hd, hcb⟩ := hc
    simp only [Function.comp_apply] at hcb
    by_cases e₁ : b.node = a <;> by_cases e₂ : d.node = a <;> simp only [e₁, e₂, ite_true, ite_false] at hcb
    · exact hnd.1 (List.mem_map.mpr ⟨d, hd, by rw [e₁, e₂]⟩)
    · rcases hx with hx | hx
      · exact e₂ (hcb.trans hx)
      · exact hx d (List.mem_cons_of_mem _ hd) hcb
    · rcases hx with hx | hx
      · exact e₁ (hcb.symm.trans hx)
      · exact hx b List.mem_cons_self hcb.symm
    · exact hnd.1 (List.mem_map.mpr ⟨d, hd, hcb⟩)

/-- **The invariants of a rotation of a face pass to the record after a step that kept its content and its form.** -/
theorem FaceRot.of_step (hK : K.DetachedLocal) {r r' : Record} {fi : ℕ} {fm fm' : BVForm}
    (hr : FaceRot K Kt letters bank r fi fm) (hr' : FaceRot K Kt letters bank r' fi fm') (fj : ℕ) {fn : BVForm}
    (hext : r.Extends r') (hface : fj < r'.faces.length) (hc : r'.contentOf fj = r.contentOf fj)
    (hform : r'.formOfNode (r.contentOf fj) = some fn) (hmem : fn ∈ r'.forms)
    (hsound : r.FormSoundAt K Kt fn) (hR : OptBank bank true fn.right) (hL : OptBank bank false fn.left)
    (hmt : (nodeValue K r fn.map).tgt = (nodeValue K r fn.node).tgt) :
    FaceRot K Kt letters bank r' fj fn := by
  refine ⟨hr'.backward, hr'.below, hr'.on, hface, by rw [hc]; exact hform, hmem, hr'.nodes,
    hsound.extend_mg hK hext hr.backward hr.below, hR, hL, ?_⟩
  rw [nodeValue_extend hK hext hr.backward hr.below _ hsound.2.1,
    nodeValue_extend hK hext hr.backward hr.below _ hsound.1, hmt]
