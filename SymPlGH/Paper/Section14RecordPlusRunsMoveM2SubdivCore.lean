module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivView
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The invariants of the run on a rotated list of darts (Lemma 14.8)

Rotating the list of darts of a face together with its entries (`Record.rotDarts`) keeps the invariants of the run
but those of the contents (`runInvCore_rotDarts`): every face is a face of the record or a rotation of one, with the
same content, and the items of the readings are the same up to order. So the view of the rotated record keeps them
when the rotated record does (`m2RotView_runInvCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit}

section Rot

variable (s : Record) (fi k : ℕ)

theorem rotDarts_contents : (s.rotDarts fi k).faces.map (fun f => f.2.2) = s.faces.map (fun f => f.2.2) := by
  unfold Record.rotDarts
  simp only
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

theorem mem_rotDarts_faces {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ (s.rotDarts fi k).faces) :
    ∃ g ∈ s.faces, f = g ∨ f = (g.1.rotate k, g.2.1.rotate k, g.2.2) := by
  unfold Record.rotDarts at hf
  simp only at hf
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  have hj' : j < s.faces.length := by simpa using hj
  refine ⟨s.faces[j], List.getElem_mem hj', ?_⟩
  rw [List.getElem_modify]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem rotDarts_flatMap_perm {β : Type} (F : List ℕ × List (List RItem) × ℕ → List β)
    (hF : ∀ g, (F (g.1.rotate k, g.2.1.rotate k, g.2.2)).Perm (F g)) :
    ((s.rotDarts fi k).faces.flatMap F).Perm (s.faces.flatMap F) := by
  show ((s.faces.modify fi fun f => (f.1.rotate k, f.2.1.rotate k, f.2.2)).flatMap F).Perm _
  by_cases hfi : fi < s.faces.length
  · rw [List.modify_eq_take_cons_drop hfi]
    conv_rhs => rw [← List.take_append_drop fi s.faces, ← List.getElem_cons_drop hfi]
    simp only [List.flatMap_append, List.flatMap_cons]
    exact List.Perm.append_left _ (List.Perm.append_right _ (hF _))
  · rw [List.modify_eq_self (by omega)]

theorem rotDarts_allItems_perm : (s.rotDarts fi k).allItems.Perm s.allItems :=
  rotDarts_flatMap_perm s fi k (fun f => f.2.1.flatten) fun g => (List.rotate_perm _ _).flatten

theorem rotDarts_darts_perm : ((s.rotDarts fi k).faces.flatMap Prod.fst).Perm (s.faces.flatMap Prod.fst) :=
  rotDarts_flatMap_perm s fi k Prod.fst fun g => List.rotate_perm _ _

theorem mem_zip_rotate_faces {α β : Type} {l : List α} {e : List β} (h : e.length = l.length) (k : ℕ) {a : α × β}
    (ha : a ∈ (l.rotate k).zip (e.rotate k)) : a ∈ l.zip e := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  simp only [List.length_zip, List.length_rotate, h, Nat.min_self] at hj
  rw [List.getElem_zip, List.getElem_rotate, List.getElem_rotate]
  have hpos : 0 < l.length := by omega
  have hi : (j + k) % l.length < l.length := Nat.mod_lt _ hpos
  refine List.mem_iff_getElem.mpr ⟨(j + k) % l.length, by simp [h]; exact hi, ?_⟩
  rw [List.getElem_zip]
  simp only [h]

end Rot

/-- **Rotating the list of darts of a face keeps the invariants of the run but those of the contents.** -/
theorem runInvCore_rotDarts {s : Record} (h : RunInvCore K s) (fi k : ℕ) : RunInvCore K (s.rotDarts fi k) := by
  have hc := rotDarts_contents s fi k
  have hall := rotDarts_allItems_perm s fi k
  have hmem : ∀ f ∈ (s.rotDarts fi k).faces, ∃ g ∈ s.faces, f = g ∨ f = (g.1.rotate k, g.2.1.rotate k, g.2.2) :=
    fun f hf => mem_rotDarts_faces s fi k hf
  have hcont : ∀ f ∈ (s.rotDarts fi k).faces, ∃ g ∈ s.faces, f.2.2 = g.2.2 := by
    intro f hf
    obtain ⟨g, hg, e | e⟩ := hmem f hf
    · exact ⟨g, hg, by rw [e]⟩
    · exact ⟨g, hg, by rw [e]⟩
  refine ⟨h.backward, h.normal, h.treesBelow, h.fit, ?_, h.typed, h.exprsBelow, h.exprLinear, h.exprBackward, ?_,
    ?_, h.stretchesKeyed, ?_, h.keysNodup, h.wordsNonempty, h.formItems, ?_, h.formsNodup, h.formsInBanks,
    h.formsGen, h.exprTyped, ?_, ?_, h.fixedArity, h.stretchesShaded, ?_⟩
  · refine ⟨(hall.map _).nodup_iff.mpr h.keyed.1, fun i hi => h.keyed.2 i (hall.subset hi)⟩
  · refine ⟨by
      show ((s.rotDarts fi k).faces.map fun f => f.2.2).Nodup
      rw [hc]; exact h.contentsFree.1, fun f hf => ?_⟩
    obtain ⟨g, hg, e⟩ := hcont f hf
    rw [e]; exact h.contentsFree.2 g hg
  · intro f hf
    obtain ⟨g, hg, e⟩ := hcont f hf
    rw [e]; exact h.contentLegs g hg
  · refine ⟨(rotDarts_darts_perm s fi k).nodup_iff.mpr h.facesNodup.1, fun f hf i hi => ?_, fun f hf => ?_⟩
    · obtain ⟨g, hg, e | e⟩ := hmem f hf
      · rw [e] at hi; exact h.facesNodup.2.1 g hg i hi
      · rw [e] at hi; exact h.facesNodup.2.1 g hg i ((List.mem_rotate).mp hi)
    · obtain ⟨g, hg, e | e⟩ := hmem f hf
      · rw [e]; exact h.facesNodup.2.2 g hg
      · rw [e]; simp only [List.length_rotate]; exact h.facesNodup.2.2 g hg
  · intro fm hfm
    obtain ⟨h1, h2, h3⟩ := h.mapsFree fm hfm
    refine ⟨h1, h2, fun f hf => ?_⟩
    obtain ⟨g, hg, e⟩ := hcont f hf
    rw [e]; exact h3 g hg
  · intro f hf a ha
    obtain ⟨g, hg, e | e⟩ := hmem f hf
    · rw [e] at ha; exact h.entriesStart g hg a ha
    · have hl := h.facesNodup.2.2 g hg
      rw [e] at ha
      exact h.entriesStart g hg a (mem_zip_rotate_faces hl k ha)
  · intro it hit; exact h.itemsOfTrees it (hall.subset hit)
  · have hb : (s.rotDarts fi k).below = s.below := by
      funext n i
      induction n generalizing i with
      | zero => rfl
      | succ n ih =>
        have e : (s.rotDarts fi k).below n = s.below n := funext ih
        simp only [Record.below, e]; rfl
    have hel : (s.rotDarts fi k).exprs = s.exprs := rfl
    have hfo : (s.rotDarts fi k).forms = s.forms := rfl
    obtain ⟨b1, b2, b3⟩ := h.belowSep
    unfold Record.BelowSep
    rw [hb, hel, hfo]
    refine ⟨by
      show (((s.rotDarts fi k).faces.map fun f => f.2.2).flatMap _).Nodup
      rw [hc]; exact b1, b2, fun f hf fm hfm hne x hx => ?_⟩
    obtain ⟨g, hg, e⟩ := hcont f hf
    rw [e] at hne hx
    exact b3 g hg fm hfm hne x hx

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The view of the rotated record keeps the invariants of the run but those of the contents**, when the rotated
record does. -/
theorem m2RotView_runInvCore {r : Record} {d : ℕ} (h : RunInvCore K (m2RotStage ops r d)) :
    RunInvCore K (r.m2RotView ops d) := by
  cases hw : r.m2Wrap d
  · rw [m2RotView_of_not ops hw]
    unfold m2RotStage at h; rw [hw] at h; exact h
  · rw [m2RotView_of_wrap ops hw]; exact runInvCore_rotDarts h _ _

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The darts and the entries of the faces of the view**: those of the record, the list of the white face around
`z` rotated at `R (L z)` when its content is rotated. -/
theorem m2RotView_face_pair {r : Record} {d i : ℕ} (hi : i < r.faces.length) :
    ∃ hv : i < (r.m2RotView ops d).faces.length,
      (((r.m2RotView ops d).faces[i]).1, ((r.m2RotView ops d).faces[i]).2.1) =
        if r.m2Wrap d = true ∧ i = r.m2WhiteIdx d then
          ((r.faces[i]).1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))),
            (r.faces[i]).2.1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))))
        else ((r.faces[i]).1, (r.faces[i]).2.1) := by
  have hA := m2RotStage_agree ops r d
  have hlen₁ : (m2RotStage ops r d).faces.length = r.faces.length := by
    have := congrArg List.length hA.faces; simpa using this
  have hcomp : ∀ (h₁ : i < (m2RotStage ops r d).faces.length),
      (((m2RotStage ops r d).faces[i]).1, ((m2RotStage ops r d).faces[i]).2.1) = ((r.faces[i]).1, (r.faces[i]).2.1) := by
    intro h₁
    have := congrArg (fun l => l[i]?) hA.faces
    try simp only at this
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem hi] at this
    simpa using this
  have hi₁ : i < (m2RotStage ops r d).faces.length := by rw [hlen₁]; exact hi
  cases hw : r.m2Wrap d
  · have e : r.m2RotView ops d = r := by unfold Record.m2RotView; rw [hw]; rfl
    refine ⟨by rw [e]; exact hi, ?_⟩
    simp only [Bool.false_eq_true, false_and, if_false]
    simp only [e]
  · have e : r.m2RotView ops d = (m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
        ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))) := by
      unfold Record.m2RotView; rw [hw]; rfl
    have hv : i < (r.m2RotView ops d).faces.length := by rw [e]; simp [Record.rotDarts]; exact hi₁
    refine ⟨hv, ?_⟩
    simp only [true_and]
    have hf : (r.m2RotView ops d).faces = (m2RotStage ops r d).faces.modify (r.m2WhiteIdx d)
        fun f => (f.1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))),
          f.2.1.rotate ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))), f.2.2) := by rw [e]; rfl
    have hc := hcomp hi₁
    simp only [Prod.mk.injEq] at hc
    simp only [hf, List.getElem_modify]
    split_ifs with h1 h2 h2
    · simp [hc.1, hc.2]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp [hc.1, hc.2]

end SymPlGH.Paper.Section14Record
