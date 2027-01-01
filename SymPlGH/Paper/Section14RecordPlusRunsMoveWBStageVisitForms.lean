module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedFormStages
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvStage

/-!
# The stored forms after the visit (proof of Lemma 14.23, the stored forms)

The content step of the visit of the unshaded bigon at a face (`WBVisitKeys.contentStep`: the rotations past the
items of the shift, the placed cups, and the rotation when a cup wraps) is a stage on the form of the content of that
face (`SbStage`, `WBVisitKeys.sbStage_contentStep`). Along the faces of the record, the form of the content of every
face of the record after the visit is reached from the form of the same content before the visit by such a stage,
while the steps at the other faces keep it (`WBVisitKeys.visitRecord_formStages`): on the expansions of a later record
the runs of the old map against its node give those of the new map against the new node, with the same codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem formOfNode_node {s : Record} {c : ℕ} {fm : BVForm} (h : s.formOfNode c = some fm) : fm.node = c := by
  unfold Record.formOfNode at h
  simpa using List.find?_some h

/-- **The cups placed in the content of the face `fi` are a stage.** -/
theorem sbStage_cupsAt {fi : ℕ} (q : ℕ) : ∀ (l : List ℕ) (s : Record) {fm : BVForm},
    fi < s.faces.length → s.formOfNode (s.contentOf fi) = some fm → Record.FormsBelow s →
    ∃ f', SbStage Cat K s (Record.cupsAt q fi l s) fi fm f'
  | [], s, _, _, hfo, hB => ⟨_, SbStage.refl hfo hB⟩
  | pos :: l, s, _, hfi, hfo, hB => by
    obtain ⟨f₁, h₁⟩ := sbStage_cupFace (Cat := Cat) (K := K) s hfi hfo hB q pos
    obtain ⟨f₂, h₂⟩ := sbStage_cupsAt q l _ (by rw [h₁.faces]; exact hfi) h₁.form h₁.below
    exact ⟨f₂, h₁.trans h₂⟩

/-- **The runs of the form `fm` carried to `f'` on the expansions of every record extending `s`.** -/
def FormTransfer (Cat : PlusCatalogue P) (K : RecordKit) (s : Record) (fm f' : BVForm) : Prop :=
  ∀ R : Record, s.Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
    (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node)) ∧
    (Record.FormAtX Cat K R fm.map fm.node → Record.TgtNodesAt K R fm.node →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
      Record.FormAtX Cat K R f'.map f'.node ∧ Record.TgtNodesAt K R f'.node ∧
        codesAt (Record.nodeTagged Cat K R f'.map) 0 = codesAt (Record.nodeTagged Cat K R fm.map) 0)

theorem FormTransfer.mono {s s' : Record} {fm f' : BVForm} (h : FormTransfer Cat K s fm f') (he : s.Extends s') :
    FormTransfer Cat K s' fm f' := fun R hR => h R (he.trans_mg hR)

namespace WBVisitKeys

/-- **The record of the visit after the first `k` faces.** -/
def visitPipe {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (r : Record) (V : WBVisitKeys) (ops : KitFormOps K Kt letters bank Gen) (k : ℕ) : Record :=
  (List.range k).foldl (fun s fi => V.contentStep (K := K) r ops fi s) (V.visitBase r)

theorem visitPipe_succ {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (r : Record) (V : WBVisitKeys) (ops : KitFormOps K Kt letters bank Gen) (k : ℕ) :
    V.visitPipe r ops (k + 1) = V.contentStep (K := K) r ops k (V.visitPipe r ops k) := by
  unfold visitPipe; rw [List.range_succ, List.foldl_append]; rfl

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r : Record) (V : WBVisitKeys)

/-- **The content step of the visit at the face `fi` is a stage on the form of its content.** -/
theorem sbStage_contentStep {fi : ℕ} {s : Record} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : Record.FormsBelow s) :
    ∃ f', SbStage Cat K s (V.contentStep (K := K) r ops fi s) fi fm f' := by
  set f := r.faces.getD fi ([], [], 0)
  set C := V.faceCups r f
  set O := Record.faceReading f
  set N := Record.faceReading (V.faceAfter r f)
  obtain ⟨f₁, S₁⟩ := sbStage_rotItems (Cat := Cat) (K := K) ops ((O.take (V.shift r C O N)).map r.itemOf) s hfi hfo hB
  obtain ⟨f₂, S₂⟩ := sbStage_cupsAt (Cat := Cat) (K := K) V.PQ (cupPositions r C (startReading C N)) _
    (by rw [S₁.faces]; exact hfi) S₁.form S₁.below
  have hc : V.contentStep (K := K) r ops fi s = if wraps C N then
      (Record.cupsAt V.PQ fi (cupPositions r C (startReading C N))
        (Record.rotItems ops fi ((O.take (V.shift r C O N)).map r.itemOf) s)).rotItemFace (K := K) ops fi
        (.node V.PQ false)
      else Record.cupsAt V.PQ fi (cupPositions r C (startReading C N))
        (Record.rotItems ops fi ((O.take (V.shift r C O N)).map r.itemOf) s) := rfl
  rw [hc]
  split
  · obtain ⟨f₃, S₃⟩ := sbStage_rotItemFace (Cat := Cat) (K := K) ops _ (by rw [S₂.faces, S₁.faces]; exact hfi)
      S₂.form S₂.below (.node V.PQ false)
    exact ⟨f₃, S₁.trans (S₂.trans S₃)⟩
  · exact ⟨f₂, S₁.trans S₂⟩

section Fold

variable {r V} {Kt' : OpenKit}

theorem visitBase_contentOf_any (g : ℕ) : (V.visitBase r).contentOf g = r.contentOf g := by
  unfold Record.contentOf
  simp only [visitBase_faces]
  by_cases hg : g < r.faces.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getD_eq_getElem _ _ hg, List.getElem_map]; rfl
  · rw [List.getD_eq_default _ _ (by simpa using hg), List.getD_eq_default _ _ (by omega)]

/-- **The stored forms along the faces of the visit** (see the head of the file). -/
theorem visitPipe_formStages (hS : StageInv K letters r) (hF : r.FormsSound K Kt') :
    ∀ k ≤ r.faces.length,
      (V.visitPipe r ops k).faces.length = r.faces.length ∧ Record.FormsBelow (V.visitPipe r ops k) ∧
      r.exprs.length ≤ (V.visitPipe r ops k).exprs.length ∧ (V.visitBase r).Extends (V.visitPipe r ops k) ∧
      (∀ g, k ≤ g → g < r.faces.length → (V.visitPipe r ops k).contentOf g = r.contentOf g ∧
        (V.visitPipe r ops k).formOfNode ((V.visitPipe r ops k).contentOf g) = r.formOfNode (r.contentOf g)) ∧
      (∀ g < k, ∃ fm f', r.formOfNode (r.contentOf g) = some fm ∧
        (V.visitPipe r ops k).formOfNode ((V.visitPipe r ops k).contentOf g) = some f' ∧
        (f'.node = fm.node ∨ r.exprs.length ≤ f'.node) ∧ FormTransfer Cat K (V.visitPipe r ops k) fm f') ∧
      (∀ h ∈ (V.visitPipe r ops k).forms, h ∈ r.forms ∨ r.exprs.length ≤ h.node) := by
  have hFs := (formsSound_iff K Kt' r).mp hF
  have hcnt : ∀ g < r.faces.length, ∃ fm, r.formOfNode (r.contentOf g) = some fm ∧ fm ∈ r.forms ∧
      fm.node = r.contentOf g := fun g hg => by
    have hm : r.faces.getD g ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
    exact Record.formOfNode_spec (hFs.2 _ hm)
  have hclt : ∀ g < r.faces.length, r.contentOf g < r.exprs.length := fun g hg => by
    obtain ⟨fm, -, hm, he⟩ := hcnt g hg
    rw [← he]; exact (hFs.1 fm hm).1
  have hcne : ∀ g < r.faces.length, ∀ g' < r.faces.length, g ≠ g' → r.contentOf g ≠ r.contentOf g' := by
    intro g hg g' hg' hne he
    have hnd := hS.contentsFree.1
    unfold Record.contentOf at he
    rw [List.getD_eq_getElem _ _ hg, List.getD_eq_getElem _ _ hg'] at he
    have : (r.faces.map fun f => f.2.2)[g]'(by simpa using hg) = (r.faces.map fun f => f.2.2)[g']'(by simpa using hg') := by
      simpa using he
    exact hne ((hnd.getElem_inj_iff).mp this)
  intro k
  induction k with
  | zero =>
    intro _
    have e0 : V.visitPipe r ops 0 = V.visitBase r := rfl
    rw [e0]
    refine ⟨by simp, fun h hh => ⟨(hFs.1 h hh).1, (hFs.1 h hh).2.1⟩, le_rfl, Record.extends_refl_mg _,
      fun g _ _ => ⟨visitBase_contentOf_any g, by rw [visitBase_contentOf_any]; rfl⟩, fun g hg => absurd hg (by omega),
      fun h hh => .inl hh⟩
  | succ k ih =>
    intro hk
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (by omega)
    rw [visitPipe_succ]
    set s := V.visitPipe r ops k with hs
    obtain ⟨fm, hfm, hmem, hnode⟩ := hcnt k (by omega)
    obtain ⟨c5, f5⟩ := i5 k le_rfl (by omega)
    have hfo : s.formOfNode (s.contentOf k) = some fm := by rw [f5, hfm]
    obtain ⟨f', S⟩ := sbStage_contentStep (Cat := Cat) (K := K) ops r V (by rw [i1]; omega) hfo i2
    have hL := S.ext.length_le
    refine ⟨by rw [S.faces, i1], S.below, le_trans i3 hL, i4.trans_mg S.ext, fun g hg hgn => ?_, fun g hg => ?_,
      fun h hh => ?_⟩
    · obtain ⟨c, f⟩ := i5 g (by omega) hgn
      have hne : s.contentOf g ≠ fm.node := by rw [c, hnode]; exact hcne g hgn k (by omega) (by omega)
      obtain ⟨c', f''⟩ := S.other g (by omega) hne (by rw [c]; have := hclt g hgn; omega)
      exact ⟨c'.trans c, by rw [f'', f]⟩
    · by_cases hgk : g = k
      · subst hgk
        refine ⟨fm, f', hfm, S.form, ?_, S.runs⟩
        rcases S.grow with h | h
        · exact .inl h
        · exact .inr (le_trans i3 h)
      · obtain ⟨fm₀, f₀, h1, h2, h3, h4⟩ := i6 g (by omega)
        have hgn : g < r.faces.length := by omega
        have hf₀ : f₀.node = s.contentOf g := formOfNode_node h2
        have hfm₀ : fm₀.node = r.contentOf g := formOfNode_node h1
        have hne : s.contentOf g ≠ fm.node := by
          rw [← hf₀, hnode]
          rcases h3 with h | h
          · rw [h, hfm₀]; exact hcne g hgn k (by omega) hgk
          · have := hclt k (by omega); omega
        have hlt : s.contentOf g < s.exprs.length := by
          rw [← hf₀]; exact (i2 f₀ (List.mem_of_find?_eq_some h2)).1
        obtain ⟨c', f''⟩ := S.other g hgk hne hlt
        exact ⟨fm₀, f₀, h1, by rw [f'']; exact h2, h3, h4.mono S.ext⟩
    · rcases S.forms h hh with h' | h'
      · exact i7 h h'
      · exact .inr (le_trans i3 h')

end Fold

end WBVisitKeys

end SymPlGH.Paper.Section14Record
