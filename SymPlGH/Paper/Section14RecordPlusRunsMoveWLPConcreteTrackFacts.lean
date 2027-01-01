module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeFaces
public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt

/-!
# The facts of the row along the move for one term at an unshaded doubled leaf (Lemma 14.11, proof of Lemma 14.23)

Along the records of the move for one term (`Section14RecordPlusRunsMoveWLPConcreteTrack`), from the record `r`
before it with the invariant of the expansion and the cover of the faces: the growth of the program and the
expressions to those of the record `r'` after it (`Record.stageHead_links`), the aligned bigon
(`Record.wlpTrackAlign_link`), the rotated face beyond (`Record.wlpTrackPre_link`), the emitted vector
(`Record.wlpTrackEmit_link`) and its last rotation (`Record.wlpTrackRun_link`) keep the runs of the diagram, and the
record with the emitted vector has the facts of the row (`Record.wlpTrackRun_wrapFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ}
  {dT : Bool → ℕ → ℕ}

/-- The record after the move for one term extends the record before it. -/
theorem WLPStepCtx.extends {Kt' : OpenKit} {bk : Bool → ℕ → Prop} {Gen' : NVal → Prop}
    {ops' : KitFormOps K Kt' letters bk Gen'} {r r' : Record} {d : ℕ} {lk : LeafEmission}
    (H : WLPStepCtx K Kt letters ops' lk r d r') : r.Extends r' := by
  rcases hR : wlpStep ops' lk r d with _ | R
  · have := H.step; rw [hR] at this; exact absurd this (by simp)
  · have h := H.step
    rw [hR, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨-, -, -, -, -, -, -, ⟨more, hm⟩, ⟨new, hn⟩, -⟩ := wlpStep_parts hR
    exact ⟨⟨more, hm⟩, ⟨new, hn⟩⟩

/-- The faces of a record cleared at a leaf are not empty. -/
theorem LeafFaces.faces_ne {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    r.faces ≠ [] := fun h => by have := hF.bigon_lt; rw [h] at this; simp at this

/-- **The stored form of the bigon is a stored form of `r`**, with its node and its map below the expressions. -/
theorem Record.bigonForm_mem {Kt' : OpenKit} {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hFS : r.FormsSound K Kt')
    (hF : LeafFaces r d U) :
    r.bigonForm d ∈ r.forms ∧ (r.bigonForm d).map < r.exprs.length ∧ (r.bigonForm d).node < r.exprs.length := by
  obtain ⟨hsnd, hface⟩ := (formsSound_iff K Kt' r).mp hFS
  obtain ⟨g, hg, hgn⟩ := hface _ hF.bigon.1
  have hfind : r.forms.find? (fun h => decide (h.node = (r.faceWith d).2.2)) ≠ none := by
    intro h
    have := List.find?_eq_none.mp h g hg
    simp [hgn] at this
  obtain ⟨fm, hfm⟩ := Option.ne_none_iff_exists'.mp hfind
  have hb : r.bigonForm d = fm := by unfold Record.bigonForm; rw [hfm]; rfl
  have hmem : fm ∈ r.forms := List.mem_of_find?_eq_some hfm
  obtain ⟨hn, hm, -⟩ := hsnd fm hmem
  rw [hb]; exact ⟨hmem, hm, hn⟩

/-- **The map of the aligned form of the bigon lies below the expressions of the alignment.** -/
theorem Record.leafAligned_map_lt {Kt' : OpenKit} {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)}
    (hFS : r.FormsSound K Kt') (hF : LeafFaces r d U) :
    (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length := by
  obtain ⟨-, hm, -⟩ := Record.bigonForm_mem hFS hF
  unfold Record.leafAligned
  cases h : (r.bigonPre d).map r.wlpItemPair with
  | nil => exact hm
  | cons y l =>
    show (wlpRotStep ops r (r.bigonForm d) (y :: l)).2.map < (wlpRotStep ops r (r.bigonForm d) (y :: l)).1.exprs.length
    show r.exprs.length + 3 < (Record.pushExprs _ _).exprs.length
    rw [Record.pushExprs_exprs]
    simp [rotateNodes]

/-- **The bigon of the record with the rotated face beyond** reads the aligned reading with the aligned content. -/
theorem Record.wlpTrackPre_bigon {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d ∧
    Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node := by
  have hne := hF.bigon_ne_beyond
  obtain ⟨-, -, -, -, a5, -⟩ := Record.wlpTrackAlign_fields ops r F d
  have hpre : (r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0) =
      (r.wlpTrackAlign ops d F).faces.getD (r.wlpBigonIdx d) ([], [], 0) := by
    unfold Record.wlpTrackPre; split
    · rfl
    · exact Record.rotWrap_getD_ne _ _ _ hne
  unfold Record.faceContent
  rw [hpre]
  unfold Record.wlpTrackAlign
  by_cases hp : r.bigonPre d = []
  · simp only [hp, ite_true]
    have hal : r.wlpAlignedReading d = r.wlpBigonReading d := by
      unfold Record.wlpAlignedReading; simp [hp]
    have hnode : (r.leafAligned ops d).2.node = (r.faceWith d).2.2 := by
      unfold Record.leafAligned; rw [hp, List.map_nil]; exact Record.bigonForm_node r d
    refine ⟨?_, ?_⟩
    · rw [hal]; unfold Record.wlpBigonReading; rfl
    · rw [hnode]; show (r.faces.getD (r.wlpBigonIdx d) ([], [], 0)).2.2 = _; rw [hF.bigon_eq]
  · simp only [hp, ite_false]
    rw [Record.rotWrap_getD_self _ _ (by show _ < r.faces.length; exact hF.bigon_lt), faceReading_single]
    exact ⟨rfl, rfl⟩

/-- **The record with the emitted vector before its last rotation has its nodes expanded**, as the record after the
move. -/
theorem Record.wlpTrackEmit_expOK {r r' : Record} {d : ℕ} {letters' : List ℕ} (hWL : Cat.WordsListed r'.program)
    (hOW : Cat.OldWords r'.program) (hS' : StageInv K letters' r') (hcov' : Record.Covered Cat K r') :
    Record.ExpOK Cat K (r.wlpTrackEmit ops cT dT d r') := by
  obtain ⟨b1, b2, -, -, -⟩ := Record.wlpTrackPre_fields ops cT dT r r' d
  have hp : (r.wlpTrackEmit ops cT dT d r').program = r'.program := b1
  have he : (r.wlpTrackEmit ops cT dT d r').exprs = r'.exprs := b2
  refine ⟨hp ▸ hWL, hp ▸ hOW, wellTyped_congr_wlp hp he hS'.typed, ?_⟩
  unfold Record.Covered; rw [hp, he]; exact hcov'

end SymPlGH.Paper.Section14Record
