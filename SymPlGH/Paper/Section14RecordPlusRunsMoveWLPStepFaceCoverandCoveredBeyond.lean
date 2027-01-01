module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredDead
public import SymPlGH.Paper.Section14RecordMoveWLPInvReading

/-!
# The move for one term at an unshaded doubled leaf keeps the cover of the faces, from the record with the emitted
vector (Lemma 14.11, proof of Lemma 14.23)

The record after the move (`wlpStep`, with the empty leaf tree left out by `wlpDead`) has the faces of the record
with the emitted vector (`Record.wlpTrackRun`) other than the bigon and the face beyond, with their readings, contents
and keys (`Record.wlpMerge_other_face`, `Record.wlpMerge_other_keys`, `Record.wlpMerge_sideAgree`). The content of the
face beyond ends in the last rotation when the new items or the items after `U` are there, else in the closing along
`U` when there is `U` (`wlpContent_end`); then it reads the ports of its target by identity leaves. Otherwise it is
the juxtaposition of the emitted vector, without letters at its target, with the old content rotated, read by the
same reading as in the record with the emitted vector. So the move keeps the cover of the faces
(`Record.wlpStep_faceCover_of_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section Ends

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- A rotation by a nonempty list of items ends in a rotated node. -/
theorem wlpRotStep_end (s : Record) (fm : BVForm) {l : List (ℕ × Bool)} (hl : l ≠ []) :
    ∃ k, (wlpRotStep ops s fm l).1.exprs[(wlpRotStep ops s fm l).2.node]? = some (.rotate fm.node k) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x l =>
    refine ⟨(itemsString s.program (x :: l)).length, ?_⟩
    show (({ s with program := (wlpDualNode s.program (x :: l)).2 } : Record).pushExprs
      (rotateNodes ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm
        (wlpDualNode s.program (x :: l)).1 (itemsString s.program (x :: l)).length)).exprs[s.exprs.length + 4]? = _
    rw [Record.pushExprs_exprs, List.getElem?_append_right (by simp)]
    simp [rotateNodes]

/-- The closing along `U` ends in a closed node. -/
theorem wlpCloseStep_end (s : Record) (fm : BVForm) (pos k p : ℕ) (inv : Bool) :
    ∃ a n q, (wlpCloseStep s fm pos (some (k, p, inv))).1.exprs[(wlpCloseStep s fm pos (some (k, p, inv))).2.node]? =
      some (.close a n q) := by
  cases inv <;> simp [wlpCloseStep, Record.pushExprs_exprs]

/-- A juxtaposition ends in the juxtaposition of the two nodes. -/
theorem wlpJuxtStep_end (s : Record) (f₁ f₂ : BVForm) :
    (wlpJuxtStep ops s f₁ f₂).1.exprs[(wlpJuxtStep ops s f₁ f₂).2.node]? = some (.juxt f₁.node f₂.node) := by
  simp [wlpJuxtStep, Record.pushExprs_exprs, juxtNodes]

/-- **How the content of the face beyond ends**: in the last rotation when the new items or the items after `U` are
there; else in the closing along `U` when there is `U`; else in the juxtaposition of the emitted vector with the old
content rotated. -/
theorem wlpContent_end (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) (new : List RItem) :
    (new ++ r.wlpSuf d U ≠ [] → ∃ a k, (wlpContent ops lk r d U new).1.exprs[(wlpContent ops lk r d U new).2.node]? =
      some (.rotate a k)) ∧
    (new ++ r.wlpSuf d U = [] → U ≠ none → ∃ a k p,
      (wlpContent ops lk r d U new).1.exprs[(wlpContent ops lk r d U new).2.node]? = some (.close a k p)) ∧
    (new ++ r.wlpSuf d U = [] → U = none →
      (wlpContent ops lk r d U new).1.exprs[(wlpContent ops lk r d U new).2.node]? = some (.juxt
        ((lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩).node
        (wlpRotStep ops { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
          ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
            ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩)
          ((r.wlpPre d).map r.wlpItemPair)).2.node)) := by
  unfold wlpContent
  dsimp only
  refine ⟨fun h => ?_, fun h hU => ?_, fun h hU => ?_⟩
  · obtain ⟨k, hk⟩ := wlpRotStep_end ops _ _ (l := (new ++ r.wlpSuf d U).map r.wlpItemPair) (by simpa using h)
    exact ⟨_, k, hk⟩
  · rw [h, List.map_nil]
    rcases U with _ | ⟨k, p, inv⟩
    · exact absurd rfl hU
    · exact wlpCloseStep_end _ _ _ k p inv
  · rw [h, List.map_nil]
    subst hU
    exact wlpJuxtStep_end ops _ _ _

end Ends

/-- The nodes of a juxtaposition with its items lie below it. -/
theorem juxt_children_lt {K : RecordKit} {s : Record} {i a b : ℕ} (he : s.exprs[i]? = some (.juxt a b))
    (hl : ∃ u, s.exprLegs K i = some u) : a < i ∧ b < i := by
  obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨u, hu⟩ := hl
  rw [exprLegs_eq K s i hi, hei] at hu
  simp only [ENode.legs] at hu
  constructor
  · by_contra h; rw [if_neg h] at hu; simp at hu
  · by_contra h; rw [if_neg h] at hu; simp at hu

/-- The stored form found for a node has that node. -/
theorem find_form_node_getD (forms : List BVForm) (ρ : ℕ) :
    ((forms.find? fun h => decide (h.node = ρ)).getD ⟨ρ, none, none, 0⟩).node = ρ := by
  cases hf : forms.find? (fun h => decide (h.node = ρ)) with
  | none => rfl
  | some fm =>
    have := List.find?_some hf
    simpa using this

section Step

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {cT : ℕ → ℕ}
  {dT : Bool → ℕ → ℕ}

/-- **The move for one term at an unshaded doubled leaf keeps the cover of the faces, from the record with the emitted
vector** (proof of Lemma 14.23). -/
theorem Record.wlpStep_faceCover_of_run {r R : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hSh : LeafShape r d) (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th))
    (hS' : StageInv K letters (wlpDead r d R)) (hl : Cat.WordsListed (wlpDead r d R).program)
    (hold : Cat.OldWords (wlpDead r d R).program) (hcov : (wlpDead r d R).Covered Cat K)
    (hRun : FaceCover Cat K (r.wlpTrackRun ops cT dT d R)) : FaceCover Cat K (wlpDead r d R) := by
  have hF : LeafFaces r d U := leafU_eq hs ▸ hSh.faces
  obtain ⟨p1, p2, -, -, p5, -, -, -, p9, p10⟩ := Record.wlpTrackRun_fields ops cT dT (F := R) hF
  have hDp : (wlpDead r d R).program = (r.wlpTrackRun ops cT dT d R).program := p1.symm
  have hDe : (wlpDead r d R).exprs = (r.wlpTrackRun ops cT dT d R).exprs := p2.symm
  have eI : Record.itemLen Cat (wlpDead r d R) = Record.itemLen Cat (r.wlpTrackRun ops cT dT d R) := by
    funext q; unfold Record.itemLen; rw [hDp]
  refine faceCover_of_others hRun hDp hDe (r.wlpMergeIdx d) (fun f hf hne => ?_)
    (fun f hf hne x hx => ?_) (fun _ => ?_)
  · obtain ⟨hφ, -, -, hrd, hfc⟩ := Record.wlpMerge_other_face (F := R) hS hR hs hF f hf hne
    refine ⟨r.wlpFaceMap d f, by rw [p5]; exact hφ, ?_, hfc⟩
    unfold Record.readingSlots
    rw [eI]
    exact congrArg (fun l => List.flatMap _ l) hrd
  · have hk := Record.wlpMerge_other_keys hS hR hs hF hSh f hf hne x hx
    exact (Record.wlpMerge_sideAgree hS hR hs hF hSh rfl x.1 hk).wlpDead hR hSh
  -- the face beyond
  obtain ⟨hm, hface⟩ := Record.wlpMerge_beyond_face (lk := leafEmission ops cT dT) hS hR hs hF
  have hRx : R.exprs = (wlpContent ops (leafEmission ops cT dT) r d U (r.leafNew (leafEmission ops cT dT) d)).1.exprs := by
    unfold wlpStep at hR
    simp only [hs, Option.some.injEq] at hR
    subst hR
    rfl
  have hcD : Record.faceContent (wlpDead r d R) (r.wlpMergeIdx d) =
      (wlpContent ops (leafEmission ops cT dT) r d U (r.leafNew (leafEmission ops cT dT) d)).2.node := by
    unfold Record.faceContent
    show (R.faces.getD (r.wlpMergeIdx d) ([], [], 0)).2.2 = _
    rw [hface]
  obtain ⟨E1, E2, E3⟩ := wlpContent_end ops (leafEmission ops cT dT) r d U (r.leafNew (leafEmission ops cT dT) d)
  have hDx : (wlpDead r d R).exprs = (wlpContent ops (leafEmission ops cT dT) r d U
      (r.leafNew (leafEmission ops cT dT) d)).1.exprs := hRx
  by_cases hL : r.leafNew (leafEmission ops cT dT) d ++ r.wlpSuf d U = []
  · rcases hU : U with _ | ⟨k, p, inv⟩
    · -- the juxtaposition
      have hj := E3 hL hU
      have hβ : r.wlpBeyondIdx d < (r.wlpTrackRun ops cT dT d R).faces.length := by rw [p5]; exact hF.beyond_lt
      have hβc : Record.faceContent (r.wlpTrackRun ops cT dT d R) (r.wlpBeyondIdx d) =
          (wlpRotStep ops
            { r with program := r.program ++ (leafEmission ops cT dT).prog r d,
                     exprs := r.exprs ++ (leafEmission ops cT dT).exprs r d }
            ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
              ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩)
            ((r.wlpPre d).map r.wlpItemPair)).2.node := by
        rw [p10]
        unfold Record.wlpRunBeyondNode
        split
        · rename_i hp
          rw [hp, List.map_nil]
          exact (find_form_node_getD _ _).symm
        · rfl
      have hjD : (wlpDead r d R).exprs[Record.faceContent (wlpDead r d R) (r.wlpMergeIdx d)]? =
          some (.juxt ((leafEmission ops cT dT).forms r d |>.getLastD
            ⟨(r.exprs ++ (leafEmission ops cT dT).exprs r d).length - 1, none, none, 0⟩).node
            (Record.faceContent (r.wlpTrackRun ops cT dT d R) (r.wlpBeyondIdx d))) := by
        rw [hcD, hDx, hβc]; exact hj
      have hlt := juxt_children_lt (K := K) hjD (by
        obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hjD
        obtain ⟨src, tgt, h, -⟩ := hS'.typed _ hi
        exact ⟨_, h⟩)
      have hsplit := beyond_split (lk := leafEmission ops cT dT) hS hF
      obtain ⟨hN, hSf⟩ := List.append_eq_nil_iff.mp hL
      have hrdD : Record.faceReading ((wlpDead r d R).faces.getD (r.wlpMergeIdx d) ([], [], 0)) = r.wlpPre d := by
        show Record.faceReading (R.faces.getD (r.wlpMergeIdx d) ([], [], 0)) = _
        rw [hface]
        show (r.leafEntries (leafEmission ops cT dT) d U (r.faceWith (r.graph.leafKi d))).reverse.flatten = _
        rw [hsplit.2, hN, hSf]; simp
      have hrdR : Record.faceReading ((r.wlpTrackRun ops cT dT d R).faces.getD (r.wlpBeyondIdx d) ([], [], 0)) =
          r.wlpPre d := by
        rw [p9]
        have hb : r.wlpBeyondReading d = r.wlpPre d := by
          unfold Record.wlpBeyondReading
          rw [hF.beyond_eq, hsplit.1, hSf, hU]; simp [leafFar]
        unfold Record.wlpRunBeyondReading
        split
        · exact hb
        · unfold Record.wlpPreReading; rw [hb]; simp
      have hsl : Record.readingSlots Cat (wlpDead r d R) (r.wlpMergeIdx d) =
          Record.readingSlots Cat (r.wlpTrackRun ops cT dT d R) (r.wlpBeyondIdx d) := by
        unfold Record.readingSlots; rw [eI, hrdD, hrdR]
      exact faceCoverAt_of_juxtEmpty hS' hl hold hcov hDp hDe hm (hRun _ hβ) hjD hlt hsl
        (fun x _ => (Record.wlpMerge_sideAgree hS hR hs hF hSh rfl x.1 (by rw [hU]; simp [leafUKey])).wlpDead hR hSh)
    · -- the closing along `U`
      obtain ⟨a, n, q, hq⟩ := E2 hL (by rw [hU]; simp)
      exact faceCoverAt_of_endNode hS' hl hold hcov hm (.inr ⟨a, n, q, by rw [hcD, hDx]; exact hq⟩)
  · -- the last rotation
    obtain ⟨a, k, hk⟩ := E1 hL
    exact faceCoverAt_of_endNode hS' hl hold hcov hm (.inl ⟨a, k, by rw [hcD, hDx]; exact hk⟩)

end Step

end SymPlGH.Paper.Section14Record
