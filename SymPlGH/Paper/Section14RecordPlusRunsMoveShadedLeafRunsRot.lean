module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRot
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeline
public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipelineChain

/-!
# The runs of the shaded doubled leaf: the two rotations of the face `W` (Lemma
14.39(d))

The pipeline of the shaded doubled leaf first rotates the content of the face `W` past the items read after `L d`
and then past the items `A` of the stretch on the edge of `L d` (`Record.slRf₂`). Read on the scratch record of the
move (`Record.slScratch`), each rotation is a rotation of the content of the face `W` (`slRotItems_scratch`). So on
a record `s` with the program and the expressions of the move whose face `W` holds the content of `W` and is tracked
(`Record.FaceTrack`), reading first the items rotated past, the two rotations are a row of operations that keep the
runs of the diagram (`Record.slRot_links`): the face then holds the content of the pipeline after the rotations and
reads the rest of its items before the items rotated past; the other faces, the trees and the program stay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- A rotation by one item writes five expressions, the last but one the rotated node. -/
theorem slRotItem_exprs_length (x : ℕ × Bool) (rf : Record × BVForm) :
    (slRotItem ops x rf).1.exprs.length = rf.1.exprs.length + 5 := by
  unfold slRotItem
  dsimp only
  rw [pushExprs_eq_with]
  simp [rotateNodes]

/-- **The rotations by a list of items extend the record.** -/
theorem slRotItems_extends : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    rf.1.Extends (slRotItems ops xs rf).1
  | [], rf => Record.Extends.refl' _
  | x :: xs, rf => by
    have h₁ : rf.1.Extends (slRotItem ops x rf).1 := by
      unfold slRotItem slNearNode
      dsimp only
      rw [pushExprs_eq_with]
      refine ⟨?_, ⟨_, rfl⟩⟩
      split
      · exact ⟨[], by simp⟩
      · exact ⟨[.dual x.1], rfl⟩
    exact h₁.trans' (slRotItems_extends xs _)

/-- **The rotations by a list of items keep the scratch facts**: the carried node is new to the stored forms, the
stored forms are of earlier nodes, and the carried node is an expression. -/
theorem slRotItems_scratchOK {forms₀ : List BVForm} : ∀ (xs : List (ℕ × Bool)) (rf : Record × BVForm),
    (∀ g ∈ forms₀, g.node ≠ rf.2.node) → (∀ g ∈ forms₀, g.node < rf.1.exprs.length) →
    rf.2.node < rf.1.exprs.length →
    (∀ g ∈ forms₀, g.node ≠ (slRotItems ops xs rf).2.node) ∧
      (∀ g ∈ forms₀, g.node < (slRotItems ops xs rf).1.exprs.length) ∧
      (slRotItems ops xs rf).2.node < (slRotItems ops xs rf).1.exprs.length
  | [], _, hn, hlt, hnode => ⟨hn, hlt, hnode⟩
  | x :: xs, rf, _, hlt, _ => by
    have e₁ := slRotItem_node ops x rf
    have e₂ := slRotItem_exprs_length ops x rf
    exact slRotItems_scratchOK xs (slRotItem ops x rf)
      (fun g hg => by rw [e₁]; have := hlt g hg; omega)
      (fun g hg => by rw [e₂]; have := hlt g hg; omega) (by rw [e₁, e₂]; omega)

/-- The scratch record of a node with its form, with the scratch facts: its forms are of earlier nodes, the content of
its first face is found. -/
theorem slScratch_found {F : List (List ℕ × List (List RItem) × ℕ)} (hF : 0 < F.length) {forms₀ : List BVForm}
    {rf : Record × BVForm} (hn : ∀ g ∈ forms₀, g.node ≠ rf.2.node) (hlt : ∀ g ∈ forms₀, g.node < rf.1.exprs.length)
    (hnode : rf.2.node < rf.1.exprs.length) :
    (∀ h ∈ (Record.slScratch F 0 forms₀ rf).forms, h.node < (Record.slScratch F 0 forms₀ rf).exprs.length) ∧
      (Record.slScratch F 0 forms₀ rf).Found 0 ∧ 0 < (Record.slScratch F 0 forms₀ rf).faces.length ∧
      (Record.slScratch F 0 forms₀ rf).contentOf 0 = rf.2.node := by
  refine ⟨fun h hh => ?_, ?_, by rw [slScratch_faces_length]; exact hF, slScratch_contentOf hF⟩
  · rcases List.mem_append.mp hh with hh | hh
    · exact hlt h hh
    · rw [List.mem_singleton.mp hh]; exact hnode
  · unfold Record.Found
    rw [slScratch_formOf hF hn]; rfl

variable {r : Record} {d : ℕ}

/-- **The two rotations of the face `W` keep the runs of the diagram**, and every property of records that the
rotations of a content keep. -/
theorem Record.slRot_links (Q : Record → Prop)
    (hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V)
    (hn₀ : ∀ g ∈ r.slForms₀ d, g.node ≠ (r.slRf₀ d).2.node)
    (hlt₀ : ∀ g ∈ r.slForms₀ d, g.node < (r.slRf₀ d).1.exprs.length)
    (hnode₀ : (r.slRf₀ d).2.node < (r.slRf₀ d).1.exprs.length)
    {R s : Record} (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hR : (r.slRf₂ ops d).1.Extends R) (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hT : s.WellTyped K) (hcov : Record.Covered Cat K s) {fi : ℕ}
    (hc : Record.faceContent s fi = (r.slRf₀ d).2.node) {Ys As Ms : List RItem}
    (hY : Ys.map s.itemOf = (r.slY₀ d).map fun it => Item.node (r.slItemFlag it).1 (r.slItemFlag it).2)
    (hA : As.map s.itemOf = (r.slA d).map fun it => Item.node (r.slItemFlag it).1 (r.slItemFlag it).2)
    (hnY : ∀ a ∈ Ys, a.node < (r.slProgram d).length) (hnA : ∀ a ∈ As, a.node < (r.slProgram d).length)
    {ta : List Item} (ht : Record.FaceTrack K s fi (Ys ++ (As ++ Ms)) ta) (hfc : FaceCover Cat K s) (hQs : Q s) :
    ∃ (rs : List Record) (ta' : List Item), List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      FaceCover Cat K (rs.getLastD s) ∧ Record.FaceTrack K (rs.getLastD s) fi ((Ms ++ Ys) ++ As) ta' ∧
      Record.faceContent (rs.getLastD s) fi = (r.slRf₂ ops d).2.node ∧
      (rs.getLastD s).program = s.program ∧ (rs.getLastD s).exprs = s.exprs ∧
      (rs.getLastD s).vertexTrees = s.vertexTrees ∧ (rs.getLastD s).stretches = s.stretches ∧
      (rs.getLastD s).faces.length = s.faces.length ∧
      (∀ f, f ≠ fi → (rs.getLastD s).faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)) ∧
      Q (rs.getLastD s) ∧ ta'.Perm ta ∧
      ∀ f, ((rs.getLastD s).faces.getD f ([], [], 0)).1 = (s.faces.getD f ([], [], 0)).1 := by
  set F := r.slScratchF d with hFdef
  have hF : 0 < F.length := by simp [hFdef, Record.slScratchF]
  set xY := (r.slY₀ d).map r.slItemFlag with hxY
  set xA := (r.slA d).map r.slItemFlag with hxA
  set rf₀ := r.slRf₀ d with hrf₀
  set rf₁ := slRotItems ops xY rf₀ with hrf₁
  have hrf₂ : r.slRf₂ ops d = slRotItems ops xA rf₁ := rfl
  have hmapY : Ys.map s.itemOf = xY.map fun x => Item.node x.1 x.2 := by rw [hY, hxY, List.map_map]; rfl
  have hmapA : As.map s.itemOf = xA.map fun x => Item.node x.1 x.2 := by rw [hA, hxA, List.map_map]; rfl
  obtain ⟨hpn₀, hF₀, hfl₀, hc₀⟩ := slScratch_found hF hn₀ hlt₀ hnode₀
  obtain ⟨hn₁, hlt₁, hnode₁⟩ := slRotItems_scratchOK ops xY rf₀ hn₀ hlt₀ hnode₀
  obtain ⟨hpn₁, hF₁, hfl₁, hc₁⟩ := slScratch_found hF hn₁ hlt₁ hnode₁
  have hsc₁ : Record.rotItems ops 0 (Ys.map s.itemOf) (Record.slScratch F 0 (r.slForms₀ d) rf₀) =
      Record.slScratch F 0 (r.slForms₀ d) rf₁ := by
    rw [hmapY, hrf₁, slRotItems_scratch ops hF xY rf₀ hn₀ hlt₀]
  have hext₁ : rf₁.1.Extends R := (slRotItems_extends ops xA rf₁).trans' hR
  have hR₁ : (Record.rotItems ops 0 (Ys.map s.itemOf) (Record.slScratch F 0 (r.slForms₀ d) rf₀)).Extends R := by
    rw [hsc₁]; exact ⟨hext₁.program, hext₁.exprs⟩
  have hpl₀ : (Record.slScratch F 0 (r.slForms₀ d) rf₀).program = r.slProgram d := rfl
  obtain ⟨rs₁, ta₁, hch₁, hfc₁, htr₁, hcon₁, hp₁, he₁, hv₁, hs₁, hl₁, ho₁, hQ₁, hpe₁, hd₁⟩ :=
    Record.rotItems_linksQ (Cat := Cat) (K := K) ops Q hQ (R := R) (fi := fi) (fiP := 0) hWL hOW Ys
      (pr := Record.slScratch F 0 (r.slForms₀ d) rf₀) (s := s) (B := As ++ Ms) hpn₀ hF₀ hfl₀ hR₁ hp he hT hcov
      (by rw [hc, hc₀]) (fun a ha => by rw [hpl₀]; exact hnY a ha) ht hfc hQs
  rw [hsc₁, hc₁] at hcon₁
  set s₁ := rs₁.getLastD s with hs₁def
  have hsc₂ : Record.rotItems ops 0 (As.map s₁.itemOf) (Record.slScratch F 0 (r.slForms₀ d) rf₁) =
      Record.slScratch F 0 (r.slForms₀ d) (r.slRf₂ ops d) := by
    rw [Record.itemOf_congr_trees hv₁ hs₁, hmapA, hrf₂, slRotItems_scratch ops hF xA rf₁ hn₁ hlt₁]
  have hR₂ : (Record.rotItems ops 0 (As.map s₁.itemOf) (Record.slScratch F 0 (r.slForms₀ d) rf₁)).Extends R := by
    rw [hsc₂]; exact ⟨hR.program, hR.exprs⟩
  have hT₁ : s₁.WellTyped K := wellTyped_congr_wlp hp₁ he₁ hT
  have hcov₁ : Record.Covered Cat K s₁ := by unfold Record.Covered; rw [hp₁, he₁]; exact hcov
  have hpl₁ : (r.slProgram d).length ≤ (Record.slScratch F 0 (r.slForms₀ d) rf₁).program.length :=
    (slRotItems_extends ops xY rf₀).programLength_le
  obtain ⟨rs₂, ta₂, hch₂, hfc₂, htr₂, hcon₂, hp₂, he₂, hv₂, hs₂, hl₂, ho₂, hQ₂, hpe₂, hd₂⟩ :=
    Record.rotItems_linksQ (Cat := Cat) (K := K) ops Q hQ (R := R) (fi := fi) (fiP := 0) hWL hOW As
      (pr := Record.slScratch F 0 (r.slForms₀ d) rf₁) (s := s₁) (B := Ms ++ Ys) hpn₁ hF₁ hfl₁ hR₂
      (hp₁.trans hp) (he₁.trans he) hT₁ hcov₁ (by rw [hcon₁, hc₁])
      (fun a ha => lt_of_lt_of_le (hnA a ha) hpl₁) (by simpa using htr₁) hfc₁ hQ₁
  rw [hsc₂, slScratch_contentOf hF] at hcon₂
  obtain ⟨hchain, hlast⟩ := links_append hch₁ hch₂
  refine ⟨rs₁ ++ rs₂, ta₂, hchain, by rw [hlast]; exact hfc₂, by rw [hlast]; exact htr₂, by rw [hlast]; exact hcon₂,
    by rw [hlast, hp₂, hp₁], by rw [hlast, he₂, he₁], by rw [hlast, hv₂, hv₁], by rw [hlast, hs₂, hs₁],
    by rw [hlast, hl₂, hl₁], fun f hf => by rw [hlast, ho₂ f hf, ho₁ f hf], by rw [hlast]; exact hQ₂,
    hpe₂.trans hpe₁, fun f => by rw [hlast, hd₂ f, hd₁ f]⟩

end Rot

end SymPlGH.Paper.Section14Record
