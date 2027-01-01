module

public import SymPlGH.Paper.Section14RecordPlusRunsRotStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentCover

/-!
# Rotations of a content past items, on the runs (Lemma 14.39(d): a rotation)

A pipeline that rotates the content of a face past items, one at a time (`Record.rotItemFace`, `Record.rotItems`),
writes for each item a node `rotate c k`, `k` the letters of the item (`Record.rotItemFace_node`). Following it on a
record `s` with the program and the expressions of a record `R` that extends the pipeline, whose face `fi` holds the
content of the face of the pipeline and reads the items rotated past, first, the face is tracked
(`Record.FaceTrack`: its reading, the target items of its content and their letters, its distinct keys and sides),
and each rotation is a content rotated in its face, the read item moved to the end (`Record.rotItemFace_link`). So
the rotations past the items are a row of operations that keep the runs of the diagram (`Record.rotItems_links`),
and the faces stay covered.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A face tracked through the steps of its content**: the face `fi` reads `A`, its content has the target items
`ta`, which read the letters of `A`, and the items of `A` have distinct keys and sides. -/
structure Record.FaceTrack (K : RecordKit) (s : Record) (fi : ℕ) (A : List RItem) (ta : List Item) : Prop where
  fi_lt : fi < s.faces.length
  reading : Record.faceReading (s.faces.getD fi ([], [], 0)) = A
  legs : s.exprLegs K (Record.faceContent s fi) = some ([], ta)
  words : itemsWord s.program ta = A.flatMap s.itemWord
  keyed : (A.map RItem.vacPair).Nodup

/-! ## The nodes of a rotation past an item -/

section Spec

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.rotFace_node {pr : Record} {fi : ℕ} (hF : pr.Found fi) (hfi : fi < pr.faces.length) (p k : ℕ) :
    (pr.rotFace ops fi p k).contentOf fi = pr.exprs.length + 4 ∧
      (pr.rotFace ops fi p k).exprs[pr.exprs.length + 4]? = some (.rotate (pr.contentOf fi) k) := by
  unfold Record.Found at hF
  unfold Record.rotFace
  cases hfm : pr.formOfNode (pr.contentOf fi) with
  | none => rw [hfm] at hF; cases hF
  | some fm =>
    have hnode := Record.find?_node_eq hfm
    simp only
    refine ⟨?_, ?_⟩
    · show ((pr.pushExprs (rotateNodes ops pr fm p k)).setContent fi (pr.exprs.length + 4)).contentOf fi = _
      rw [Record.setContent_contentOf, if_pos ⟨rfl, by rw [pushExprs_faces]; exact hfi⟩]
    · show (pr.pushExprs (rotateNodes ops pr fm p k)).exprs[pr.exprs.length + 4]? = _
      rw [pushExprs_getElem? pr _ 4 (.rotate fm.node k) rfl, hnode]

/-- **The node of a rotation past the item of the node `p`**: `rotate c k`, `k` the letters of the string of `p`. -/
theorem Record.rotItemFace_node {pr : Record} {fi : ℕ} (hF : pr.Found fi) (hfi : fi < pr.faces.length)
    (p : ℕ) (b : Bool) :
    (pr.rotItemFace ops fi (.node p b)).contentOf fi = pr.exprs.length + 4 ∧
      (pr.rotItemFace ops fi (.node p b)).exprs[pr.exprs.length + 4]? =
        some (.rotate (pr.contentOf fi) (pr.program.word p).length) := by
  cases b
  · exact Record.rotFace_node ops (pr := pr.pushWord (.dual p)) hF hfi _ _
  · exact Record.rotFace_node ops hF hfi _ _

end Spec


/-! ## One rotation, on the runs -/

section Link

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The face of `s` at `fi` after the rotation past its first item `a`: one entry, the rest of the reading then `a`,
and the content of the face of the pipeline after the rotation. -/
def Record.rotTrackFace (s : Record) (fi : ℕ) (A : List RItem) (a : RItem) (c : ℕ) :
    List ℕ × List (List RItem) × ℕ :=
  ((s.faces.getD fi ([], [], 0)).1, [A ++ [a]], c)

theorem itemWord_length_rs (s : Record) (a : RItem) : (s.itemWord a).length = (s.program.word a.node).length := by
  unfold Record.itemWord
  rcases a.side with _ | _ | _ <;> simp [crossWord] <;> split <;> simp [dualWord_length]

theorem itemOf_node (s : Record) (a : RItem) : ∃ b, s.itemOf a = .node a.node b := by
  unfold Record.itemOf
  rcases a.side with _ | _ | _ <;> exact ⟨_, rfl⟩

/-- **A rotation of a tracked face past its first item keeps the runs of the diagram**, the faces staying covered and
the face tracked, with the item read last. -/
theorem Record.rotItemFace_link {pr R s : Record} {fi fiP : ℕ} {a : RItem} {A : List RItem} {ta : List Item}
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hT : s.WellTyped K)
    (hcov : Record.Covered Cat K s)
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hF : pr.Found fiP) (hfiP : fiP < pr.faces.length)
    (hR : (pr.rotItemFace ops fiP (s.itemOf a)).Extends R) (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hc : Record.faceContent s fi = pr.contentOf fiP) (hnode : a.node < pr.program.length)
    (htr : Record.FaceTrack K s fi (a :: A) ta) (hfc : FaceCover Cat K s) :
    ∃ ta' : List Item,
      Record.RunLink Cat K s { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } ∧
      FaceCover Cat K { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } ∧
      Record.FaceTrack K { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } fi
        (A ++ [a]) ta' ∧
      (pr.rotItemFace ops fiP (s.itemOf a)).contentOf fiP = pr.exprs.length + 4 := by
  set V : Record := { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } with hV
  obtain ⟨b, hb⟩ := itemOf_node s a
  obtain ⟨hcon, hex⟩ := Record.rotItemFace_node ops hF hfiP a.node b
  rw [← hb] at hcon hex
  have hext : pr.Extends R := (Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hpn fiP (s.itemOf a)).ext.trans_mg hR
  have hexR := hR.getElem?_mg hex
  rw [← he, ← hc] at hexR
  have hlt : Record.faceContent s fi < pr.exprs.length + 4 := by
    rw [hc]; have := Record.found_lt hpn hF; omega
  have hword : (s.program.word a.node) = pr.program.word a.node := by
    obtain ⟨more, hm⟩ := hext.program
    rw [hp, hm]; exact word_prefix _ _ _ hnode
  have hn : (pr.program.word a.node).length = ([a].flatMap s.itemWord).length := by
    simp [itemWord_length_rs, hword]
  have hrs : Record.faceReading (s.faces.getD fi ([], [], 0)) = [a] ++ A := htr.reading
  have hrV : Record.faceReading (s.rotTrackFace fi A a (pr.exprs.length + 4)) = A ++ [a] := by
    simp [Record.rotTrackFace, Record.faceReading]
  have hperm : ((s.rotTrackFace fi A a (pr.exprs.length + 4)).2.1.flatten).Perm
      ((s.faces.getD fi ([], [], 0)).2.1.flatten) := by
    have h1 : ((s.rotTrackFace fi A a (pr.exprs.length + 4)).2.1.flatten) = A ++ [a] := by
      simp [Record.rotTrackFace]
    rw [h1]
    have h2 : (s.faces.getD fi ([], [], 0)).2.1.reverse.flatten = [a] ++ A := hrs
    refine List.perm_append_comm.trans ?_
    rw [← h2]
    exact (List.reverse_perm _).flatten
  obtain ⟨T₁, T₂, hta, hlc', hw₁, hw₂, hrot⟩ := Record.rotContent_step (s := s) (V := V) (fi := fi)
    (fV := s.rotTrackFace fi A a (pr.exprs.length + 4)) (A₁ := [a]) (A₂ := A) hWL hOW hT hcov rfl rfl rfl rfl rfl
    htr.fi_lt rfl hrs hrV hperm hexR hlt htr.legs hn htr.words htr.keyed (hfc _ htr.fi_lt)
  have hgetW : V.faces.getD fi ([], [], 0) = s.rotTrackFace fi A a (pr.exprs.length + 4) := by
    show (s.faces.set fi _).getD fi ([], [], 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self htr.fi_lt]; rfl
  have hfcW : Record.faceContent V fi = pr.exprs.length + 4 := by
    unfold Record.faceContent; rw [hgetW]; rfl
  have hlegsV : V.exprLegs K (Record.faceContent V fi) = some ([], T₂ ++ T₁) := by
    rw [hfcW]; exact hlc'
  have hfiV : fi < V.faces.length := by
    show fi < (s.faces.set fi _).length
    rw [List.length_set]; exact htr.fi_lt
  refine ⟨T₂ ++ T₁, Record.RunLink.rot hrot, ?_, ⟨hfiV, by rw [hgetW, hrV], hlegsV, ?_, ?_⟩, hcon⟩
  · refine hrot.face_cover hfc (fun f hf => ?_) (fun t ht => ?_)
    · have e : Record.faceContent V f = Record.faceContent s f := by
        unfold Record.faceContent
        show ((s.faces.set fi _).getD f ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]
      rw [e]; rfl
    · rw [hlegsV] at ht
      cases ht
      show Cat.ports s.program (T₂ ++ T₁) = _
      rw [ports_append]
  · show itemsWord s.program (T₂ ++ T₁) = (A ++ [a]).flatMap s.itemWord
    rw [show itemsWord s.program (T₂ ++ T₁) = itemsWord s.program T₂ ++ itemsWord s.program T₁ by
      simp [itemsWord], hw₁, hw₂, List.flatMap_append]
  · have hp' : ((a :: A).map RItem.vacPair).Perm ((A ++ [a]).map RItem.vacPair) := by
      rw [List.map_append, List.map_cons, List.map_cons, List.map_nil]
      exact List.perm_append_comm (l₁ := [a.vacPair])
    exact htr.keyed.perm hp'

end Link


/-! ## Rotations past a list of items -/

section Items

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotations of a tracked face past its first items keep the runs of the diagram**: a row of rotations from
`s` to a record `s'` that differs from `s` only at the face `fi`, which holds the content of the pipeline after the
rotations and reads the items rotated past last, the faces staying covered. -/
theorem Record.rotItems_links {R : Record} {fi fiP : ℕ} (hWL : Cat.WordsListed R.program)
    (hOW : Cat.OldWords R.program) :
    ∀ (A : List RItem) {pr s : Record} {B : List RItem} {ta : List Item},
    (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found fiP → fiP < pr.faces.length →
    (Record.rotItems ops fiP (A.map s.itemOf) pr).Extends R → s.program = R.program → s.exprs = R.exprs →
    s.WellTyped K → Record.Covered Cat K s →
    Record.faceContent s fi = pr.contentOf fiP → (∀ a ∈ A, a.node < pr.program.length) →
    Record.FaceTrack K s fi (A ++ B) ta → FaceCover Cat K s →
    ∃ (rs : List Record) (ta' : List Item), List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      FaceCover Cat K (rs.getLastD s) ∧ Record.FaceTrack K (rs.getLastD s) fi (B ++ A) ta' ∧
      Record.faceContent (rs.getLastD s) fi = (Record.rotItems ops fiP (A.map s.itemOf) pr).contentOf fiP ∧
      (rs.getLastD s).program = s.program ∧ (rs.getLastD s).exprs = s.exprs ∧
      (rs.getLastD s).vertexTrees = s.vertexTrees ∧ (rs.getLastD s).stretches = s.stretches ∧
      (rs.getLastD s).faces.length = s.faces.length ∧
      ∀ f, f ≠ fi → (rs.getLastD s).faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)
  | [], pr, s, B, ta, _, _, _, _, _, _, _, _, hc, _, htr, hfc => by
    refine ⟨[], ta, List.IsChain.singleton s, hfc, by simpa using htr, hc, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  | a :: A, pr, s, B, ta, hpn, hF, hfiP, hR, hp, he, hT, hcov, hc, hnodes, htr, hfc => by
    have hR' : (pr.rotItemFace ops fiP (s.itemOf a)).Extends R :=
      (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops fiP (A.map s.itemOf)
        (Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hpn fiP (s.itemOf a)).nodes).ext.trans_mg hR
    have htr₀ : Record.FaceTrack K s fi (a :: (A ++ B)) ta := by simpa using htr
    obtain ⟨ta₁, hlink, hfc₁, htr₁, hcon⟩ := Record.rotItemFace_link ops (hp ▸ hWL) (hp ▸ hOW) hT hcov hpn hF hfiP
      hR' hp he hc (hnodes a (List.mem_cons_self ..)) htr₀ hfc
    set V : Record := { s with faces := s.faces.set fi (s.rotTrackFace fi (A ++ B) a (pr.exprs.length + 4)) }
      with hV
    have S := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hpn fiP (s.itemOf a)
    have KK := Record.FaceKeep.rotItemFace (Cat := Cat) (K := K) ops hpn hfiP (s.itemOf a)
    have hle := S.ext.programLength_le
    obtain ⟨rs, ta', hch, hfc', htr', hcon', hp', he', hvt', hst', hlen', hoth'⟩ :=
      Record.rotItems_links (R := R) (fi := fi) (fiP := fiP) hWL hOW A (pr := pr.rotItemFace ops fiP (s.itemOf a))
        (s := V) (B := B ++ [a]) S.nodes (KK.found hF) (by rw [S.faces]; exact hfiP) hR hp he hT hcov
        (by rw [hcon]; unfold Record.faceContent; show ((s.faces.set fi _).getD fi ([], [], 0)).2.2 = _
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self htr.fi_lt]; rfl)
        (fun x hx => lt_of_lt_of_le (hnodes x (List.mem_cons_of_mem _ hx)) hle) (by simpa using htr₁) hfc₁
    have hV' : (V :: rs).getLastD s = rs.getLastD V := by cases rs <;> rfl
    refine ⟨V :: rs, ta', .cons_cons hlink hch, by rw [hV']; exact hfc', by rw [hV']; simpa using htr',
      by rw [hV', hcon']; rfl, by rw [hV', hp'], by rw [hV', he'], by rw [hV', hvt'], by rw [hV', hst'],
      by rw [hV', hlen']; show (s.faces.set fi _).length = _; rw [List.length_set], fun f hf => ?_⟩
    rw [hV', hoth' f hf]
    show (s.faces.set fi _).getD f ([], [], 0) = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]

end Items

end SymPlGH.Paper.Section14Record
