module

public import SymPlGH.Paper.Section14RecordPlusRunsRotItemsChain

/-!
# Rotations of a content past items, with a property of the records (Lemma 14.39(d))

The rotations of a tracked face past its first items (`Record.rotItems_links`) are rotations of a content in its face
(`Record.RotContent`), each moving the target items of the content round. So a property of records that every
rotation of a content keeps holds along the row, and the target items at the end are those at the start, in another
order (`Record.rotItemFace_linkQ`, `Record.rotItems_linksQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Link

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation of a tracked face past its first item keeps the runs of the diagram and every property that the
rotations of a content keep**, the target items moved round. -/
theorem Record.rotItemFace_linkQ (Q : Record → Prop)
    (hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V)
    {pr R s : Record} {fi fiP : ℕ} {a : RItem} {A : List RItem} {ta : List Item}
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hT : s.WellTyped K)
    (hcov : Record.Covered Cat K s)
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hF : pr.Found fiP) (hfiP : fiP < pr.faces.length)
    (hR : (pr.rotItemFace ops fiP (s.itemOf a)).Extends R) (hp : s.program = R.program) (he : s.exprs = R.exprs)
    (hc : Record.faceContent s fi = pr.contentOf fiP) (hnode : a.node < pr.program.length)
    (htr : Record.FaceTrack K s fi (a :: A) ta) (hfc : FaceCover Cat K s) (hQs : Q s) :
    ∃ ta' : List Item,
      Record.RunLink Cat K s { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } ∧
      FaceCover Cat K { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } ∧
      Record.FaceTrack K { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } fi
        (A ++ [a]) ta' ∧
      (pr.rotItemFace ops fiP (s.itemOf a)).contentOf fiP = pr.exprs.length + 4 ∧
      Q { s with faces := s.faces.set fi (s.rotTrackFace fi A a (pr.exprs.length + 4)) } ∧ ta'.Perm ta := by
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
  refine ⟨T₂ ++ T₁, Record.RunLink.rot hrot, ?_, ⟨hfiV, by rw [hgetW, hrV], hlegsV, ?_, ?_⟩, hcon, hQ hrot rfl hQs,
    by rw [hta]; exact List.perm_append_comm⟩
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

section Items

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotations of a tracked face past its first items keep the runs of the diagram and every property that the
rotations of a content keep**, the target items at the end those at the start in another order. -/
theorem Record.rotItems_linksQ (Q : Record → Prop)
    (hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V)
    {R : Record} {fi fiP : ℕ} (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program) :
    ∀ (A : List RItem) {pr s : Record} {B : List RItem} {ta : List Item},
    (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found fiP → fiP < pr.faces.length →
    (Record.rotItems ops fiP (A.map s.itemOf) pr).Extends R → s.program = R.program → s.exprs = R.exprs →
    s.WellTyped K → Record.Covered Cat K s →
    Record.faceContent s fi = pr.contentOf fiP → (∀ a ∈ A, a.node < pr.program.length) →
    Record.FaceTrack K s fi (A ++ B) ta → FaceCover Cat K s → Q s →
    ∃ (rs : List Record) (ta' : List Item), List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      FaceCover Cat K (rs.getLastD s) ∧ Record.FaceTrack K (rs.getLastD s) fi (B ++ A) ta' ∧
      Record.faceContent (rs.getLastD s) fi = (Record.rotItems ops fiP (A.map s.itemOf) pr).contentOf fiP ∧
      (rs.getLastD s).program = s.program ∧ (rs.getLastD s).exprs = s.exprs ∧
      (rs.getLastD s).vertexTrees = s.vertexTrees ∧ (rs.getLastD s).stretches = s.stretches ∧
      (rs.getLastD s).faces.length = s.faces.length ∧
      (∀ f, f ≠ fi → (rs.getLastD s).faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)) ∧
      Q (rs.getLastD s) ∧ ta'.Perm ta ∧
      ∀ f, ((rs.getLastD s).faces.getD f ([], [], 0)).1 = (s.faces.getD f ([], [], 0)).1
  | [], pr, s, B, ta, _, _, _, _, _, _, _, _, hc, _, htr, hfc, hQs => by
    refine ⟨[], ta, List.IsChain.singleton s, hfc, by simpa using htr, hc, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, hQs, List.Perm.refl _, fun _ => rfl⟩
  | a :: A, pr, s, B, ta, hpn, hF, hfiP, hR, hp, he, hT, hcov, hc, hnodes, htr, hfc, hQs => by
    have hR' : (pr.rotItemFace ops fiP (s.itemOf a)).Extends R :=
      (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops fiP (A.map s.itemOf)
        (Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hpn fiP (s.itemOf a)).nodes).ext.trans_mg hR
    have htr₀ : Record.FaceTrack K s fi (a :: (A ++ B)) ta := by simpa using htr
    obtain ⟨ta₁, hlink, hfc₁, htr₁, hcon, hQ₁, hperm₁⟩ := Record.rotItemFace_linkQ ops Q hQ (hp ▸ hWL) (hp ▸ hOW)
      hT hcov hpn hF hfiP hR' hp he hc (hnodes a (List.mem_cons_self ..)) htr₀ hfc hQs
    set V : Record := { s with faces := s.faces.set fi (s.rotTrackFace fi (A ++ B) a (pr.exprs.length + 4)) }
      with hV
    have S := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hpn fiP (s.itemOf a)
    have KK := Record.FaceKeep.rotItemFace (Cat := Cat) (K := K) ops hpn hfiP (s.itemOf a)
    have hle := S.ext.programLength_le
    obtain ⟨rs, ta', hch, hfc', htr', hcon', hp', he', hvt', hst', hlen', hoth', hQ', hperm', hd'⟩ :=
      Record.rotItems_linksQ Q hQ (R := R) (fi := fi) (fiP := fiP) hWL hOW A
        (pr := pr.rotItemFace ops fiP (s.itemOf a))
        (s := V) (B := B ++ [a]) S.nodes (KK.found hF) (by rw [S.faces]; exact hfiP) hR hp he hT hcov
        (by rw [hcon]; unfold Record.faceContent; show ((s.faces.set fi _).getD fi ([], [], 0)).2.2 = _
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self htr.fi_lt]; rfl)
        (fun x hx => lt_of_lt_of_le (hnodes x (List.mem_cons_of_mem _ hx)) hle) (by simpa using htr₁) hfc₁ hQ₁
    have hV' : (V :: rs).getLastD s = rs.getLastD V := by cases rs <;> rfl
    refine ⟨V :: rs, ta', .cons_cons hlink hch, by rw [hV']; exact hfc', by rw [hV']; simpa using htr',
      by rw [hV', hcon']; rfl, by rw [hV', hp'], by rw [hV', he'], by rw [hV', hvt'], by rw [hV', hst'],
      by rw [hV', hlen']; show (s.faces.set fi _).length = _; rw [List.length_set], fun f hf => ?_,
      by rw [hV']; exact hQ', hperm'.trans hperm₁, fun f => ?_⟩
    swap
    · rw [hV', hd' f]
      show ((s.faces.set fi _).getD f _).1 = _
      by_cases hf : f = fi
      · subst hf; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self htr.fi_lt]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]
    rw [hV', hoth' f hf]
    show (s.faces.set fi _).getD f ([], [], 0) = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]

end Items

end SymPlGH.Paper.Section14Record
