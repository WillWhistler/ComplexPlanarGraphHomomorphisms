module

public import SymPlGH.Paper.Section14RecordMoveM2InvContentCup
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupMatch
public import SymPlGH.Paper.Section14RecordMoveM2RotAgree
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordMoveM2DenotesWord
public import SymPlGH.Paper.Section14RecordNormRecRun

/-!
# The strings of the contents after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

Item by item the legs of a reading carry the letters of the strings of its items (`items_letters`), for a record that
describes a state: its trees match trees of the state whose legs carry the letters of their contour words
(`trees_letters_of`). So the string of a content is the string of the legs of its reading.

After the contraction every face not holding `ra` reads the legs it read before and keeps its content; the face of
`ra` reads the renamed legs `yf` of the moved interval and the strip legs `ys` reversed at the letter `m2Pos`, and its
content gains the string `U` of the pieces and its dual there (`m2Core_cupTgt`). The old contents are read through a
view of their faces (the reading, rotated for a rotated content). Since `yf` carries the letters of `U`
and `ys` reversed those of its dual (`M2Run.y_letters`), the contents after the move read the strings of their
readings (`m2_contentWord_of_legs`), and so do their dimensions (`contentLetters_of_contentWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The contents from the legs of the readings -/

section Abstract

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The dimensions of the letters of the contents** follow from their strings. -/
theorem contentLetters_of_contentWord {r : Record}
    (h : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord) :
    ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map (fun a => K.A.dim a.1) =
      (Record.faceReading f).flatMap fun it => (r.itemWord it).map fun a => K.A.dim a.1 := by
  intro f hf
  rw [h f hf, List.map_flatMap]

/-- **The strings of the contents after the contraction**, from the letters of the items before and after the move,
the legs of the readings (kept at every face not holding `ra`; at the face of `ra` the legs `yf` and `ys` reversed
inserted after the first `m2Pos` legs) and the letters of `yf` and `ys` reversed (the string `U` of the nodes of the
pieces and its dual). -/
theorem m2_contentWord_of_legs (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    (view : List ℕ × List (List RItem) × ℕ → List RItem)
    (hVw : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (view f).flatMap r.itemWord) (ltr : ℕ → Letter)
    (nm nm' : Naming) (yf ys : List ℕ)
    (hold : ∀ f ∈ r.faces, ∀ it ∈ view f, (it.legs r.program nm).map ltr = r.itemWord it)
    (hnew : ∀ f ∈ r.faces, ∀ it ∈ Record.faceReading (r.m2Face d f),
      (it.legs r'.program nm').map ltr = r'.itemWord it)
    (hlegs : ∀ f ∈ r.faces, r.m2Ra d ∉ f.1 →
      readingLegs r'.program nm' (Record.faceReading (r.m2Face d f)) = readingLegs r.program nm (view f))
    (hcup : ∀ f ∈ r.faces, r.m2Ra d ∈ f.1 → ∃ P S, readingLegs r.program nm (view f) = P ++ S ∧
      readingLegs r'.program nm' (Record.faceReading (r.m2Face d f)) = P ++ (yf ++ ys.reverse) ++ S ∧
      P.length = r.m2Pos d)
    (hY : (yf ++ ys.reverse).map ltr = (r.m2Pn d).flatMap r'.program.word ++
      WordNode.dualWord ((r.m2Pn d).flatMap r'.program.word)) :
    ∀ f ∈ r'.faces, (nodeValue K r' f.2.2).tgt = (Record.faceReading f).flatMap r'.itemWord := by
  intro f' hf'
  rw [m2Core_faces_eq h] at hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
  have eo := flatMap_letters (w := r.itemWord) (hold f hf)
  have en := flatMap_letters (w := r'.itemWord) (hnew f hf)
  have hc : f.2.2 < r.exprs.length := by
    obtain ⟨its, hl⟩ := hI.contentLegs _ hf
    exact lt_of_exprLegs_some hl
  have hw := hVw f hf
  rw [en]
  by_cases hra : r.m2Ra d ∈ f.1
  · obtain ⟨P, S, hP, hP', hlen⟩ := hcup f hf hra
    have hcf := m2CupFace_eq hI hf hra
    have hfirst : (r.m2Face d f).2.2 = cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length := by
      simp [Record.m2Face, hra, hcf]
    have hT : (nodeValue K r (r.m2CupFace d).2.2).tgt = P.map ltr ++ S.map ltr := by
      rw [hcf, hw, eo, hP, List.map_append]
    have hpos : r.m2Pos d ≤ (nodeValue K r (r.m2CupFace d).2.2).tgt.length := by
      rw [hT, List.length_append, List.length_map, hlen]; omega
    have hlen' : (P.map ltr).length = r.m2Pos d := by rw [List.length_map, hlen]
    rw [hfirst, m2Core_cupTgt hK hI h ⟨f, hf, hra⟩ hpos, hT, List.take_left' hlen', List.drop_left' hlen', hP',
      ← hY]
    simp only [List.map_append, List.append_assoc]
  · have hfirst : (r.m2Face d f).2.2 = f.2.2 := by simp [Record.m2Face, hra]
    rw [hfirst, m2Core_tgt_old hK hI h hc, hw, eo, hlegs f hf hra]

end Abstract

/-! ## The letters of the trees of a record that describes a state -/

section Letters

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The legs of the trees of a record read the letters of a state** whose trees of the vertices and fringes match
the trees of the record, whose legs carry the letters of the contour words of the trees, and whose readout leaves
read the strings of their nodes. -/
theorem trees_letters_of {r : Record} {nm : Naming} {st : OState Dt} (hu : UInv Kt letters decs PM st)
    (e : Dt ≃ Fin r.graph.count) (hS : ∀ y, st.C.shore y = r.graph.shore.getD (e y) false)
    (hV : ∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees)
    (hFr : ∀ y, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes y)
        ((r.stretches.lookup (e y).val).getD []))
    (hkeyed : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count)
    (hlet : ∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr a.1 = a.2)
    (hro : ∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
      (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map st.ltr = r.program.word o.2.2.1) :
    ∀ t ∈ r.rtrees, t.Letters st.ltr r.program nm := by
  have key : ∀ (sd : Bool) (T : CTree) (t : RTree), t ∈ r.rtrees → T.WF (Kt.strand sd) letters →
      CTree.Matches Kt sd T (t.toCTree r.program nm) → (sd, t.toCTree r.program nm) ∈ r.strandTrees nm →
      t.Letters st.ltr r.program nm := by
    intro sd T t ht hwf hm hst
    have hlen := (hm.2.lenOK (CTree.WF_clean _ letters T hwf))
    refine RTree.letters_of_ctree st.ltr (Kt.strand sd) _ _ t hlen ?_ (hro t ht)
    exact map_of_zip st.ltr (hlet _ hst) (CTree.legs_length_of_lenOK _ hlen)
  intro t ht
  rcases List.mem_append.mp ht with ht' | ht'
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨vs, hperm, hvs⟩ := hV
    obtain ⟨v, hv, hroot, hm⟩ := forall₂_mem_right_norm hvs w hw
    refine key _ v.tree w.2 ht (hu.tree_ok v (hperm.mem_iff.mp hv)).1 hm ?_
    refine List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, ?_⟩)
    rw [← hroot, ← hS v.root]
  · obtain ⟨s, hs', ht''⟩ := List.mem_flatMap.mp ht'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht''
    have hF := hFr (e.symm ⟨s.1, hkeyed.2 s hs'⟩)
    simp only [Equiv.apply_symm_apply] at hF
    rw [lookup_of_mem_nodup_norm hkeyed.1 hs', Option.getD_some] at hF
    obtain ⟨f, hf, hfg, hm⟩ := forall₂_mem_right_norm hF g hg
    refine key g.1 f.2 g.2 ht (hfg ▸ (hu.fringe_ok _ f hf).2.1) (hfg ▸ hm) ?_
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs', List.mem_map.mpr ⟨g, hg, rfl⟩⟩)

/-- **The legs of the items of a record that describes a state read the strings of the items.** -/
theorem Denotes.allItems_letters {r : Record} {nm : Naming} {st : OState Dt} (hD : Denotes Kt K r nm st)
    (hu : UInv Kt letters decs PM st) (hI : RunInv K r) :
    ∀ it ∈ r.allItems, (it.legs r.program nm).map st.ltr = r.itemWord it := by
  obtain ⟨e, -, -, hS, -, -, hV, hFr, -⟩ := hD.darts
  have hT := trees_letters_of hu e hS hV hFr hI.stretchesKeyed hD.letters hD.readoutWords
  exact fun it hit => items_letters st.ltr hI.keysNodup hT it (hI.itemsOfTrees it hit)

theorem mem_allItems_of_reading {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it : RItem}
    (hit : it ∈ Record.faceReading f) : it ∈ r.allItems :=
  List.mem_flatMap.mpr ⟨f, hf, by simpa [Record.faceReading] using hit⟩

end Letters

/-! ## The letters of the moved interval -/

section Moved

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The word of the interval of the contraction on the normal form of the lift** is the string of the pieces of
the moved interval of the record. -/
theorem M2Run.intervalWord_pieces (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) =
      piecesWord r.program (intervalPieces (r.m2Interval (r.m2z d))) := by
  obtain ⟨u, hu', hxu, he⟩ := m2PZ_liftAt hu R.pieces R.spot R.move R.away R.black
  have hF : ((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀ =
      st.fringes (st.S.right R.x₀) ++ [(st.C.shore R.x₀, u.tree)] ++ st.fringes (st.S.left R.x₀) := by
    unfold OState.m2Fz
    rw [he]
    rfl
  obtain ⟨v, hv, hxv, -, -, hM⟩ := R.treeAt_spec hu R.x₀
  have hvu := uinv_vert_unique hu hv hu' hxv hxu
  subst hvu
  have hroot := (R.z_record hu hv hxv).1
  rw [hroot, R.hx] at hM
  have hok := hu.tree_ok v hv
  rw [hroot] at hok
  rw [hF, m2_intervalWord_pieces hD hu hI R v.tree hM hok.1 hok.2.1]

/-- **The letters of the renamed legs and of the strip legs reversed** are the string of the nodes of the pieces and
its dual, for the contraction with its cups of a record that agrees with the old one. -/
theorem M2Run.y_letters (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r') :
    (R.yf ++ R.ys.reverse).map st.ltr = (r₁.m2Pn d).flatMap r'.program.word ++
      WordNode.dualWord ((r₁.m2Pn d).flatMap r'.program.word) := by
  have hW := R.intervalWord_pieces hD hu hI
  have hU := m2Pn_word hI₁ h
  rw [M2RotAgree.m2Fz hA] at hU
  obtain ⟨more, hm⟩ := hA.program
  have hpw : piecesWord r₁.program (intervalPieces (r.m2Fz d)) = piecesWord r.program (intervalPieces (r.m2Fz d)) := by
    unfold piecesWord
    refine List.flatMap_congr fun x hx => ?_
    simp only [pieceWord, crossWord, hm, WordProgram.word_append _ _ (m2Pieces_below (d := d) hI.toCore x hx)]
  rw [hpw] at hU
  have hf : R.yf.map st.ltr = intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) := R.fresh.letters_f
  have hs : R.ys.map st.ltr = (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).map flipLetter :=
    R.fresh.letters_s
  rw [hW] at hf hs
  rw [hU, List.map_append, List.map_reverse, hf, hs, dualWord_eq_map_flip]
  rfl

end Moved

end SymPlGH.Paper.Section14Record
