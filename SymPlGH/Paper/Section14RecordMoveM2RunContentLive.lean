module

public import SymPlGH.Paper.Section14RecordMoveM2InvContentWord
public import SymPlGH.Paper.Section14RecordMoveM2RunContentGroups
public import SymPlGH.Paper.Section14RecordMoveM2InvRotView
public import SymPlGH.Paper.Section14RecordMoveM2DenotesAll
public import SymPlGH.Paper.Section14RecordMoveM2RunItemsTrees

/-!
# The contents after the contraction with its cups (Lemma 14.8 on records, proof of Lemma 14.23)

The record after the contraction with its cups describes the cleaned state after the move up to its faces, so the
legs of the items of its trees, named by the naming after the move, carry the letters of the strings of the items
(`M2Run.core_items_letters`); the strip legs have as many legs as the pieces have letters (`M2Run.core_ys_length`).
The items of the view of a face of the rotated record are items of the record, and read the same strings on the
rotated record (`m2View_letters`). With the legs of the readings after the move this gives the content fields of the
record after the contraction with its cups (`M2Run.core_contentFields_of_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r₂ : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The legs of the items of the trees after the contraction with its cups read the strings of the items**, with
the letters of the state before the move. -/
theorem M2Run.core_items_letters (hD : Denotes Kt K r nm st) (hc : st.Clean) (hu : UInv Kt letters decs PM st)
    (hI : RunInv K r) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record}
    (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h : m2Core r₁ d = some r₂)
    (hkeys : (r₂.rtrees.flatMap RTree.keys).Nodup) :
    ∀ it ∈ r₂.rtrees.flatMap RTree.ritems,
      (it.legs r₂.program (r₁.m2Naming nm d R.yf R.ys)).map st.ltr = r₂.itemWord it := by
  obtain ⟨e', he', -, -, hS', -, -⟩ := R.clean_darts hA h
  have hV' := R.clean_verts hD hc hu hI hA hI₁ h e' he'
  have hu'' := (uinv_clean₃ laws (R.next_spec hu laws).1).1
  have hFr := R.clean_fringes hc hu hI laws hA hI₁ h e' he'
  have hlet := R.clean_letters hc hu hI laws hA hI₁ h e' he' hu'' hV' hS'
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  have hro := R.next_readoutWords hD hu hI hA hI₁ h
  rw [← hltr] at hro
  have hT := trees_letters_of hu'' e' hS' hV' hFr (m2Core_stretchesKeyed_d h) hlet hro
  intro it hit
  rw [← hltr]
  exact items_letters _ hkeys hT it hit

/-- **The strip legs have as many legs as the pieces have letters.** -/
theorem M2Run.core_ys_length (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r₂) : R.ys.length = nodesLetters r₂.program (r₁.m2Pn d) := by
  have h1 := congrArg List.length (R.y_letters hD hu hI hA hI₁ h)
  have h2 := congrArg List.length R.fresh.letters_f
  have h3 := congrArg List.length R.fresh.letters_s
  simp only [List.length_append, List.length_map, List.length_reverse, WordNode.dualWord,
    List.length_flatMap] at h1 h2 h3
  unfold nodesLetters
  omega

/-- The items of the view of a face of a record that agrees with the record are items of the record. -/
theorem m2View_mem_allItems {r₁ : Record} (hA : M2RotAgree r r₁) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r₁.faces) {it : RItem} (hit : it ∈ r.m2View d f) : it ∈ r.allItems := by
  have hfl : it ∈ f.2.1.flatten := by
    unfold Record.m2View at hit
    split_ifs at hit
    · rcases List.mem_append.mp hit with h | h
      · exact (List.reverse_perm _).flatten.subset ((List.take_sublist _ _).reverse.flatten.subset h) |>
          fun h' => by simpa using (List.take_sublist _ f.2.1).flatten.subset (by simpa using h)
      · simpa using (List.drop_sublist _ f.2.1).flatten.subset (by simpa using h)
    · unfold Record.faceReading at hit
      simpa using hit
  obtain ⟨f₀, hf₀, e⟩ : ∃ f₀ ∈ r.faces, (f₀.1, f₀.2.1) = (f.1, f.2.1) := by
    have hm : (f.1, f.2.1) ∈ r₁.faces.map (fun f => (f.1, f.2.1)) := List.mem_map_of_mem hf
    rw [hA.faces] at hm
    exact List.mem_map.mp hm
  have e2 : f₀.2.1 = f.2.1 := (Prod.mk.inj e).2
  exact List.mem_flatMap.mpr ⟨f₀, hf₀, by rw [e2]; exact hfl⟩

/-- **The items of the views of the rotated record read the strings of the items**, with the letters of the state. -/
theorem m2View_letters (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {r₁ : Record} (hA : M2RotAgree r r₁) :
    ∀ f ∈ r₁.faces, ∀ it ∈ r.m2View d f, (it.legs r₁.program nm).map st.ltr = r₁.itemWord it := by
  intro f hf it hit
  have ha := m2View_mem_allItems hA hf hit
  obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it ha)
  have hn := RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hti
  obtain ⟨more, hm⟩ := hA.program
  rw [itemWord_of_extends hA.rtrees hm hn, ← hD.allItems_letters hu hI it ha]
  simp only [RItem.legs, hm, WordProgram.word_append _ _ hn]

/-- **The content fields after the contraction with its cups**, from the legs of the readings after the move: at a
face not holding `ra` the legs of its view, in runs of the legs of the items of the view; at the face of `ra` the
legs of the view with `yf` and `ys` reversed inserted after `m2Pos` legs, in runs of the legs of the items of the
view, of the moved interval and of `ys` reversed (when the moved interval has a piece). -/
theorem M2Run.core_contentFields_of_legs
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hD : Denotes Kt K r nm st) (hc : st.Clean) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hFS : r.FormsSound K Kt) (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) (hI₁ : RunInvCore K (m2RotStage ops r d))
    (h : m2Core (m2RotStage ops r d) d = some r₂) (hC₂ : RunInvCore K r₂)
    (hface : ∃ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f.1)
    (hform : ∃ fm ∈ (m2RotStage ops r d).forms, fm.node = ((m2RotStage ops r d).m2CupFace d).2.2)
    (hcut : ∀ tgt, (m2RotStage ops r d).exprLegs K ((m2RotStage ops r d).m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems (m2RotStage ops r d).program ((m2RotStage ops r d).m2Pos d) tgt = some s)
    (hlegs : ∀ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∉ f.1 →
      readingLegs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f)) =
        readingLegs (m2RotStage ops r d).program nm (r.m2View d f))
    (hcup : ∀ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f.1 → ∃ P S,
      readingLegs (m2RotStage ops r d).program nm (r.m2View d f) = P ++ S ∧
      readingLegs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f)) = P ++ (R.yf ++ R.ys.reverse) ++ S ∧
      P.length = (m2RotStage ops r d).m2Pos d)
    (hco : ∀ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∉ f.1 → ∃ Ls : List (List (List ℕ)),
      Ls.flatten = (r.m2View d f).map (RItem.legs (m2RotStage ops r d).program nm) ∧
      List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
        (Record.faceReading ((m2RotStage ops r d).m2Face d f)) Ls)
    (hcc : ∀ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f.1 → ∃ A B, r.m2View d f = A ++ B ∧
      (readingLegs (m2RotStage ops r d).program nm A).length = (m2RotStage ops r d).m2Pos d ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs (m2RotStage ops r d).program nm) ++
          (intervalItems ((m2RotStage ops r d).m2Fz d)).map
            (RItem.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)) ++
          (if intervalPieces ((m2RotStage ops r d).m2Fz d) = [] then [] else [R.ys.reverse]) ++
          B.map (RItem.legs (m2RotStage ops r d).program nm) ∧
        List.Forall₂ (fun it L => it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading ((m2RotStage ops r d).m2Face d f)) Ls) :
    r₂.ContentItems K ∧
      (∀ f ∈ r₂.faces, (nodeValue K r₂ f.2.2).tgt.map (fun a => K.A.dim a.1) =
        (Record.faceReading f).flatMap fun it => (r₂.itemWord it).map fun a => K.A.dim a.1) ∧
      ∀ f ∈ r₂.faces, (nodeValue K r₂ f.2.2).tgt = (Record.faceReading f).flatMap r₂.itemWord := by
  have hA := m2RotStage_agree ops r d
  have hV := m2RotStage_view (d := d) ops hI hFS hK
  have hnew : ∀ f ∈ (m2RotStage ops r d).faces, ∀ it ∈ Record.faceReading ((m2RotStage ops r d).m2Face d f),
      (it.legs r₂.program ((m2RotStage ops r d).m2Naming nm d R.yf R.ys)).map st.ltr = r₂.itemWord it := by
    intro f hf it hit
    have hf' : (m2RotStage ops r d).m2Face d f ∈ r₂.faces := by
      rw [m2Core_faces_eq h]; exact List.mem_map_of_mem hf
    exact R.core_items_letters hD hc hu hI laws hA hI₁ h hC₂.keysNodup it
      (hC₂.itemsOfTrees it (mem_allItems_of_reading hf' hit))
  have hW := m2_contentWord_of_legs hK hI₁ h (r.m2View d) (fun f hf => (hV f hf).choose_spec.2.2) st.ltr nm
    ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) R.yf R.ys (m2View_letters hD hu hI hA) hnew hlegs hcup
    (R.y_letters hD hu hI hA hI₁ h)
  exact ⟨m2_contentItems_of_groups hK hI₁ h (r.m2View d)
      (fun f hf => ⟨(hV f hf).choose, (hV f hf).choose_spec.1, (hV f hf).choose_spec.2.1⟩) hface hform hcut
      hC₂.wordsNonempty nm ((m2RotStage ops r d).m2Naming nm d R.yf R.ys) R.ys
      (R.core_ys_length hD hu hI hA hI₁ h) hco hcc, contentLetters_of_contentWord hW, hW⟩

end SymPlGH.Paper.Section14Record
