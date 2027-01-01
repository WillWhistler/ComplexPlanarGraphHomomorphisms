module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesRot
public import SymPlGH.Paper.Section14RecordMoveM2RunMovedLegs
public import SymPlGH.Paper.Section14RecordMoveM2RunDeadContent
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop

/-!
# The white faces after the contraction without a closing (Lemma 14.8, proof of Lemma 14.23)

Without a closing, an inner white face of the state matched by a face of the record before the contraction has an
image after the move that is matched by the face of the record after the core of the contraction, in every state that
keeps the face data of the state after the contraction (`M2Run.white_match_nd`): the entries dart by dart
(`M2Run.next_entries_nd`), the list from some dart (`M2Run.white_ds`), the reading rotated, and the map, through the
contents of the rotated record on the views of the faces (`m2RotStage_faces_match`) and the cup of the move
(`m2_white_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The reading of a face list in a state that keeps the face data. -/
theorem FacesKept.reading_eq {E : Type} [Fintype E] [DecidableEq E] {s t : OState E} (hK : OState.FacesKept s t)
    (hS : t.S = s.S) (L : List E) : t.frame.dc.reading L = s.frame.dc.reading L := by
  have h := Deco.pieceReading_congr_fringeLegs s.deco t.deco (by
    show (⇑t.S.right : E → E) = ⇑s.S.right; rw [hS]) hK.seg hK.fringeLegs (.face L)
  exact h

/-- The legs read by blocks are the legs of the items. -/
theorem readingLegs_eq_blocks (ws : WordProgram) (nm : Naming) (A : List RItem) :
    (A.map (RItem.legs ws nm)).flatten = readingLegs ws nm A := by
  unfold readingLegs; rw [List.flatMap_def]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The legs of the reading of a face after the contraction without a closing: the legs of the view of a face
without `ra`, and at the face of `ra` the legs of the view cut at the cups with the moved legs and the strip legs
reversed inserted. -/
theorem M2Run.newLegs_nd (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂) (hnd : r₁.m2Dead d = false)
    {f₁ : List ℕ × List (List RItem) × ℕ} (hf₁ : f₁ ∈ r₁.faces) :
    (r₁.m2Ra d ∈ f₁.1 → ∃ P S, readingLegs r₁.program nm (r.m2View d f₁) = P ++ S ∧
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
        P ++ (R.yf ++ R.ys.reverse) ++ S ∧ P.length = r₁.m2Pos d) ∧
    (r₁.m2Ra d ∉ f₁.1 → readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
      readingLegs r₁.program nm (r.m2View d f₁)) := by
  refine ⟨fun hra => ?_, fun hra => ?_⟩
  · obtain ⟨A, B, hv, hl, Ls, hLs, hF⟩ := R.m2CupItems hu hD hI hK hA hI₁ h₂ hf₁ hnd hra
    refine ⟨readingLegs r₁.program nm A, readingLegs r₁.program nm B, by rw [hv, readingLegs_app_fuse], ?_, hl⟩
    rw [readingLegs_of_blocks _ _ hF, hLs]
    simp only [List.flatten_append]
    rw [readingLegs_eq_blocks, readingLegs_eq_blocks, readingLegs_eq_blocks, R.moved_legs hu hI hA hI₁ h₂]
    have hys : (if intervalPieces (r₁.m2Fz d) = [] then ([] : List (List ℕ)) else [R.ys.reverse]).flatten =
        R.ys.reverse := by
      split_ifs with hps
      · rw [(M2Run.no_pieces hA hu hI.toCore R hps).1]; rfl
      · simp
    rw [hys]
    simp only [List.append_assoc]
  · obtain ⟨Ls, hLs, hF⟩ := R.m2FaceItems hu hD hI hK hA hI₁ h₂ hf₁ hra
    rw [readingLegs_of_blocks _ _ hF, hLs, readingLegs_eq_blocks]

/-- The fresh names have one length. -/
theorem M2Run.yf_length (R : M2Run Kt K letters decs PM r nm d st) : R.ys.length = R.yf.length := by
  have h1 := congrArg List.length R.fresh.letters_f
  have h2 := congrArg List.length R.fresh.letters_s
  simp only [List.length_map] at h1 h2
  rw [h1, h2]

/-- **The image of an inner white face after the contraction without a closing** is matched by the face of the record
after the core of the contraction, in every state that keeps the face data of the state after the contraction. -/
theorem M2Run.white_match_nd (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r₂)
    (hnd : r₁.m2Dead d = false) {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {t : OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hKt : OState.FacesKept R.next t)
    (hS : t.S = R.next.S) (hltr : t.ltr = st.ltr)
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1)
    (hcont : ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
      (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
        Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
      ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
          (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
        ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
          Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l)
    {w : WRec Dt} (hw : w ∈ st.whites)
    (hm : FaceMatch K r nm R.e st.frame.dc.entry st.ltr f₀ w.ds w.R (st.frame.dc.reading w.ds)) :
    FaceMatch K r₂ (r₁.m2Naming nm d R.yf R.ys) e₃ t.frame.dc.entry t.ltr (r₁.m2Face d f₁)
      (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).R
      (t.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds) := by
  -- the record `r` on the program of `r₁`
  obtain ⟨more, hmore⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hmore] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hmore]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hmore
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hYs := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).2
  have hps0 := fun hps => M2Run.no_pieces hArr hu hI.toCore R hps
  have hmov := R.moved_renamed hArr hu hI.toCore hIrr
  have hnd0 := m2Dead_false hA hnd
  have hnd' : (r.withProgram (r.program ++ more)).m2Tx d ≠ .equality .nil ∨
      intervalPieces ((r.withProgram (r.program ++ more)).m2Fz d) = [] := hnd0
  -- the old match
  obtain ⟨-, j, t₀, hds, hrd, hval⟩ := hm
  have hcw := hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)
  have hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false := fun x hx =>
    hcw.2 x (by rw [hds, List.mem_rotate, mem_dartsOf]; exact hx)
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  obtain ⟨j', hj'⟩ := R.white_ds e₃ he₃ ⟨j, hds⟩ hcw.1 hlt
  have hu' := (R.next_spec hu laws).1
  have hw' : m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w ∈ R.next.whites := by
    show _ ∈ (((st.liftAt R.c).m2Norm R.x₀).m2Next Kt R.x₀ R.move₁ R.yf R.ys).strip.whites
    rw [m2_whites_strip]; exact List.mem_map_of_mem hw
  have hcw' := hu'.records.whiteCycle _ (List.mem_map_of_mem hw')
  rw [hj'] at hcw'
  have hL := IsCycleList.of_rotate_old hcw'.1
  -- the entries, on the record after the core
  have hnf : ((r.withProgram (r.program ++ more)).m2Nf d).2.1.1 = r₂.program := by
    rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  have hnm : (r.withProgram (r.program ++ more)).m2Naming nm d R.yf R.ys = r₁.m2Naming nm d R.yf R.ys :=
    (hB.m2Naming_of_program hp d nm R.yf R.ys).symm
  have hFE : (r.withProgram (r.program ++ more)).m2FaceE d f₀ = r₁.m2FaceE d f₁ :=
    (hB.m2FaceE_of_program hp d h₁ h₁').symm
  have hF1 : (r₁.m2Face d f₁).1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (rankBelow (r₁.graph.m2Keep (r₁.m2z d))) = _
    rw [hA.m2z, hA.graph, h₁]
  have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁) := by
    show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
    rw [hA.m2z, hA.graph, h₁]
  have hent : List.Forall₂ (fun (ww : _ × _) (its : List RItem) => t.frame.dc.entry ww.1 ww.2 =
        (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) its).map Sum.inl)
      ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).zip
        ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate
          ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
            (rankBelow (r.graph.m2Keep (r.m2z d))))).length - 1)))
      ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁)) := by
    have h0 := (M2Run.withProgram hI.toCore more hK R).next_entries_nd hu hIrr hDrr laws hnd' hYs hYo hmov hps0
      e₃ he₃ hKt hS hf₀ hwhite hL
    rw [← hnf, ← hnm, ← hFE]
    exact h0
  -- the reading, the same in `t` and in the state after the move
  have hread := FacesKept.reading_eq hKt hS
  obtain ⟨t', ht'⟩ := reading_rotate_of_entries t.frame.dc r₂.program (r₁.m2Naming nm d R.yf R.ys) hent j'
  have hfr : (((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (r₁.m2FaceE d f₁))).reverse.flatten =
      Record.faceReading (r₁.m2Face d f₁) := by
    unfold Record.faceReading; rw [hF2]
  rw [hfr] at ht'
  refine ⟨?_, j', t', by rw [hF1]; exact hj', by rw [hj']; exact ht', ?_⟩
  · rw [hF1, hF2]; exact hent
  -- the map
  obtain ⟨t₁, hrot₁, hR₁⟩ := hcont w.R t₀ hval
  have hrd₁ : st.frame.dc.reading w.ds = ((readingLegs r₁.program nm (r.m2View d f₁)).map Sum.inl).rotate t₁ := by
    rw [hrd, ← List.map_rotate, ← List.map_rotate, hrot₁]
  have hrd' : R.next.frame.dc.reading (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds =
      ((readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁))).map
        Sum.inl).rotate t' := by
    rw [← hread, hj']; exact ht'
  have hnd'' : (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁))).Nodup := by
    have h := uinv_reading_legs_nodup hu' (L := (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys w).ds)
      (List.mem_append_left _ (List.mem_map_of_mem hw'))
    rw [show R.next.deco.reading _ = R.next.frame.dc.reading _ from rfl, hrd', itemLegs_map_inl_rotate] at h
    exact List.nodup_rotate.mp h
  have hra : st.S.left⁻¹ (st.S.right R.x₀) ∈ w.ds ↔ r₁.m2Ra d ∈ f₁.1 := by
    rw [hds, List.mem_rotate, mem_dartsOf, R.ra_enum, hA.m2Ra, h₁]
  obtain ⟨hcup, hkeep⟩ := R.newLegs_nd hu hD hI hK hA hI₁ h₂ hnd hf₁
  have hY : nodesLetters r₂.program (r₁.m2Pn d) = R.yf.length := by
    rw [← R.core_ys_length hD hu hI hA hI₁ h₂, R.yf_length]
  have key := m2_white_content hu R.pieces R.spot hK hI₁ h₂ hf₁ R.black R.move₁ R.move R.away R.fresh hw hra hrd₁ hR₁
    hrd' hnd'' hcup hkeep hY
  intro l hl
  rw [hltr] at hl
  exact key l hl

end SymPlGH.Paper.Section14Record
