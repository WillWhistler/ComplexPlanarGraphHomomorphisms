module

public import SymPlGH.Paper.Section14RecordMoveM2FacesItemsFace
public import SymPlGH.Paper.Section14RecordMoveM2FacesY
public import SymPlGH.Paper.Section14RecordMoveM2InvContentWord

/-!
# The readings of the faces after the contraction at the rotated record (Lemma 14.8)

For a record `r₁` agreeing with the record `r` before the move up to its contents and an extension of its program
(the rotated record `m2RotStage ops r d`), each item of a face after the core of the contraction reads a block of the
legs of the view of the face before it (`Record.m2View`):
* a face without `ra`: blocks of the legs of its view (`M2Run.m2FaceItems`);
* the face of `ra` without a closing: blocks of the legs of its view cut at the letter position of the cups, with the
  moved interval and the strip legs reversed at the cut (`M2Run.m2CupItems`);
* the face of `ra` with a closing: its view cut at the letter position of the cups before the old interval, which
  spells the string of the pieces and gives way to the moved interval (`M2Run.m2DeadItems`);
and the view of the face of `ra` is cut at that position between two items (`M2Run.m2CupCut`). The proofs read the
record `r` on the program of `r₁` (`Record.withProgram`), which carries the state of `r` and has the parts of the
contraction of `r₁`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

namespace M2RotAgree

variable {X Y : Record} (hB : M2RotAgree X Y) (hp : Y.program = X.program) (d : ℕ)
include hB hp

/-- The reading of a face after the contraction depends only on its darts and entries. -/
theorem faceReading_m2Face_of_program {f f₁ : List ℕ × List (List RItem) × ℕ} (h₁ : f₁.1 = f.1)
    (h₂ : f₁.2.1 = f.2.1) : Record.faceReading (Y.m2Face d f₁) = Record.faceReading (X.m2Face d f) := by
  rw [faceReading_m2Face_darts, faceReading_m2Face_darts, hB.graph, hB.m2z, h₁,
    hB.m2FaceE_of_program hp d h₁ h₂]

theorem m2CupFace_of_program : (Y.m2CupFace d).1 = (X.m2CupFace d).1 ∧ (Y.m2CupFace d).2.1 = (X.m2CupFace d).2.1 := by
  have key : ∀ Z : Record, ((Z.m2CupFace d).1, (Z.m2CupFace d).2.1) =
      ((Z.faces.map (fun f => (f.1, f.2.1))).find? fun g => decide (Z.m2Ra d ∈ g.1)).getD ([], []) := by
    intro Z
    unfold Record.m2CupFace
    rw [List.find?_map]
    simp only [Function.comp_def]
    cases Z.faces.find? (fun f => decide (Z.m2Ra d ∈ f.1)) <;> rfl
  have e := key Y
  rw [hB.faces, hB.m2Ra, ← key X] at e
  exact ⟨(Prod.ext_iff.mp e).1, (Prod.ext_iff.mp e).2⟩

theorem m2Pos_of_program : Y.m2Pos d = X.m2Pos d := by
  obtain ⟨h₁, h₂⟩ := hB.m2CupFace_of_program hp d
  have hE : Y.m2CupE d = X.m2CupE d := by
    funext i
    unfold Record.m2CupE
    rw [hB.m2St_of_program hp, hB.keyBound, hB.m2Tx, hB.m2Tx', hB.graph, hB.m2z, hB.m2Ra, hB.stretchItems,
      hB.m2Fz, hB.m2Wy_of_program hp, faceItems_congr h₁ h₂]
  unfold Record.m2Pos
  rw [hB.m2Nf_of_program hp, h₁, hE, hB.graph, hB.m2z, hB.m2Ra, hB.stretchItems]

end M2RotAgree

/-- The view of a face depends only on its darts and entries. -/
theorem m2View_congr (r : Record) (d : ℕ) {f f₁ : List ℕ × List (List RItem) × ℕ} (h₁ : f₁.1 = f.1)
    (h₂ : f₁.2.1 = f.2.1) : r.m2View d f₁ = r.m2View d f := by
  unfold Record.m2View Record.faceReading
  rw [h₁, h₂]

/-- **No closing**: the first neighbour is no leg ending nowhere, or the moved interval has no piece. -/
theorem m2Dead_false {r r₁ : Record} {d : ℕ} (hA : M2RotAgree r r₁) (h : r₁.m2Dead d = false) :
    r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = [] := by
  unfold Record.m2Dead Record.m2Pn at h
  rw [hA.m2Tx] at h
  by_cases htx : r.m2Tx d = .equality .nil
  · right
    rw [htx] at h
    simp only [RTree.isEmptyEquality, Bool.true_and, decide_eq_false_iff_not, not_not] at h
    have hl := congrArg List.length h
    rw [length_pieceNodes, List.length_nil] at hl
    rw [← hA.m2Fz]
    exact List.eq_nil_of_length_eq_zero hl
  · exact Or.inl htx

/-- **A closing**: the first neighbour is a leg ending nowhere and the moved interval has a piece. -/
theorem m2Dead_true {r r₁ : Record} {d : ℕ} (hA : M2RotAgree r r₁) (h : r₁.m2Dead d = true) :
    r.m2Tx d = .equality .nil ∧ intervalPieces (r.m2Fz d) ≠ [] := by
  unfold Record.m2Dead Record.m2Pn at h
  rw [hA.m2Tx] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, fun hp => h.2 (by rw [hA.m2Fz, hp]; rfl)⟩
  have h1 := h.1
  revert h1
  cases r.m2Tx d with
  | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
  | _ => simp [RTree.isEmptyEquality]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **Blocks of legs carried over to the agreeing record.** -/
theorem LegBlocks.to_exists {ws ws₁ : WordProgram} {N N₁ : Naming} {n n₁ : List RItem} {o o₁ : List (List ℕ)}
    (h : LegBlocks ws N n o) (hws : ws₁ = ws) (hN : N₁ = N) (hn : n₁ = n) (ho : o₁ = o) :
    ∃ Ls : List (List (List ℕ)), Ls.flatten = o₁ ∧ List.Forall₂ (fun it L => it.legs ws₁ N₁ = L.flatten) n₁ Ls := by
  subst hws hN hn ho; exact h

/-- **A face not holding `ra`, after the core of the contraction at the agreeing record, reads blocks of the legs of
its view.** -/
theorem M2Run.m2FaceItems (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r' : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r') {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (hra : r₁.m2Ra d ∉ f₁.1) :
    ∃ Ls : List (List (List ℕ)), Ls.flatten = (r.m2View d f₁).map (RItem.legs r₁.program nm) ∧
      List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
        (Record.faceReading (r₁.m2Face d f₁)) Ls := by
  obtain ⟨more, hm⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hm] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hm]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hm
  obtain ⟨f, hf, h₁, h₂'⟩ := hA.face_mem hf₁
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hps0 := fun hps => (M2Run.no_pieces hArr hu hI.toCore R hps).2
  have hb := (M2Run.withProgram hI.toCore more hK R).faceItems_noRa hu hIrr hDrr R.yf R.ys hYo hps0 hf
    (by rw [← h₁, hA.m2Ra] at hra; exact hra)
  refine hb.to_exists ?_ ?_ ?_ ?_
  · rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  · exact hB.m2Naming_of_program hp d nm R.yf R.ys
  · exact hB.faceReading_m2Face_of_program hp d h₁.symm h₂'.symm
  · rw [m2View_congr r d h₁.symm h₂'.symm, hm]; rfl

/-- **The face of `ra` without a closing, after the core of the contraction at the agreeing record**: blocks of the
legs of its view cut at the letter position of the cups, with the moved interval and the strip legs reversed at the
cut. -/
theorem M2Run.m2CupItems (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r' : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r') {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (hnd : r₁.m2Dead d = false) (hra : r₁.m2Ra d ∈ f₁.1) :
    ∃ A B, r.m2View d f₁ = A ++ B ∧ (readingLegs r₁.program nm A).length = r₁.m2Pos d ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs r₁.program nm) ++
          (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
          (if intervalPieces (r₁.m2Fz d) = [] then [] else [R.ys.reverse]) ++ B.map (RItem.legs r₁.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading (r₁.m2Face d f₁)) Ls := by
  obtain ⟨more, hm⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hm] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hm]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hm
  obtain ⟨f, hf, h₁, h₂'⟩ := hA.face_mem hf₁
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hYs := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).2
  have hps0 := fun hps => (M2Run.no_pieces hArr hu hI.toCore R hps).2
  have hnd0 := m2Dead_false hA hnd
  have hnd' : (r.withProgram (r.program ++ more)).m2Tx d ≠ .equality .nil ∨
      intervalPieces ((r.withProgram (r.program ++ more)).m2Fz d) = [] := hnd0
  obtain ⟨A, B, hv, hl, hb⟩ := (M2Run.withProgram hI.toCore more hK R).faceItems_ra hu hIrr hDrr R.yf R.ys hnd'
    hYs hYo hps0 hf (by rw [← h₁, hA.m2Ra] at hra; exact hra)
  refine ⟨A, B, ?_, ?_, hb.to_exists ?_ ?_ ?_ ?_⟩
  · rw [m2View_congr r d h₁.symm h₂'.symm]; exact hv
  · rw [hm, hB.m2Pos_of_program hp]; exact hl
  · rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  · exact hB.m2Naming_of_program hp d nm R.yf R.ys
  · exact hB.faceReading_m2Face_of_program hp d h₁.symm h₂'.symm
  · rw [hm, ← hB.m2Fz, m2Core_program_eq h₂, hB.m2Nf_of_program hp, hB.m2Naming_of_program hp d nm R.yf R.ys]
    rfl

/-- **The view of the face of `ra` is cut at the letter position of the cups between two items.** -/
theorem M2Run.m2CupCut (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) {f₁ : List ℕ × List (List RItem) × ℕ} (hf₁ : f₁ ∈ r₁.faces) (hra : r₁.m2Ra d ∈ f₁.1) :
    ∃ Pi Si, r.m2View d f₁ = Pi ++ Si ∧ itemLetters r₁.program Pi = r₁.m2Pos d := by
  obtain ⟨more, hm⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hm] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hm]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hm
  obtain ⟨f, hf, h₁, h₂'⟩ := hA.face_mem hf₁
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hps0 := fun hps => (M2Run.no_pieces hArr hu hI.toCore R hps).2
  obtain ⟨Pi, Si, hv, hl⟩ := (M2Run.withProgram hI.toCore more hK R).cut_items hu hIrr hDrr hYo hps0 hf
    (by rw [← h₁, hA.m2Ra] at hra; exact hra)
  refine ⟨Pi, Si, ?_, ?_⟩
  · rw [m2View_congr r d h₁.symm h₂'.symm]; exact hv
  · rw [hm, hB.m2Pos_of_program hp]; exact hl

/-- **The face of `ra` with a closing, after the core of the contraction at the agreeing record**: its view is cut at
the letter position of the cups before the old interval, which spells the string of the pieces, and the reading after
the move reads blocks of the legs of the view with the moved interval in place of the old interval. -/
theorem M2Run.m2DeadItems (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r' : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r') {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (hdd : r₁.m2Dead d = true) (hra : r₁.m2Ra d ∈ f₁.1) :
    ∃ A M B₁, r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters r₁.program A = r₁.m2Pos d ∧
      M.flatMap r₁.itemWord = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs r₁.program nm) ++
          (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
          B₁.map (RItem.legs r₁.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading (r₁.m2Face d f₁)) Ls := by
  obtain ⟨more, hm⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hm] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hm]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hm
  obtain ⟨f, hf, h₁, h₂'⟩ := hA.face_mem hf₁
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hps0 := fun hps => (M2Run.no_pieces hArr hu hI.toCore R hps).2
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  have hraf : r.m2Ra d ∈ f.1 := by rw [← h₁, hA.m2Ra] at hra; exact hra
  obtain ⟨A, B₁, hv, hl, hb⟩ := (M2Run.withProgram hI.toCore more hK R).faceItems_dead hu hIrr hDrr R.yf R.ys
    htx hYo hps0 hf hraf
  set M := faceItems f (r.m2z d) ++ (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).take
    (r.stretchItems (r.graph.L (r.m2z d))).length with hM
  refine ⟨A, M, B₁, ?_, ?_, ?_, hb.to_exists ?_ ?_ ?_ ?_⟩
  · rw [m2View_congr r d h₁.symm h₂'.symm]; exact hv
  · rw [← length_readingLegs r₁.program nm, hm, hB.m2Pos_of_program hp]; exact hl
  · -- the old interval spells the string of the pieces
    have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
    have hzf := (R.zFace_Lb hu hI.toCore hf (heq ▸ hraf)).1
    have hrcf := (R.zFace_Lb hu hI.toCore hf (heq ▸ hraf)).2
    have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
    have hlen := hI.facesNodup.2.2 f hf
    have hMall : ∀ it ∈ M, it ∈ r.allItems := by
      intro it hit
      rcases List.mem_append.mp hit with h | h
      · exact mem_allItems hf hzf hnd hlen h
      · exact mem_allItems hf hrcf hnd hlen (List.mem_of_mem_take h)
    have hword : M.flatMap r₁.itemWord = M.flatMap fun it => (it.legs r.program nm).map st.ltr := by
      refine List.flatMap_congr fun it hit => ?_
      obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it (hMall it hit))
      have hb' := (RTree.mem_ritems t (hI.treesBelow t ht) it hat).2
      rw [itemWord_of_extends hA.rtrees hm hb', Denotes.allItems_letters hD hu hI it (hMall it hit)]
    have hO := R.zrc_legs hu hI.toCore hf hzf
    have hW := R.intervalWord_eq hD hu hI hps
    have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
      unfold Record.m2Wy m2Write; rw [if_neg hps]
    obtain ⟨-, -, -, hw, -⟩ := writePieces_spec hI.backward _ hps (m2Pieces_below hI.toCore)
    rw [hword, ← List.map_flatMap, ← readingLegs, hO, (R.oldLegs_letters hD hu hI).1, hW,
      show m2Write r.program (intervalPieces (r.m2Interval (r.m2z d))) = r.m2Wy d from rfl, hwy, hw, hA.m2Fz, hm,
      piecesWord_append_Y _ _ _ (m2Pieces_below hI.toCore)]
  · rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  · exact hB.m2Naming_of_program hp d nm R.yf R.ys
  · exact hB.faceReading_m2Face_of_program hp d h₁.symm h₂'.symm
  · rw [hm, ← hB.m2Fz, m2Core_program_eq h₂, hB.m2Nf_of_program hp, hB.m2Naming_of_program hp d nm R.yf R.ys]
    rfl

end SymPlGH.Paper.Section14Record
