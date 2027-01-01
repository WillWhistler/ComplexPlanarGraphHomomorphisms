module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2ViewAgree
public import SymPlGH.Paper.Section14RecordMoveM2FacesMovedItems
public import SymPlGH.Paper.Section14RecordMoveM2FacesCutPos
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormView

/-!
# The shape of the faces at the contraction on the view (Lemma 14.8)

At a record of the run where the contraction applies, the view of the rotated record (`Record.m2RotView`) has the
shape of the faces that the subdivision reads (`M2SlotFacts`, `m2RotView_slotFacts`): the white face around `z` is
read from `R (L z)` on, its surviving darts are `A ++ L b :: B`, the items of `z` and of the stretch of `c` are the
moved interval, and every other face keeps all its darts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The view of the rotated record has the shape of the faces at the contraction**, and the letter position of the
cups is the number of letters of the items of the darts after `ra` in the face of `ra`, then of the stretch of `a`. -/
theorem m2RotView_slotFacts_cut {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record}
    {nm : Naming} {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) :
    ∃ fa fW A B, ∃ F : M2SlotFacts (r.m2RotView ops d) d fa fW A B,
      (fa = fW → itemLetters (r.m2RotView ops d).program
        ((((A ++ (r.m2RotView ops d).graph.R ((r.m2RotView ops d).graph.L ((r.m2RotView ops d).m2z d)) ::
            (r.m2RotView ops d).m2z d :: (r.m2RotView ops d).graph.L ((r.m2RotView ops d).graph.R
              ((r.m2RotView ops d).m2z d)) :: B).drop
          ((A ++ (r.m2RotView ops d).graph.R ((r.m2RotView ops d).graph.L ((r.m2RotView ops d).m2z d)) ::
            (r.m2RotView ops d).m2z d :: (r.m2RotView ops d).graph.L ((r.m2RotView ops d).graph.R
              ((r.m2RotView ops d).m2z d)) :: B).idxOf ((r.m2RotView ops d).m2Ra d) + 1)).reverse.flatMap
          (faceItems ((r.m2RotView ops d).faces[fW]'F.hfW))) ++
          (faceItems ((r.m2RotView ops d).faces[fW]'F.hfW) ((r.m2RotView ops d).m2Ra d)).take
            ((r.m2RotView ops d).stretchItems ((r.m2RotView ops d).graph.R ((r.m2RotView ops d).m2Ra d))).length) =
        (r.m2RotView ops d).m2Pos d) ∧
      (fa ≠ fW → itemLetters (r.m2RotView ops d).program
        (((((r.m2RotView ops d).faces[fa]'F.hfa).1.drop
            (((r.m2RotView ops d).faces[fa]'F.hfa).1.idxOf ((r.m2RotView ops d).m2Ra d) + 1)).reverse.flatMap
          (faceItems ((r.m2RotView ops d).faces[fa]'F.hfa))) ++
          (faceItems ((r.m2RotView ops d).faces[fa]'F.hfa) ((r.m2RotView ops d).m2Ra d)).take
            ((r.m2RotView ops d).stretchItems ((r.m2RotView ops d).graph.R ((r.m2RotView ops d).m2Ra d))).length) =
        (r.m2RotView ops d).m2Pos d) := by
  have hM₀ := hM
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hIc := hI.toCore
  have hS := m2RotView_sameShape ops r d
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hlen, hat, -⟩ := m2RotView_faces_at ops (d := d) hI
  obtain ⟨W, hW, hzW, hrcW, hLbW⟩ := R.W_face hu hIc
  have hWe := m2White_eq hIc hW hzW
  have hex : ∃ f ∈ r.faces, decide (r.m2z d ∈ f.1) = true := ⟨W, hW, by simpa using hzW⟩
  have hfW : r.m2WhiteIdx d < r.faces.length := by
    unfold Record.m2WhiteIdx
    exact List.findIdx_lt_length_of_exists hex
  have hWget : r.faces[r.m2WhiteIdx d] = W := by
    rw [← hWe]; unfold Record.m2White; rw [List.getD_eq_getElem _ _ hfW]
  obtain ⟨Fa, hFa, hraFa⟩ := R.face_of_ra hu
  obtain ⟨fa, hfa, rfl⟩ := List.getElem_of_mem hFa
  obtain ⟨A, B, hfilt, hnd, hmemV, hread⟩ := R.W_normal hu hIc hW hzW
  have hfa' : fa < (r.m2RotView ops d).faces.length := by rw [hlen]; exact hfa
  have hfW' : r.m2WhiteIdx d < (r.m2RotView ops d).faces.length := by rw [hlen]; exact hfW
  have hitW : faceItems ((r.m2RotView ops d).faces[r.m2WhiteIdx d]) = faceItems W := by
    rw [(hat _ hfW hfW').2, hWget]
  have hitA : faceItems ((r.m2RotView ops d).faces[fa]) = faceItems (r.faces[fa]) := (hat _ hfa hfa').2
  have hkz : r.graph.m2Keep (r.m2z d) (r.m2z d) = false := by simp [DartCode.m2Keep]
  have hkrc : r.graph.m2Keep (r.m2z d) (r.graph.R (r.graph.L (r.m2z d))) = false := by simp [DartCode.m2Keep]
  -- the darts and the entries of the white face of the view
  obtain ⟨hv, hpair⟩ := m2RotView_face_pair ops (d := d) hfW
  have hndW : W.1.Nodup := (List.nodup_flatMap.mp hIc.facesNodup.1).1 W hW
  have hlnW : W.2.1.length = W.1.length := hIc.facesNodup.2.2 W hW
  have hWv : ((r.m2RotView ops d).faces[r.m2WhiteIdx d]).1.filter (r.graph.m2Keep (r.m2z d)) =
        A ++ r.graph.L (r.graph.R (r.m2z d)) :: B ∧
      Record.faceReading ((r.m2RotView ops d).faces[r.m2WhiteIdx d]) =
        (A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B).reverse.flatMap
          (faceItems W) := by
    cases hw : r.m2Wrap d
    · rw [hw] at hpair hread
      simp only [Bool.false_eq_true, false_and, ite_false, hWget, Prod.mk.injEq] at hpair hread
      refine ⟨by rw [hpair.1]; exact hfilt, ?_⟩
      unfold Record.faceReading; rw [hpair.2]; exact hread
    · rw [hw] at hpair hread
      simp only [true_and, ite_true, hWget, hWe, Prod.mk.injEq] at hpair hread
      set k := W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))) with hk
      have hkl : k ≤ W.1.length := List.idxOf_le_length
      refine ⟨?_, ?_⟩
      · rw [hpair.1, List.rotate_eq_drop_append_take hkl, List.filter_append]
        have hdrop : (W.1.drop k).filter (r.graph.m2Keep (r.m2z d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro i hi
          have hi' : i ∈ (r.m2White d).1.drop ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d)))) := by
            rw [hWe]; exact hi
          rcases R.white_drop hu hI hw i hi' with rfl | rfl
          · simp [hkz]
          · simp [hkrc]
        rw [hdrop, List.nil_append, ← hfilt]
        conv_rhs => rw [← List.take_append_drop k W.1, List.filter_append, hdrop, List.append_nil]
      · unfold Record.faceReading
        rw [hpair.2, List.rotate_eq_drop_append_take (by rw [hlnW]; exact hkl), List.reverse_append,
          List.flatten_append]
        exact hread
  have hS1 := hS.graph
  have F : M2SlotFacts (r.m2RotView ops d) d fa (r.m2WhiteIdx d) A B := by
    refine
      { hfa := hfa'
        hfW := hfW'
        nodupLen := fun g hg => ⟨(List.nodup_flatMap.mp hIv.facesNodup.1).1 _ (List.getElem_mem hg),
          hIv.facesNodup.2.2 _ (List.getElem_mem hg)⟩
        disjoint := hIv.facesNodup.1
        raIn := ?_
        raKeep := ?_
        filterW := ?_
        nodupW := ?_
        readW := ?_
        movedW := ?_
        relabId := ?_
        otherKeep := ?_
        raPrefix := ?_ }
    · rw [hS.m2Ra d]; exact ((hat fa hfa hfa').1 _).mpr hraFa
    · rw [hS.m2Ra d, hS.graph, hS.m2z d]; exact R.ra_keep hu
    · rw [hS.graph, hS.m2z d]; exact hWv.1
    · rw [hS.graph, hS.m2z d]; exact hnd
    · rw [hS.graph, hS.m2z d, hitW]; exact hWv.2
    · rw [hitW, hS.graph, hS.m2z d, hS.stretchItems, hS.m2Fz d]; exact R.W_moved_items hu hIc hD hW hzW
    · rw [hS.m2Fz d, hS.keyBound, hS.m2Tx d, hS.m2Tx' d]; exact R.relab_moved hu hIc
    · intro g hg hgW i hi
      have hg' : g < r.faces.length := by rw [← hlen]; exact hg
      rw [hS.graph, hS.m2z d]
      have hi' : i ∈ (r.faces[g]).1 := ((hat g hg' hg).1 i).mp hi
      refine R.other_keep hu hIc (List.getElem_mem hg') (fun hLb => hgW ?_) hi'
      exact face_idx_unique hIc.facesNodup.1 hg' hfW hLb (by rw [hWget]; exact hLbW)
    · rw [hitA, hS.stretchItems, hS.graph, hS.m2Ra d]
      exact (R.ra_prefix hu hIc hD hFa hraFa).1
  -- the letter position of the cups
  have hA := m2RotStage_agree ops r d
  obtain ⟨more, hm⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hIc hC hA; rwa [hm] at this
  have hDrr := Denotes.withProgram hIc more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) (m2RotStage ops r d) :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hm]⟩, hA.q⟩
  have hp : (m2RotStage ops r d).program = (r.withProgram (r.program ++ more)).program := hm
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hps0 := fun hps => (M2Run.no_pieces hArr hu hIc R hps).2
  have R' := M2Run.withProgram hIc more hK R
  have hpos₁ : (m2RotStage ops r d).m2Pos d = (r.withProgram (r.program ++ more)).m2Pos d := hB.m2Pos_of_program hp d
  obtain ⟨-, -, -, -, -, hpv, -, -, hwy, -, -, hca⟩ := m2RotView_data ops hM₀
  have hS₁ := M2SameShape.of_rotAgree hA
  have hnf : (r.m2RotView ops d).m2Nf d = (m2RotStage ops r d).m2Nf d := by
    unfold Record.m2Nf
    rw [hS.m2Fz d, hS.keyBound, hwy, hS.m2Tx d, hS.m2Tx' d, hS₁.m2Fz d, hS₁.keyBound, hS₁.m2Tx d, hS₁.m2Tx' d]
  have hposv : (r.m2RotView ops d).m2Pos d = (r.withProgram (r.program ++ more)).m2Pos d := by
    rw [← hpos₁]
    unfold Record.m2CloseAt at hca
    rw [hnf, hwy] at hca
    omega
  have hprog : (r.m2RotView ops d).program = r.program ++ more := by rw [hpv, hm]
  refine ⟨fa, r.m2WhiteIdx d, A, B, F, fun hsame => ?_, fun hne => ?_⟩
  · have hraW : r.m2Ra d ∈ W.1 := by subst hsame; rw [← hWget]; exact hraFa
    have := R'.cutPos_W hu hIrr hDrr hYo hps0 (f := W) hW hraW hzW hfilt hnd hmemV
    rw [hitW, hS.graph, hS.m2z d, hS.m2Ra d, hS.stretchItems, hposv, hprog]
    exact this
  · have hzf : r.m2z d ∉ (r.faces[fa]).1 := fun h => hne (face_idx_unique hIc.facesNodup.1 hfa hfW h
      (by rw [hWget]; exact hzW))
    obtain ⟨hvA, hpairA⟩ := m2RotView_face_pair ops (d := d) hfa
    have hda : ((r.m2RotView ops d).faces[fa]).1 = (r.faces[fa]).1 := by
      have hc : ¬ (r.m2Wrap d = true ∧ fa = r.m2WhiteIdx d) := fun h => hne h.2
      rw [if_neg hc, Prod.mk.injEq] at hpairA
      exact hpairA.1
    have := R'.cutPos_other hu hIrr hDrr (f := r.faces[fa]) hFa hraFa hzf
    rw [hitA, hda, hS.graph, hS.m2Ra d, hS.stretchItems, hposv, hprog]
    exact this

/-- **The view of the rotated record has the shape of the faces at the contraction.** -/
theorem m2RotView_slotFacts {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) : ∃ fa fW A B, M2SlotFacts (r.m2RotView ops d) d fa fW A B := by
  obtain ⟨fa, fW, A, B, F, -⟩ := m2RotView_slotFacts_cut ops hM hC hK
  exact ⟨fa, fW, A, B, F⟩

end SymPlGH.Paper.Section14Record
