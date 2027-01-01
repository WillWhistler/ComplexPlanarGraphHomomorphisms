module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrackRot
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsRot

/-!
# The rotations along the move for one term keep the old occurrences (Lemma 14.39 (b))

Along the records of the move for one term at an unshaded doubled leaf, the aligned bigon, the rotated face beyond
and the last rotation of the emitted vector are contents rotated in their faces (`Record.RotContent`), or no change
at all; so every occurrence of an old node after each of them has one before it, the shared old leaves staying
shared (`Record.wlpTrackAlign_oldOccBack`, `Record.wlpTrackPre_oldOccBack`, `Record.wlpTrackRun_oldOccBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section Align

variable {K' : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.wlpTrackAlign_oldOccBack {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {letters' : List ℕ}
    (W : Record.WrapFacts Cat K (r.withPEOf F)) (hWL : Cat.WordsListed F.program) (hOW : Cat.OldWords F.program)
    (hS : StageInv K letters' r) (hF : LeafFaces r d U) (hx : WlpExt (r.leafAligned ops d).1 F) {N : ℕ} (hN : N ≤ F.program.length) :
    Record.OldOccBack Cat K N (r.withPEOf F) (r.wlpTrackAlign ops d F) ∧
      Record.WrapFacts Cat K (r.wlpTrackAlign ops d F) := by
  unfold Record.wlpTrackAlign
  split
  · exact ⟨Record.OldOccBack.refl N _, W⟩
  rename_i hne
  set s := r.withPEOf F with hs
  set A := r.wlpBigonReading d with hA
  set m := (r.bigonPre d).length with hm
  have hfi : r.wlpBigonIdx d < s.faces.length := hF.bigon_lt
  have hgs : s.faces.getD (r.wlpBigonIdx d) ([], [], 0) = r.faceWith d := hF.bigon_eq
  have hr : Record.faceReading (s.faces.getD (r.wlpBigonIdx d) ([], [], 0)) = A.take m ++ A.drop m := by
    rw [List.take_append_drop]; rfl
  obtain ⟨x, l, hxl⟩ : ∃ x l, (r.bigonPre d).map r.wlpItemPair = x :: l := by
    cases h : (r.bigonPre d).map r.wlpItemPair with
    | nil => exact absurd (List.map_eq_nil_iff.mp h) hne
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops r (r.bigonForm d) x l
  have hnode' : (r.leafAligned ops d).2.node = r.exprs.length + 4 := by
    unfold Record.leafAligned; rw [hxl]; exact hnode
  have hc : Record.faceContent s (r.wlpBigonIdx d) = (r.faceWith d).2.2 := by
    unfold Record.faceContent; rw [hgs]
  have hcl : (r.faceWith d).2.2 < r.exprs.length := by
    rcases stageInv_faceContent_lt hS (r.wlpBigonIdx d) with h | h
    · unfold Record.faceContent at h; rwa [hF.bigon_eq] at h
    · exact absurd h (List.ne_nil_of_length_pos (by have := hF.bigon_lt; omega))
  -- the nodes of the items of the bigon
  have hitems : ∀ it ∈ r.bigonPre d, it.node < r.program.length := by
    intro it hit
    apply vac_item_node_lt hS
    have hit' : it ∈ Record.faceReading (r.faceWith d) := by
      rw [Record.bigonPre_eq_take hF] at hit
      exact List.mem_of_mem_take (by unfold Record.wlpBigonReading at hit; rwa [hF.bigon_eq] at hit)
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, (faceReading_mem_iff _ _).mp hit'⟩
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hx
  obtain ⟨⟨mp₀, hmp₀⟩, ⟨me₀, hme₀⟩⟩ := leafAligned_wlpExt ops r d
  have hrot : s.exprs[r.exprs.length + 4]? =
      some (.rotate (Record.faceContent s (r.wlpBigonIdx d)) ((A.take m).flatMap s.itemWord).length) := by
    show F.exprs[_]? = _
    have hlt4 : r.exprs.length + 4 < (r.leafAligned ops d).1.exprs.length := by
      have := (List.getElem?_eq_some_iff.mp (show (wlpRotStep ops r (r.bigonForm d) (x :: l)).1.exprs[r.exprs.length + 4]? = _ from hget)).1
      unfold Record.leafAligned; rw [hxl]; exact this
    rw [getElem?_of_append hme hlt4]
    unfold Record.leafAligned; rw [hxl, hget, hc, Record.bigonForm_node]
    congr 2
    rw [← Record.bigonPre_eq_take hF, flatMap_itemWord (r := s), ← hxl]
    show (itemsString r.program _).length = (itemsString F.program _).length
    have hF' : F.program = r.program ++ (mp₀ ++ mp) := by rw [hmp, hmp₀, List.append_assoc]
    rw [hF', itemsString_grow]
    · rfl
    · intro y hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact hitems it hit
  have hlt : Record.faceContent s (r.wlpBigonIdx d) < r.exprs.length + 4 := by rw [hc]; omega
  have hWLs : Cat.WordsListed s.program := hWL
  have hOWs : Cat.OldWords s.program := hOW
  obtain ⟨-, hW', _, _, hRC⟩ := Record.rotWrap_link W hWLs hOWs hfi hr (c'' := r.exprs.length + 4) hrot hlt rfl
  rw [hnode']
  exact ⟨hRC.oldOccBack hN, hW'⟩

end Align

section Track

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

theorem Record.wlpTrackPre_oldOccBack {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {letters' : List ℕ}
    (W : Record.WrapFacts Cat K (r.wlpTrackAlign ops d F)) (hWL : Cat.WordsListed F.program)
    (hOW : Cat.OldWords F.program) (hS : StageInv K letters' r) (hF : LeafFaces r d U)
    (hpre : r.wlpPre d = (r.wlpBeyondReading d).take (r.wlpPre d).length)
    (hx : WlpExt (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) ((r.wlpPre d).map r.wlpItemPair)).1 F) {N : ℕ} (hN : N ≤ F.program.length) :
    Record.OldOccBack Cat K N (r.wlpTrackAlign ops d F) (r.wlpTrackPre ops cT dT d F) ∧
      Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F) := by
  unfold Record.wlpTrackPre
  split
  · exact ⟨Record.OldOccBack.refl N _, W⟩
  rename_i hne
  set s := r.wlpTrackAlign ops d F with hs
  obtain ⟨hsp, hse, hsv, hss, hsl, hsf⟩ := Record.wlpTrackAlign_fields ops r F d
  set A := r.wlpBeyondReading d with hA
  set m := (r.wlpPre d).length with hm
  have hne' := hF.bigon_ne_beyond
  have hfi : r.wlpBeyondIdx d < s.faces.length := by rw [hsl]; exact hF.beyond_lt
  have hgs : s.faces.getD (r.wlpBeyondIdx d) ([], [], 0) = r.faceWith (r.graph.leafKi d) := by
    rw [hsf _ (Ne.symm hne'), hF.beyond_eq]
  have hr : Record.faceReading (s.faces.getD (r.wlpBeyondIdx d) ([], [], 0)) = A.take m ++ A.drop m := by
    rw [List.take_append_drop, hA]; unfold Record.wlpBeyondReading; rw [hgs, hF.beyond_eq]
  obtain ⟨x, l, hxl⟩ : ∃ x l, (r.wlpPre d).map r.wlpItemPair = x :: l := by
    cases h : (r.wlpPre d).map r.wlpItemPair with
    | nil => exact absurd (List.map_eq_nil_iff.mp h) hne
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) x l
  set n₀ := (r.wlpTrackS₀ ops cT dT d).exprs.length with hn₀
  have hnode' : r.wlpPreNode ops cT dT d = n₀ + 4 := by
    unfold Record.wlpPreNode; rw [hxl]; exact hnode
  have hc : Record.faceContent s (r.wlpBeyondIdx d) = (r.faceWith (r.graph.leafKi d)).2.2 := by
    unfold Record.faceContent; rw [hgs]
  have hcl : (r.faceWith (r.graph.leafKi d)).2.2 < r.exprs.length := by
    rcases stageInv_faceContent_lt hS (r.wlpBeyondIdx d) with h | h
    · unfold Record.faceContent at h; rwa [hF.beyond_eq] at h
    · exact absurd h (List.ne_nil_of_length_pos (by have := hF.beyond_lt; omega))
  have hle₀ : r.exprs.length ≤ n₀ := by
    rw [hn₀]; show r.exprs.length ≤ (r.exprs ++ _).length; simp
  have hitems : ∀ it ∈ r.wlpPre d, it.node < r.program.length := by
    intro it hit
    apply vac_item_node_lt hS
    have hit' : it ∈ Record.faceReading (r.faceWith (r.graph.leafKi d)) := by
      rw [hpre] at hit
      have h1 := List.mem_of_mem_take hit
      rw [hA] at h1
      unfold Record.wlpBeyondReading at h1
      rwa [hF.beyond_eq] at h1
    rw [Record.allItems_eq]
    exact List.mem_flatMap.mpr ⟨_, hF.beyond.1, (faceReading_mem_iff _ _).mp hit'⟩
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hx
  have hs₀p : (r.wlpTrackS₀ ops cT dT d).program = r.program ++ (leafEmission ops cT dT).prog r d := rfl
  obtain ⟨mp₀, hmp₀⟩ : ∃ mp₀, (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) (x :: l)).1.program =
      (r.wlpTrackS₀ ops cT dT d).program ++ mp₀ := (wlpRotStep_ext ops _ _ _).1
  have hrot : s.exprs[n₀ + 4]? =
      some (.rotate (Record.faceContent s (r.wlpBeyondIdx d)) ((A.take m).flatMap s.itemWord).length) := by
    rw [hse]
    have hlt4 : n₀ + 4 < (wlpRotStep ops (r.wlpTrackS₀ ops cT dT d) (r.wlpFormBeyond d) (x :: l)).1.exprs.length :=
      (List.getElem?_eq_some_iff.mp hget).1
    rw [← hxl] at hlt4 hmp₀
    rw [getElem?_of_append hme hlt4, hxl, hget, hc, Record.wlpFormBeyond_node]
    congr 2
    rw [← hpre, flatMap_itemWord (r := s), ← hxl]
    have hrt : s.wlpItemPair = r.wlpItemPair := by
      funext it; unfold Record.wlpItemPair Record.rtrees; rw [hsv, hss]
    rw [hrt]
    show (itemsString (r.wlpTrackS₀ ops cT dT d).program _).length = (itemsString s.program _).length
    have hF' : s.program = r.program ++ ((leafEmission ops cT dT).prog r d ++ mp₀ ++ mp) := by
      rw [hsp, hmp, hmp₀, hs₀p]; simp
    rw [hF', hs₀p, itemsString_grow, itemsString_grow]
    · intro y hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact hitems it hit
    · intro y hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      exact hitems it hit
  have hlt : Record.faceContent s (r.wlpBeyondIdx d) < n₀ + 4 := by rw [hc]; omega
  have hWLs : Cat.WordsListed s.program := by rw [hsp]; exact hWL
  have hOWs : Cat.OldWords s.program := by rw [hsp]; exact hOW
  obtain ⟨-, hW', _, _, hRC⟩ := Record.rotWrap_link W hWLs hOWs hfi hr (c'' := n₀ + 4) hrot hlt rfl
  rw [hnode']
  exact ⟨hRC.oldOccBack (by rw [hsp]; exact hN), hW'⟩

theorem Record.wlpTrackRun_oldOccBack {r F : Record} {d : ℕ} {letters' : List ℕ}
    (W : Record.WrapFacts Cat K (r.wlpTrackEmit ops cT dT d F)) (hWL : Cat.WordsListed F.program)
    (hOW : Cat.OldWords F.program) (hS : StageInv K letters' r) (hF : LeafFaces r d (r.leafU d))
    (hx : WlpExt (r.leafRun ops cT d).1 F) {N : ℕ} (hN : N ≤ F.program.length) :
    Record.OldOccBack Cat K N (r.wlpTrackEmit ops cT dT d F) (r.wlpTrackRun ops cT dT d F) ∧
      Record.WrapFacts Cat K (r.wlpTrackRun ops cT dT d F) := by
  unfold Record.wlpTrackRun
  split
  · exact ⟨Record.OldOccBack.refl N _, W⟩
  rename_i hm0
  set E := r.wlpTrackEmit ops cT dT d F with hE
  set fB := r.wlpBigonIdx d with hfB
  set R := r.wlpEmitReading ops cT dT d with hR
  set m := r.wlpMovedLen ops d with hm
  obtain ⟨hpp, hpe, -, -, hpl⟩ := Record.wlpTrackPre_fields ops cT dT r F d
  have hfi : fB < E.faces.length := by
    show fB < ((r.wlpTrackPre ops cT dT d F).faces.set _ _).length
    rw [List.length_set, hpl]; exact hF.bigon_lt
  have hgs : E.faces.getD fB ([], [], 0) =
      (((r.wlpTrackPre ops cT dT d F).faces.getD fB ([], [], 0)).1, [R], r.wlpEmitNode ops cT d) := by
    show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).getD fB _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hpl]; exact hF.bigon_lt)]; rfl
  have hr : Record.faceReading (E.faces.getD fB ([], [], 0)) = R.take m ++ R.drop m := by
    rw [hgs, faceReading_single, List.take_append_drop]
  set e := emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2 with he
  set mv := r.emitMoved d (r.hubSide d) ((r.leafAligned ops d).2.sideWire (r.hubSide d))
    ((r.leafAligned ops d).1.program.length + 1) with hmv
  obtain ⟨x, l, hxl⟩ : ∃ x l, mv = x :: l := by
    cases h : mv with
    | nil => exact absurd (by rw [hm]; unfold Record.wlpMovedLen; rw [← hmv, h]; rfl) hm0
    | cons x l => exact ⟨x, l, rfl⟩
  obtain ⟨hnode, hget⟩ := wlpRotStep_rotate ops e.1 e.2 x l
  have hnode' : (r.leafRun ops cT d).2.node = e.1.exprs.length + 4 := by
    unfold Record.leafRun; rw [← he, ← hmv, hxl]; exact hnode
  have hc : Record.faceContent E fB = e.2.node := by
    unfold Record.faceContent; rw [hgs]; rfl
  -- the node of the aligned form, and of the emission
  have hal : (r.leafAligned ops d).2.node < (r.leafAligned ops d).1.exprs.length := by
    have hcl : (r.faceWith d).2.2 < r.exprs.length := by
      rcases stageInv_faceContent_lt hS (r.wlpBigonIdx d) with h | h
      · unfold Record.faceContent at h; rwa [hF.bigon_eq] at h
      · exact absurd h (List.ne_nil_of_length_pos (by have := hF.bigon_lt; omega))
    obtain ⟨-, ⟨me, hme⟩⟩ := leafAligned_wlpExt ops r d
    unfold Record.leafAligned
    cases h : (r.bigonPre d).map r.wlpItemPair with
    | nil =>
      simp only [wlpRotStep]
      rw [Record.bigonForm_node]; exact hcl
    | cons y l' =>
      rw [(wlpRotStep_rotate ops r (r.bigonForm d) y l').1]
      have := (List.getElem?_eq_some_iff.mp (wlpRotStep_rotate ops r (r.bigonForm d) y l').2).1
      exact this
  have hlt₀ : e.2.node < e.1.exprs.length := emitStep_node_lt ops cT _ _ _ hal
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hx
  have hrun : (r.leafRun ops cT d).1 = (wlpRotStep ops e.1 e.2 (x :: l)).1 := by
    unfold Record.leafRun; rw [← he, ← hmv, hxl]
  obtain ⟨⟨mpe, hmpe⟩, -⟩ := emitStep_wlpExt ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2
  obtain ⟨⟨mpr, hmpr⟩, -⟩ := leafRun_wlpExt ops cT r d
  obtain ⟨⟨mpa, hmpa⟩, -⟩ := leafAligned_wlpExt ops r d
  -- the nodes of the moved items lie in the program of the emission
  have hmvlt : ∀ y ∈ mv, y.1 < e.1.program.length := by
    intro y hy
    rw [hmv] at hy
    unfold Record.emitMoved at hy
    rcases List.mem_append.mp hy with hy | hy
    · split at hy
      · rename_i hsm
        rw [List.mem_singleton] at hy
        subst hy
        obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hsm).2
        show (r.leafAligned ops d).1.program.length + 1 < e.1.program.length
        rw [he]; unfold emitStep; rw [hm']
        simp [Record.pushExprs_program', emitWords]
      · simp at hy
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
      have : it.node < r.program.length := by
        unfold Record.leafU at hit
        rcases hsp : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
        · rw [hsp] at hit; simp [leafNear] at hit
        · rw [hsp] at hit
          apply vac_item_node_lt hS
          have hb := hF.bigonItems
          unfold Record.leafU at hb; rw [hsp] at hb
          have : it ∈ (r.faceWith d).2.1.flatten := hb.symm.subset (List.mem_append_right _ hit)
          rw [Record.allItems_eq]; exact List.mem_flatMap.mpr ⟨_, hF.bigon.1, this⟩
      show it.node < e.1.program.length
      rw [hmpe, hmpa]; simp; omega
  have hrot : E.exprs[e.1.exprs.length + 4]? =
      some (.rotate (Record.faceContent E fB) ((R.take m).flatMap E.itemWord).length) := by
    show (r.wlpTrackPre ops cT dT d F).exprs[_]? = _
    rw [hpe]
    have hlt4 : e.1.exprs.length + 4 < (r.leafRun ops cT d).1.exprs.length := by
      rw [hrun]; exact (List.getElem?_eq_some_iff.mp hget).1
    rw [getElem?_of_append hme hlt4, hrun, hget, hc]
    congr 2
    rw [flatMap_itemWord (r := E), Record.wlpTrackEmit_wlpItemPair, Record.wlpEmit_take ops cT dT hF, ← hmv, hxl]
    show (itemsString e.1.program (x :: l)).length = (itemsString E.program (x :: l)).length
    have hEp : E.program = e.1.program ++ (mpr ++ mp) := by
      show (r.wlpTrackPre ops cT dT d F).program = _
      rw [hpp, hmp, hmpr, List.append_assoc]
    rw [hEp, itemsString_grow]
    rw [← hxl]; exact hmvlt
  have hlt : Record.faceContent E fB < e.1.exprs.length + 4 := by rw [hc]; omega
  have hWLs : Cat.WordsListed E.program := by show Cat.WordsListed (r.wlpTrackPre ops cT dT d F).program; rw [hpp]; exact hWL
  have hOWs : Cat.OldWords E.program := by show Cat.OldWords (r.wlpTrackPre ops cT dT d F).program; rw [hpp]; exact hOW
  obtain ⟨-, hW', _, _, hRC⟩ := Record.rotWrap_link W hWLs hOWs hfi hr (c'' := e.1.exprs.length + 4) hrot hlt rfl
  rw [hnode']
  exact ⟨hRC.oldOccBack (by show N ≤ (r.wlpTrackPre ops cT dT d F).program.length; rw [hpp]; exact hN), hW'⟩

end Track

end SymPlGH.Paper.Section14Record
