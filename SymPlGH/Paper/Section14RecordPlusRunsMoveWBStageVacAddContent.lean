module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddLocal

/-!
# The content of the disk after the addition of the vacuum step (Theorem 14.10, proof of Lemma 14.23)

The record after the addition has the expressions of the record after the vacuum step, whose nodes after the old
ones are those of the emitted vector of the disk (`Record.vacAdd_diskNode`). Its content of the disk is
`β ; ((h ⊗ C) ; (J ⊗ I))` with the right wire and `1 ; (C ; (J ⊗ I))` without it, `J` the map of the stored form of the
disk (`Record.vacAdd_contentSome`, `Record.vacAdd_contentNone`); the source of `J` has the letters of the wires of
the form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The letters of the source of the expansion of a node, from the string of its value. -/
theorem runSrc_length_value {R : Record} (hE : Record.ExpOK Cat K R) {j : ℕ} (hj : j < R.exprs.length) :
    (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R j) 0).length =
      (Cat.flatW (nodeValue K R j).src).length := by
  obtain ⟨src, tgt, hl, hs, -, hon⟩ := hE.typed j hj
  rw [(Record.nodeTagged_lengths hE.listed hE.old hE.typed hE.cov hl 0).1,
    pLen_ports_flatW src (fun it hit => hon it (List.mem_append_left _ hit)), hs]

section Content

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The nodes of the emitted vector of the disk** in the record after the addition. -/
theorem Record.vacAdd_diskNode (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) {k : ℕ}
    (hk : k < (vacDiskNodes ops ops.unitTag r.exprs.length fm.map r.program.length
      (r.vacTrees i (K.wire N)).program.length ((r.vacTrees i (K.wire N)).program.length + 1) fm.right).length) :
    (r.vacTrack₃ ops i N fm fm₂).exprs[r.exprs.length + k]? =
      (vacDiskNodes ops ops.unitTag r.exprs.length fm.map r.program.length
        (r.vacTrees i (K.wire N)).program.length ((r.vacTrees i (K.wire N)).program.length + 1) fm.right)[k]? := by
  obtain ⟨-, he, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
  obtain ⟨-, ⟨new, hnew⟩⟩ := vacFull_ext_disk ops hfm hL
  rw [Record.vacTrack₃_exprs, hnew, he]
  have e : (r.vacTrees i (K.wire N)).exprs = r.exprs := rfl
  rw [e, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

include C in
theorem Record.vacAdd_contentD (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) :
    Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i) = vacDiskNode r.exprs.length fm.right := by
  unfold Record.faceContent
  rw [Record.vacTrack₃_face ops C.site.fi_lt]
  unfold Record.vacFace₃; rw [if_pos rfl]

include C in
/-- **The strings of the new nodes of the disk** in the record after the addition: the letter `M` at `pA`, its dual
at `pAd`, and the letter of the right wire at `pAd + 1`. -/
theorem Record.vacAdd_words (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) :
    r.program.length < (r.vacTrack₃ ops i N fm fm₂).program.length ∧
      (r.vacTrack₃ ops i N fm fm₂).program.word r.program.length = [K.wire N] ∧
      (r.vacTrees i (K.wire N)).program.length < (r.vacTrack₃ ops i N fm fm₂).program.length ∧
      (r.vacTrack₃ ops i N fm fm₂).program.word (r.vacTrees i (K.wire N)).program.length =
        WordNode.dualWord [K.wire N] ∧
      ∀ b, fm.right = some b → (r.vacTrees i (K.wire N)).program.length + 1 < (r.vacTrack₃ ops i N fm fm₂).program.length ∧
        (r.vacTrack₃ ops i N fm fm₂).program.word ((r.vacTrees i (K.wire N)).program.length + 1) = [K.wire b] := by
  set rT := r.vacTrees i (K.wire N) with hrT
  obtain ⟨hp₂, -, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm rT
  have ext := vacFull_ext_disk ops hfm hL
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm rT with hr₂
  have hpT : r.program.length < rT.program.length := by
    rw [hrT, vacTrees_program, List.length_append]
    rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have hl₂ : rT.program.length + 1 ≤ r₂.program.length := by rw [hp₂]; simp
  have hle : r₂.program.length ≤ (r.vacTrack₃ ops i N fm fm₂).program.length := by
    rw [Record.vacTrack₃_program]; exact ext.programLength_le
  have hw : ∀ p, p < r₂.program.length → (r.vacTrack₃ ops i N fm fm₂).program.word p = r₂.program.word p := by
    intro p hp; rw [Record.vacTrack₃_program]; exact ext.word p hp
  have hwT : ∀ p, p < rT.program.length → r₂.program.word p = rT.program.word p := by
    intro p hp; rw [hp₂]; exact word_prefix _ _ _ hp
  refine ⟨by omega, ?_, by omega, ?_, fun b hb => ⟨?_, ?_⟩⟩
  · rw [hw _ (by omega), hwT _ hpT, hrT, vacTrees_word_pA]
  · rw [hw _ (by omega), hp₂, ← List.append_assoc, word_prefix _ _ _ (by simp), word_snoc]
    simp [WordNode.read, hrT, vacTrees_word_pA]
  · have : rT.program.length + 2 ≤ r₂.program.length := by rw [hp₂, hb]; simp
    omega
  · rw [hw _ (by rw [hp₂, hb]; simp), hp₂, hb]
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.singleton_append]
    rw [word_snoc_two']
    simp [WordNode.read]

include C in
/-- **The ports of the cup and of the identity of the disk** have one letter, when `M` spells one letter. -/
theorem Record.vacAdd_portOne (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) (hM1 : (Cat.wl (K.wire N)).length = 1) :
    (portWordAt (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program)
      (Cat.flatAddr (r.vacTrack₃ ops i N fm fm₂).program r.program.length, false)).length = 1 ∧
    (portWordAt (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program)
      (Cat.flatAddr (r.vacTrack₃ ops i N fm fm₂).program (r.vacTrees i (K.wire N)).program.length, false)).length = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
  refine ⟨?_, ?_⟩
  · simp only [portWordAt, Bool.false_eq_true, ite_false]
    rw [Cat.word_flatAddr _ _ h1, h2]; simpa using hM1
  · simp only [portWordAt, Bool.false_eq_true, ite_false]
    rw [Cat.word_flatAddr _ _ h3, h4, Cat.flatMap_wl_dualWord, length_dualWord']; simpa using hM1

include C in
/-- **The content of the disk after the addition, with the right wire.** -/
theorem Record.vacAdd_contentSome (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) {b : ℕ} (hR : fm.right = some b) (hE : Record.ExpOK Cat K (r.vacTrack₃ ops i N fm fm₂))
    (hb1 : (Cat.wl (K.wire b)).length = 1) (hmap : fm.map < r.exprs.length) :
    ∃ (xB xH : CExpr Pd.R.signature) (oB cB oH cH : ℕ → ℕ),
      Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)) =
        .comp xB (.comp (.tensor xH (.cup (Cat.flatAddr (r.vacTrack₃ ops i N fm fm₂).program r.program.length, false)))
          (.tensor (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) fm.map)
            (.identity (Cat.flatAddr (r.vacTrack₃ ops i N fm fm₂).program (r.vacTrees i (K.wire N)).program.length, false)))) ∧
      GatherShape (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) xB 0 1 oB cB ∧
      GatherShape (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) xH 1 1 oH cH := by
  set R := r.vacTrack₃ ops i N fm fm₂ with hRdef
  set n := r.exprs.length with hn
  have e : ∀ k (hk : k < 8), R.exprs[n + k]? =
      (vacDiskNodes ops ops.unitTag n fm.map r.program.length (r.vacTrees i (K.wire N)).program.length
        ((r.vacTrees i (K.wire N)).program.length + 1) fm.right)[k]? := fun k hk =>
    Record.vacAdd_diskNode ops C hfm hL (by rw [hR]; simpa [vacDiskNodes] using hk)
  rw [hR] at e
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  have e4 := e 4 (by omega); have e5 := e 5 (by omega); have e6 := e 6 (by omega); have e7 := e 7 (by omega)
  simp only [vacDiskNodes, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7
  obtain ⟨k, k', hk, hk', hX⟩ := Record.vacDisk_expand hE e0 e1 e2 e3 e4 e5 e6 e7 hmap
  obtain ⟨-, -, -, -, hB⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
  obtain ⟨hBl, hBw⟩ := hB b hR
  have hu : (Cat.flatW (legWord R.program [(r.vacTrees i (K.wire N)).program.length + 1])).length = 1 := by
    have hlw : legWord R.program [(r.vacTrees i (K.wire N)).program.length + 1] = [K.wire b] := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hBw
    rw [hlw]; simpa [PlusCatalogue.flatW] using hb1
  have h0 : (Cat.flatW (legWord R.program [])).length = 0 := by simp [legWord, PlusCatalogue.flatW]
  have gH := gatherShape_fixed R.program n _ _ _ hk
  have gB := gatherShape_fixed R.program (n + 6) _ _ _ hk'
  rw [hu] at gH
  rw [h0, hu] at gB
  refine ⟨_, _, _, _, _, _, ?_, gB, gH⟩
  rw [Record.vacAdd_contentD ops C hfm, hR]
  exact hX

include C in
/-- **The content of the disk after the addition, without the right wire.** -/
theorem Record.vacAdd_contentNone (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) (hR : fm.right = none) (hE : Record.ExpOK Cat K (r.vacTrack₃ ops i N fm fm₂))
    (hmap : fm.map < r.exprs.length) :
    ∃ (xU : CExpr Pd.R.signature) (oU cU : ℕ → ℕ),
      Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)) =
        .comp xU (.comp (.cup (Cat.flatAddr (r.vacTrack₃ ops i N fm fm₂).program r.program.length, false))
          (.tensor (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) fm.map)
            (.identity (Cat.flatAddr (r.vacTrack₃ ops i N fm fm₂).program (r.vacTrees i (K.wire N)).program.length, false)))) ∧
      GatherShape (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) xU 0 0 oU cU := by
  set R := r.vacTrack₃ ops i N fm fm₂ with hRdef
  set n := r.exprs.length with hn
  have e : ∀ k (hk : k < 6), R.exprs[n + k]? =
      (vacDiskNodes ops ops.unitTag n fm.map r.program.length (r.vacTrees i (K.wire N)).program.length
        ((r.vacTrees i (K.wire N)).program.length + 1) fm.right)[k]? := fun k hk =>
    Record.vacAdd_diskNode ops C hfm hL (by rw [hR]; simpa [vacDiskNodes] using hk)
  rw [hR] at e
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  have e4 := e 4 (by omega); have e5 := e 5 (by omega)
  simp only [vacDiskNodes, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4 e5
  obtain ⟨k', hk', hX⟩ := Record.vacDisk_expandNone hE e0 e1 e2 e3 e4 e5 hmap
  have h0 : (Cat.flatW (legWord R.program [])).length = 0 := by simp [legWord, PlusCatalogue.flatW]
  have gU := gatherShape_fixed R.program (n + 4) _ _ _ hk'
  rw [h0] at gU
  refine ⟨_, _, _, ?_, gU⟩
  rw [Record.vacAdd_contentD ops C hfm, hR]
  exact hX

omit C in
/-- The node of the rotated form of the face beyond is an expression of the rotation. -/
theorem Record.vacAdd_rotNode_lt (hF : r.FormsSound K Kt) (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂)).2.node <
      (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂)).1.exprs.length := by
  by_cases hY : (r.vacSplit i (K.wire N)).1 = []
  · have e : vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂) = (r.vacDiskRec ops i N fm, fm₂) := by
      unfold vacRotStep; rw [if_pos hY]
    rw [e]
    obtain ⟨hm₂, hn₂⟩ := vac_formOfNode_mem hfm₂
    obtain ⟨hnl, -⟩ := ((formsSound_iff K Kt r).mp hF).1 fm₂ hm₂
    obtain ⟨-, he, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
    show fm₂.node < (vacDiskStep _ _ _ _ _ _).exprs.length
    rw [he, List.length_append]
    have : (r.vacTrees i (K.wire N)).exprs = r.exprs := rfl
    rw [this]; omega
  · rw [vacRotStep_eq ops r hY]
    simp [rotateForm, Record.pushExprs_exprs, rotateNodes, Record.vacPushWords]

include C in
/-- **The content of the face beyond after the addition**: the content after the first rotation beside the base vector
of `N`, a box with one output leg. -/
theorem Record.vacAdd_contentB (hF : r.FormsSound K Kt)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hE : Record.ExpOK Cat K (r.vacTrack₃ ops i N fm fm₂)) (hM1 : (Cat.wl (K.wire N)).length = 1) :
    ∃ (Bx : CExpr Pd.R.signature) (oN cN : ℕ → ℕ),
      Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂)
          (Record.faceContent (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx (r.graph.vacKb i))) =
        .tensor (Record.nodeTagged Cat K (r.vacTrack₃ ops i N fm fm₂) (r.vacC₁ ops i N fm fm₂)) Bx ∧
      GatherShape (Cat.plusProgram (r.vacTrack₃ ops i N fm fm₂).program) Bx 0 1 oN cN ∧
      ∃ m, cN 0 = legCode m 0 0 ∧ (r.vacTrack₃ ops i N fm fm₂).exprs[m]? = some (.fixed (ops.baseTag N) [] [r.program.length]) ∧
        ∃ k', Cat.fixed (ops.baseTag N) (legWord (r.vacTrack₃ ops i N fm fm₂).program [])
          (legWord (r.vacTrack₃ ops i N fm fm₂).program [r.program.length]) = some k' := by
  set R := r.vacTrack₃ ops i N fm fm₂ with hRdef
  set rf := vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂) with hrf
  set m := rf.1.exprs.length with hm
  obtain ⟨he, hp, -, -, h2⟩ := vacJuxtStep_eq ops N r.program.length rf
  have hne : r.vacFaceIdx (r.graph.vacKb i) ≠ r.vacFaceIdx i := fun h => C.site.ne h.symm
  have hcB : Record.faceContent R (r.vacFaceIdx (r.graph.vacKb i)) = m + 6 := by
    unfold Record.faceContent
    rw [Record.vacTrack₃_face ops C.site.fj_lt]
    unfold Record.vacFace₃; rw [if_neg hne, if_pos rfl]
    show (vacJuxtStep ops N r.program.length rf).2.node = _
    rw [h2]
  have hext : (vacJuxtStep ops N r.program.length rf).1.Extends (r.vacFull ops i) := by
    rw [vacFull_eq ops hfm hL hfm₂]
    unfold vacBeyondStep
    exact ((vacExt_rotStep ops r _ _).vacTrans (vacExt_setContent _ _ _)).vacTrans (vacExt_setForm _ _ _)
  obtain ⟨new, hnew⟩ := hext.exprs
  have hJ : ∀ k (hk : k < 7), R.exprs[m + k]? =
      (vacJuxtNodes ops N r.program.length m rf.1.program.length rf.2)[k]? := by
    intro k hk
    rw [Record.vacTrack₃_exprs, hnew, he, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [vacJuxtNodes, juxtNodes]; omega)]
  have j0 := hJ 0 (by omega)
  have j6 := hJ 6 (by omega)
  simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Nat.add_zero] at j0 j6
  have hc₁ : rf.2.node < m := Record.vacAdd_rotNode_lt ops hF hfm₂
  have hC₁ : r.vacC₁ ops i N fm fm₂ = rf.2.node := by
    unfold Record.vacC₁
    split_ifs with hY
    · rw [hrf]; unfold vacRotStep; rw [if_pos hY]
    · rfl
  have hm6 : m + 6 < R.exprs.length := (List.getElem?_eq_some_iff.mp j6).1
  obtain ⟨sβ, tβ, hlβ, -⟩ := hE.typed m (by omega)
  obtain ⟨s₁, t₁, hl₁, -⟩ := hE.typed rf.2.node (by omega)
  obtain ⟨k', hk', xβ⟩ := plusAt_fixed_shape j0 (hE.plusAt hlβ)
  have hj6 : R.exprs[m + 6] = .juxt rf.2.node m := (List.getElem?_eq_some_iff.mp j6).2
  have hP := PlusCatalogue.plusFrom_juxt Cat R.program (Cat.legTag R.program) K (R.exprLegs K) R.exprs hm6 hj6
    (by omega) (by omega)
  have hx₁ := hE.plusAt hl₁
  have hxβ := hE.plusAt hlβ
  unfold Record.plusAt at hx₁ hxβ
  rw [hx₁, hxβ] at hP
  simp only [Option.bind_some, Option.map_some] at hP
  have hw : R.program.word r.program.length = [K.wire N] := by
    obtain ⟨-, h2', -⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
    exact h2'
  have hu : (Cat.flatW (legWord R.program [r.program.length])).length = 1 := by
    have hlw : legWord R.program [r.program.length] = [K.wire N] := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hw
    rw [hlw]; simpa [PlusCatalogue.flatW] using hM1
  have h0 : (Cat.flatW (legWord R.program [])).length = 0 := by simp [legWord, PlusCatalogue.flatW]
  have gB := gatherShape_fixed R.program m _ _ _ hk'
  rw [h0, hu] at gB
  refine ⟨_, _, _, ?_, gB, m, by simp, j0, k', hk'⟩
  rw [hcB, hC₁]
  have := nodeTagged_eq_of_plusAt (Cat := Cat) (K := K) (R := R) (j := m + 6)
    (x := .tensor (Record.nodeTagged Cat K R rf.2.node) (Cat.wrapOcc R.program (Cat.legTag R.program m 0) k'
      (Cat.flatW (legWord R.program [])) (Cat.flatW (legWord R.program [r.program.length]))))
    (by unfold Record.plusAt; rw [hP, xβ])
  exact this

/-- **The two records of the addition have the facts of the expansion.** -/
theorem Record.vacAdd_expOK (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    Record.ExpOK Cat K (r.vacTrackY₁ ops i N fm fm₂) ∧ Record.ExpOK Cat K (r.vacTrack₃ ops i N fm fm₂) := by
  have hp : (r.vacTrack₃ ops i N fm fm₂).program = (r.vacTrackY₁ ops i N fm fm₂).program := by
    rw [Record.vacTrack₃_program, Record.vacTrackY₁_program]
  have he : (r.vacTrack₃ ops i N fm fm₂).exprs = (r.vacTrackY₁ ops i N fm fm₂).exprs := by
    rw [Record.vacTrack₃_exprs, Record.vacTrackY₁_exprs]
  refine ⟨⟨hWL _, hOW _, F₂.typed, F₂.covered⟩, ⟨hWL _, hOW _, wellTyped_congr_wlp hp he F₂.typed, ?_⟩⟩
  intro e hm
  rw [hp]; exact F₂.covered e (by rw [← he]; exact hm)

end Content

end SymPlGH.Paper.Section14Record
