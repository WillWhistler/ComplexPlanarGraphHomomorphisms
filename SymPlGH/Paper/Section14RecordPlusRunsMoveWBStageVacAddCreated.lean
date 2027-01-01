module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddLegs

/-!
# The created runs of the addition of the vacuum step (Theorem 14.10, Lemma 14.40)

The letters of the source of the map of the disk are those of the right wire and of `M`
(`Record.vacAdd_srcLetters`). The created letters of the addition lie on runs with two ends, and on one start when
an end is auxiliary (`Record.vacAdd_createdSome`, `Record.vacAdd_createdNone`): the runs of the box legs of the head
and of the base vector of `N` are those of `AddOuter`, with the legs of the boxes as its ends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Created

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The letters of the source of the map of the disk.** -/
theorem Record.vacAdd_srcLetters (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hE : Record.ExpOK Cat K (r.vacTrackY₁ ops i N fm fm₂)) {sa ta : List Item}
    (hl : (r.vacTrackY₁ ops i N fm fm₂).exprLegs K fm.map = some (sa, ta)) :
    itemsWord (r.vacTrackY₁ ops i N fm fm₂).program sa = fm.right.toList.map K.wire ++ [K.wire N] := by
  have hS := C.stage
  obtain ⟨hmem, -⟩ := vac_formOfNode_mem hfm
  obtain ⟨hf, hR, hLb, -⟩ := vac_formParts hS hF hmem
  obtain ⟨-, hml, hsrc, -⟩ := hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hext : r.Extends (r.vacTrackY₁ ops i N fm fm₂) := by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := hEF
    exact ⟨⟨m1, by rw [Record.vacTrackY₁_program]; exact h1⟩, ⟨m2, by rw [Record.vacTrackY₁_exprs]; exact h2⟩⟩
  have hm : fm.map < (r.vacTrackY₁ ops i N fm fm₂).exprs.length := Record.exprLegs_lt hl
  obtain ⟨sa', ta', hl', hs', -⟩ := hE.typed fm.map hm
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl')
  rw [hs', nodeValue_extend hK hext hS.backward hS.exprsBelow fm.map hml, hsrc]
  have hNb : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  rcases hr : fm.right with _ | b
  · simp [RecordKit.baseOf, hL, NVal.tensor, NVal.unit, ops.base_tgt false N hNb]
  · have hb : K.bank true (K.wire b) := hR b hr
    simp [RecordKit.baseOf, hL, NVal.tensor, ops.base_tgt true b hb, ops.base_tgt false N hNb]

/-- **The created runs of an addition**: the created letters lie on runs with two ends, and on one start when an
end is auxiliary. -/
def Record.AddRuns (s₃ : Record) (New : WPos → Prop) : Prop :=
  (∀ x, Record.WLetter Cat K s₃ x → New x → Record.TwoEnds Cat K s₃ x) ∧
  (∀ x, Record.WLetter Cat K s₃ x → New x →
    ((∃ f y, f < s₃.faces.length ∧ Record.WAuxEnd Cat K s₃ f y ∧ Record.WLinked Cat K s₃ x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat s₃ κ k ∧ Record.WLinked Cat K s₃ x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < s₃.faces.length ∧ Record.WStart Cat K s₃ f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat s₃ κ k)) ∧ Record.WLinked Cat K s₃ x a)

include C in
/-- **The created runs of the addition, with the right wire.** -/
theorem Record.vacAdd_createdSome (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hinj : Cat.LettersApart)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hw1 : ∀ b s, K.bank s (K.wire b) → (Cat.wl (K.wire b)).length = 1)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    {b : ℕ} (hRb : fm.right = some b)
    (hP : PlusInv Cat K r) (hR₂ : PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    ∃ (βD φD : ℕ × ℕ → ℕ × ℕ) (ND NewC NB : ℕ × ℕ → Prop) (uD uB : ℕ × ℕ),
      Record.AddShape Cat K (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)
        (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) r.program.length βD φD id id ND NewC NB (fun _ => False) uD uB
        (Record.legsAgree Cat K (r.vacTrackY₁ ops i N fm fm₂)) Eq ∧
      Record.AddRuns (Cat := Cat) (K := K) (r.vacTrack₃ ops i N fm fm₂)
        (Record.addNew (r.vacFaceIdx i) (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) ND NB) := by
  have hS := C.stage
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  obtain ⟨hE₂, hE₃⟩ := Record.vacAdd_expOK ops hWL hOW F₂
  have hp : s₃.program = s₂.program := by rw [hs₃, hs₂, Record.vacTrack₃_program, Record.vacTrackY₁_program]
  have he : s₃.exprs = s₂.exprs := by rw [hs₃, hs₂, Record.vacTrack₃_exprs, Record.vacTrackY₁_exprs]
  have hT : Record.nodeTagged Cat K s₃ = Record.nodeTagged Cat K s₂ := nodeTagged_congr hp he
  have hW : Cat.plusProgram s₃.program = Cat.plusProgram s₂.program := by rw [hp]
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hnl, hml, -⟩ := ((formsSound_iff K Kt r).mp hF).1 fm hmem
  obtain ⟨-, hR, hLb, -⟩ := vac_formParts hS hF hmem
  have hbR : K.bank true (K.wire b) := hR b hRb
  have hNb : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩ :=
    Record.vacAdd_formRunsX ops C hF hK hdim PL hrot M hbl hvac hCat hNew htr hSp hfm hL hfm₂ hP hR₂ F₂
  -- the disk
  set n := r.exprs.length with hn
  have e : ∀ k (hk : k < 8), s₃.exprs[n + k]? =
      (vacDiskNodes ops ops.unitTag n fm.map r.program.length (r.vacTrees i (K.wire N)).program.length
        ((r.vacTrees i (K.wire N)).program.length + 1) fm.right)[k]? := fun k hk =>
    Record.vacAdd_diskNode ops C hfm hL (by rw [hRb]; simpa [vacDiskNodes] using hk)
  rw [hRb] at e
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  have e4 := e 4 (by omega); have e5 := e 5 (by omega); have e6 := e 6 (by omega); have e7 := e 7 (by omega)
  simp only [vacDiskNodes, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4 e5 e6 e7
  obtain ⟨k, k', hk, hk', hX⟩ := Record.vacDisk_expand hE₃ e0 e1 e2 e3 e4 e5 e6 e7 hml
  obtain ⟨-, hwN, -, -, h5⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
  obtain ⟨-, hBw⟩ := h5 b hRb
  obtain ⟨ab, hab⟩ := List.length_eq_one_iff.mp (hw1 b true hbR)
  obtain ⟨aM, haM⟩ := List.length_eq_one_iff.mp (hw1 N false hNb)
  have hlw : legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1] = [K.wire b] := by
    simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hBw
  have hu' : Cat.flatW (legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1]) = [ab] := by
    rw [hlw]; simp [PlusCatalogue.flatW, hab]
  have hu : (Cat.flatW (legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1])).length = 1 := by
    rw [hu']; rfl
  have h0' : Cat.flatW (legWord s₃.program []) = [] := by simp [legWord, PlusCatalogue.flatW]
  have h0 : (Cat.flatW (legWord s₃.program [])).length = 0 := by rw [h0']; rfl
  have gH := gatherShape_fixed s₃.program n _ _ _ hk
  have gB := gatherShape_fixed s₃.program (n + 6) _ _ _ hk'
  rw [hu] at gH
  rw [h0, hu] at gB
  obtain ⟨hwA, hwI⟩ := Record.vacAdd_portOne ops C (fm₂ := fm₂) hfm hL (hw1 N false hNb)
  obtain ⟨Bx, oN, cN, hBc, gBx, m, hcN, em, k₂, hk₂⟩ :=
    Record.vacAdd_contentB ops C hF hfm hL hfm₂ hE₃ (hw1 N false hNb)
  have hD := hX
  rw [← show vacDiskNode n (some b) = n + 7 from rfl, ← hRb, ← Record.vacAdd_contentD ops C (fm₂ := fm₂) (N := N) hfm] at hD
  have hM1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1 := by
    unfold Record.itemLen
    rw [← Record.vacTrack₃_program ops (N := N) (fm := fm) (fm₂ := fm₂), hwN]
    simp [PlusCatalogue.flatW, haM]
  have hsh := Record.vacAdd_addShape ops C hF hWL hOW hfm hL hfm₂ F₂ hM1 X hD hwI hBc gBx
  refine ⟨_, _, _, _, _, _, _, hsh, ?_⟩
  -- the program of the record after the first rotation
  have hJ3 : Record.nodeTagged Cat K s₃ fm.map = Record.nodeTagged Cat K s₂ fm.map := congrFun hT _
  rw [hJ3] at hD
  obtain ⟨hA, hSm, -⟩ := vacDisk_head (xj := Record.nodeTagged Cat K s₂ fm.map)
    (wI := (Cat.flatAddr s₃.program (r.vacTrees i (K.wire N)).program.length, false)) gB gH hwA
  rw [hW] at hA hSm hwI
  have hfj := C.site.fj_lt
  have hc₂B : Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)) = r.vacC₁ ops i N fm fm₂ := by
    unfold Record.faceContent; rw [hs₂, Record.vacTrackY₁_face ops hfj hnode₂, if_pos rfl]
  have hYe : Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i))) =
      .tensor (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))) Bx := by
    rw [hBc, hc₂B, hT]
  rw [hW] at gBx
  -- the letters of the source of the map
  have hm₂ : fm.map < s₂.exprs.length := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
    obtain ⟨-, ⟨m2, h2⟩⟩ := hEF
    rw [hs₂, Record.vacTrackY₁_exprs, h2, List.length_append]; omega
  obtain ⟨sa, ta, hl, hsv, -⟩ := hE₂.typed fm.map hm₂
  have hsw := Record.vacAdd_srcLetters ops C hF hK hdim PL hrot M hbl hvac hfm hL hfm₂ hE₂ hl
  rw [hRb] at hsw
  have hflat : Cat.flatW (itemsWord s₂.program sa) = [ab, aM] := by
    rw [hsw]; simp [PlusCatalogue.flatW, hab, haM]
  have hJlen : (runSrc (Cat.plusProgram s₂.program) (Record.nodeTagged Cat K s₂ fm.map) 0).length =
      ((runTgt (Cat.plusProgram s₂.program) (Cat.wrapOcc s₃.program (Cat.legTag s₃.program n 0) k
        (Cat.flatW (legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1]))
        (Cat.flatW (legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1]))) 0).map
          (shiftLB (leafCount (Cat.wrapOcc s₃.program (Cat.legTag s₃.program (n + 6) 0) k'
            (Cat.flatW (legWord s₃.program [])) (Cat.flatW (legWord s₃.program
              [(r.vacTrees i (K.wire N)).program.length + 1])))))).length + 1 := by
    rw [runSrc_length_value hE₂ hm₂, ← hsv, hflat, List.length_map, ← hW, gH.tgtLen]; rfl
  have H := hsh.embedNew hD hSm hA hwI hJlen (fun _ => Iff.rfl) X.newTgtM
  have S := addSrcEnds_of_formSrcEnds hE₂ hl (Record.formSrcEnds_of_formRunsX hinj htr hE₂ hl X)
  -- the legs of the boxes
  have hfD : r.vacFaceIdx i < s₃.faces.length := by rw [hs₃, Record.vacTrack₃_length]; exact C.site.fi_lt
  have hfB : r.vacFaceIdx (r.graph.vacKb i) < s₃.faces.length := by rw [hs₃, Record.vacTrack₃_length]; exact hfj
  have legF : ∀ {f : ℕ}, f < s₃.faces.length → ∀ {e : ℕ × ℕ × (ℕ × Bool)},
      e ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ f)) → ∀ {i' o : ℕ} {u v : Word} {a : Letter},
      e.2.1 = legCode i' 0 o → Record.legWords Cat K s₃ i' 0 = some (u, v) → (u ++ v)[o]? = some a →
      (Record.AuxAt Cat K s₃ (.content f (e.1, 0)) ↔ Cat.isColour a = false) ∧
      (Record.StartAt Cat K s₃ (.content f (e.1, 0)) ↔
        ((if o < u.length then a.2 else !a.2) = true ∧ Cat.isColour a = false)) := by
    intro f hf e he i' o u v a hc hlw ha
    rw [Record.auxAt_marker_iff hf he, Record.startAt_marker_iff hf he]
    unfold Record.markerAux Record.runStarts
    rw [hc, legOfCode_legCode]
    simp only
    rw [Record.fixed_legAux hlw ha, Record.fixed_legLeaving hlw ha]
    simp [Bool.and_eq_true]
  have lwH : Record.legWords Cat K s₃ n 0 = some ([ab], [ab]) := by
    rw [Record.fixed_legWords (Or.inr e0) hk, hu']
  have lwB : Record.legWords Cat K s₃ (n + 6) 0 = some ([], [ab]) := by
    rw [Record.fixed_legWords (Or.inl e6) hk', h0', hu']
  have hlwA : legWord s₃.program [r.program.length] = [K.wire N] := by
    simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hwN
  have lwN : Record.legWords Cat K s₃ m 0 = some ([], [aM]) := by
    rw [Record.fixed_legWords (Or.inl em) hk₂, h0', hlwA]; simp [PlusCatalogue.flatW, haM]
  -- the markers
  obtain ⟨eB, heB, h1B, h2B⟩ := gB.mkO 0 (by omega)
  obtain ⟨eHi, heHi, h1Hi⟩ := gH.mkI 0 (by omega)
  obtain ⟨eHo, heHo, h1Ho, h2Ho⟩ := gH.mkO 0 (by omega)
  obtain ⟨eN, heN, h1N, h2N⟩ := gBx.mkO 0 (by omega)
  have cHi : eHi.2.1 = legCode n 0 0 := by
    rcases wrapOcc_marker_codeAdd s₃.program n k _ _ heHi with ⟨-, hc⟩ | ⟨hc, -⟩
    · rw [hc, h1Hi]
    · rw [h1Hi, hu] at hc; omega
  have heBE : eB ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx i))) := by
    rw [hD]; exact mem_markers_comp.mpr (.inl heB)
  have hxH : ∀ e ∈ markers (Cat.wrapOcc s₃.program (Cat.legTag s₃.program n 0) k
      (Cat.flatW (legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1]))
      (Cat.flatW (legWord s₃.program [(r.vacTrees i (K.wire N)).program.length + 1]))),
      (e.1 + leafCount (Cat.wrapOcc s₃.program (Cat.legTag s₃.program (n + 6) 0) k'
        (Cat.flatW (legWord s₃.program [])) (Cat.flatW (legWord s₃.program
          [(r.vacTrees i (K.wire N)).program.length + 1]))), e.2) ∈
        markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx i))) := by
    intro e he'
    rw [hD]
    refine mem_markers_comp.mpr (.inr ⟨e, mem_markers_comp.mpr (.inl ?_), rfl⟩)
    rw [markers_tensor]; exact List.mem_append_left _ he'
  have heNE : (eN.1 + leafCount (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))),
      eN.2) ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)))) := by
    rw [hYe, markers_tensor]; exact List.mem_append_right _ (List.mem_map.mpr ⟨eN, heN, rfl⟩)
  have hsrc0 : srcLetters Cat s₂.program sa 0 = ab := by simp [srcLetters, hflat]
  have hsrc1 : srcLetters Cat s₂.program sa 1 = aM := by simp [srcLetters, hflat]
  have LB := legF hfD heBE (by rw [h2B]) lwB (o := 0) (a := ab) (by simp)
  have LHi := legF hfD (hxH eHi heHi) (by rw [cHi]) lwH (o := 0) (a := ab) (by simp)
  have LHo := legF hfD (hxH eHo heHo) (by rw [h2Ho]) lwH (o := 1 + 0) (a := ab) (by simp)
  have LN := legF hfB heNE (by rw [h2N, hcN]) lwN (o := 0) (a := aM) (by simp)
  have hk2 : (runSrc (Cat.plusProgram s₂.program) (Record.nodeTagged Cat K s₂ fm.map) 0).length = 2 := by
    rw [runSrc_length_value hE₂ hm₂, ← hsv, hflat]; rfl
  have O := hsh.addOuter hD hSm hA hwI hJlen (fun _ => Iff.rfl) hYe gBx (fun _ => Iff.rfl)
    (srcL := srcLetters Cat s₂.program sa)
    (fun x j _ _ _ hax => by
      try simp only at hax ⊢
      have e1 : (0 + 2 + 0 : ℕ) = eB.1 := h1B.symm
      have e2 : leafCount (Cat.wrapOcc s₃.program (Cat.legTag s₃.program (n + 6) 0) k'
          (Cat.flatW (legWord s₃.program [])) (Cat.flatW (legWord s₃.program
            [(r.vacTrees i (K.wire N)).program.length + 1]))) = eHi.1 + leafCount (Cat.wrapOcc s₃.program
          (Cat.legTag s₃.program (n + 6) 0) k' (Cat.flatW (legWord s₃.program [])) (Cat.flatW (legWord s₃.program
            [(r.vacTrees i (K.wire N)).program.length + 1]))) := by rw [h1Hi]; simp
      rw [e1, e2] at hax ⊢
      rw [LB.1, LHi.1] at hax
      have hcol : Cat.isColour ab = false := by rcases hax with h | h <;> exact h
      rw [LB.2, LHi.2]
      simp only [List.length_nil, List.length_singleton, Nat.lt_irrefl, ite_false, Nat.zero_lt_one, ite_true, hcol,
        and_true]
      cases ab.2 <;> simp)
    (fun k hk => by
      rw [hk2] at hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [hsrc0]; simp only [addOEnd, List.length_map]
        rw [if_pos (by rw [← hW, gH.tgtLen]; omega)]
        convert LHo.1 using 4
        rw [h1Ho]; omega
      · rw [hsrc1]; simp only [addOEnd, List.length_map]
        rw [if_neg (by rw [← hW, gH.tgtLen]; omega)]
        convert LN.1 using 4
        rw [h1N]; omega)
    (fun k hk => by
      rw [hk2] at hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [hsrc0]; simp only [addOEnd, List.length_map]
        rw [if_pos (by rw [← hW, gH.tgtLen]; omega)]
        have h := LHo.2
        simp only [List.length_singleton, Nat.lt_irrefl, ite_false, Bool.not_eq_true'] at h
        convert h using 4
        rw [h1Ho]; omega
      · rw [hsrc1]; simp only [addOEnd, List.length_map]
        rw [if_neg (by rw [← hW, gH.tgtLen]; omega)]
        have h := LN.2
        simp only [List.length_nil, Nat.lt_irrefl, ite_false, Bool.not_eq_true'] at h
        convert h using 4
        rw [h1N]; omega)
  exact ⟨fun x hx hn => H.newArcs X O x hx hn, fun x hx hn ha => H.newStarts X O S x hx hn ha⟩





include C in
/-- **The created runs of the addition, without the right wire.** -/
theorem Record.vacAdd_createdNone (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hinj : Cat.LettersApart)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hw1 : ∀ b s, K.bank s (K.wire b) → (Cat.wl (K.wire b)).length = 1)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hRb : fm.right = none)
    (hP : PlusInv Cat K r) (hR₂ : PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    ∃ (βD φD : ℕ × ℕ → ℕ × ℕ) (ND NewC NB : ℕ × ℕ → Prop) (uD uB : ℕ × ℕ),
      Record.AddShape Cat K (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)
        (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) r.program.length βD φD id id ND NewC NB (fun _ => False) uD uB
        (Record.legsAgree Cat K (r.vacTrackY₁ ops i N fm fm₂)) Eq ∧
      Record.AddRuns (Cat := Cat) (K := K) (r.vacTrack₃ ops i N fm fm₂)
        (Record.addNew (r.vacFaceIdx i) (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) ND NB) := by
  have hS := C.stage
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  obtain ⟨hE₂, hE₃⟩ := Record.vacAdd_expOK ops hWL hOW F₂
  have hp : s₃.program = s₂.program := by rw [hs₃, hs₂, Record.vacTrack₃_program, Record.vacTrackY₁_program]
  have he : s₃.exprs = s₂.exprs := by rw [hs₃, hs₂, Record.vacTrack₃_exprs, Record.vacTrackY₁_exprs]
  have hT : Record.nodeTagged Cat K s₃ = Record.nodeTagged Cat K s₂ := nodeTagged_congr hp he
  have hW : Cat.plusProgram s₃.program = Cat.plusProgram s₂.program := by rw [hp]
  obtain ⟨hmem, hnode⟩ := vac_formOfNode_mem hfm
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hnl, hml, -⟩ := ((formsSound_iff K Kt r).mp hF).1 fm hmem
  obtain ⟨-, hR, hLb, -⟩ := vac_formParts hS hF hmem
  have hNb : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, X⟩ :=
    Record.vacAdd_formRunsX ops C hF hK hdim PL hrot M hbl hvac hCat hNew htr hSp hfm hL hfm₂ hP hR₂ F₂
  set n := r.exprs.length with hn
  have e : ∀ k (hk : k < 6), s₃.exprs[n + k]? =
      (vacDiskNodes ops ops.unitTag n fm.map r.program.length (r.vacTrees i (K.wire N)).program.length
        ((r.vacTrees i (K.wire N)).program.length + 1) fm.right)[k]? := fun k hk =>
    Record.vacAdd_diskNode ops C hfm hL (by rw [hRb]; simpa [vacDiskNodes] using hk)
  rw [hRb] at e
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  have e4 := e 4 (by omega); have e5 := e 5 (by omega)
  simp only [vacDiskNodes, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4 e5
  obtain ⟨k', hk', hX⟩ := Record.vacDisk_expandNone hE₃ e0 e1 e2 e3 e4 e5 hml
  obtain ⟨-, hwN, -, -, -⟩ := Record.vacAdd_words ops C (fm₂ := fm₂) hfm hL
  obtain ⟨aM, haM⟩ := List.length_eq_one_iff.mp (hw1 N false hNb)
  have h0' : Cat.flatW (legWord s₃.program []) = [] := by simp [legWord, PlusCatalogue.flatW]
  have h0 : (Cat.flatW (legWord s₃.program [])).length = 0 := by rw [h0']; rfl
  have gU := gatherShape_fixed s₃.program (n + 4) _ _ _ hk'
  rw [h0] at gU
  obtain ⟨hwA, hwI⟩ := Record.vacAdd_portOne ops C (fm₂ := fm₂) hfm hL (hw1 N false hNb)
  obtain ⟨Bx, oN, cN, hBc, gBx, m, hcN, em, k₂, hk₂⟩ :=
    Record.vacAdd_contentB ops C hF hfm hL hfm₂ hE₃ (hw1 N false hNb)
  have hD := hX
  rw [← show vacDiskNode n none = n + 5 from rfl, ← hRb, ← Record.vacAdd_contentD ops C (fm₂ := fm₂) (N := N) hfm] at hD
  have hM1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1 := by
    unfold Record.itemLen
    rw [← Record.vacTrack₃_program ops (N := N) (fm := fm) (fm₂ := fm₂), hwN]
    simp [PlusCatalogue.flatW, haM]
  have hsh := Record.vacAdd_addShape ops C hF hWL hOW hfm hL hfm₂ F₂ hM1 X hD hwI hBc gBx
  refine ⟨_, _, _, _, _, _, _, hsh, ?_⟩
  have hJ3 : Record.nodeTagged Cat K s₃ fm.map = Record.nodeTagged Cat K s₂ fm.map := congrFun hT _
  rw [hJ3] at hD
  obtain ⟨hA, hSm, -⟩ := vacDisk_headNone (xj := Record.nodeTagged Cat K s₂ fm.map)
    (wI := (Cat.flatAddr s₃.program (r.vacTrees i (K.wire N)).program.length, false)) gU hwA
  rw [hW] at hA hSm hwI
  have hfj := C.site.fj_lt
  have hc₂B : Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)) = r.vacC₁ ops i N fm fm₂ := by
    unfold Record.faceContent; rw [hs₂, Record.vacTrackY₁_face ops hfj hnode₂, if_pos rfl]
  have hYe : Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i))) =
      .tensor (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))) Bx := by
    rw [hBc, hc₂B, hT]
  rw [hW] at gBx
  have hm₂ : fm.map < s₂.exprs.length := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
    obtain ⟨-, ⟨m2, h2⟩⟩ := hEF
    rw [hs₂, Record.vacTrackY₁_exprs, h2, List.length_append]; omega
  obtain ⟨sa, ta, hl, hsv, -⟩ := hE₂.typed fm.map hm₂
  have hsw := Record.vacAdd_srcLetters ops C hF hK hdim PL hrot M hbl hvac hfm hL hfm₂ hE₂ hl
  rw [hRb] at hsw
  have hflat : Cat.flatW (itemsWord s₂.program sa) = [aM] := by
    rw [hsw]; simp [PlusCatalogue.flatW, haM]
  have hJlen : (runSrc (Cat.plusProgram s₂.program) (Record.nodeTagged Cat K s₂ fm.map) 0).length =
      ([] : List ((ℕ × ℕ) × Bool)).length + 1 := by
    rw [runSrc_length_value hE₂ hm₂, ← hsv, hflat]; rfl
  have H := hsh.embedNew hD hSm hA hwI hJlen (fun _ => Iff.rfl) X.newTgtM
  have S := addSrcEnds_of_formSrcEnds hE₂ hl (Record.formSrcEnds_of_formRunsX hinj htr hE₂ hl X)
  have hfB : r.vacFaceIdx (r.graph.vacKb i) < s₃.faces.length := by rw [hs₃, Record.vacTrack₃_length]; exact hfj
  have hlwA : legWord s₃.program [r.program.length] = [K.wire N] := by
    simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hwN
  have lwN : Record.legWords Cat K s₃ m 0 = some ([], [aM]) := by
    rw [Record.fixed_legWords (Or.inl em) hk₂, h0', hlwA]; simp [PlusCatalogue.flatW, haM]
  obtain ⟨eN, heN, h1N, h2N⟩ := gBx.mkO 0 (by omega)
  have heNE : (eN.1 + leafCount (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))),
      eN.2) ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)))) := by
    rw [hYe, markers_tensor]; exact List.mem_append_right _ (List.mem_map.mpr ⟨eN, heN, rfl⟩)
  have hsrc0 : srcLetters Cat s₂.program sa 0 = aM := by simp [srcLetters, hflat]
  have LNa : Record.AuxAt Cat K s₃ (.content (r.vacFaceIdx (r.graph.vacKb i)) ((eN.1 + leafCount
      (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))), eN.2).1, 0)) ↔
      Cat.isColour aM = false := by
    rw [Record.auxAt_marker_iff hfB heNE]
    unfold Record.markerAux; rw [h2N, hcN, legOfCode_legCode]; simp only
    rw [Record.fixed_legAux lwN (o := 0) (a := aM) (by simp)]; simp
  have LNs : Record.StartAt Cat K s₃ (.content (r.vacFaceIdx (r.graph.vacKb i)) ((eN.1 + leafCount
      (Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx (r.graph.vacKb i)))), eN.2).1, 0)) ↔
      (aM.2 = false ∧ Cat.isColour aM = false) := by
    rw [Record.startAt_marker_iff hfB heNE]
    unfold Record.runStarts; rw [h2N, hcN, legOfCode_legCode]; simp only
    rw [Record.fixed_legAux lwN (o := 0) (a := aM) (by simp), Record.fixed_legLeaving lwN (o := 0) (a := aM) (by simp)]
    simp [Bool.and_eq_true]
  have O := hsh.addOuter hD hSm hA hwI hJlen (fun _ => Iff.rfl) hYe gBx (fun _ => Iff.rfl)
    (srcL := srcLetters Cat s₂.program sa)
    (fun x j _ _ hlab _ => by
      exfalso
      cases x with
      | content f y =>
        revert hlab
        unfold addOLab addHeadLab
        dsimp only
        split_ifs <;> simp
      | side _ _ _ => simp [addOLab] at hlab)
    (fun k hk => by
      rw [hJlen] at hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rw [hsrc0]; simp only [addOEnd, List.length_nil, Nat.lt_irrefl, ite_false]
      convert LNa using 4
      rw [h1N]; omega)
    (fun k hk => by
      rw [hJlen] at hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rw [hsrc0]; simp only [addOEnd, List.length_nil, Nat.lt_irrefl, ite_false]
      convert LNs using 4
      rw [h1N]; omega)
  exact ⟨fun x hx hn => H.newArcs X O x hx hn, fun x hx hn ha => H.newStarts X O S x hx hn ha⟩

end Created

end SymPlGH.Paper.Section14Record
