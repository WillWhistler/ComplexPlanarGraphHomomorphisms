module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddRuns
public import SymPlGH.Paper.Section14RecordWiringSeriesOccs
public import SymPlGH.Paper.Section14RecordWiringSeriesWLPEmitOcc

/-!
# The addition of the vacuum step sends the old occurrences back (Lemma 14.39 (b))

The vacuum step adds a crossing `kM` by the letter `pM` with a wire (`Record.AddShape`): the new content of the first
face is an emitted vector, whose boxes carry no occurrence, whose cup and identity carry only `pM` and its dual `pD`,
and whose part `J` is the map of the stored form of the old content, its blocks going back to blocks of the old content
(`FormRunsX.block`); the second face gets a box beside its old content; the other faces and the old keys stay, and no
old node occurs at the sides of `kM`. So every occurrence of an old node other than `pM` and `pD` after the addition
has an occurrence of the same letter before it (`Record.AddShape.vacOccBack`, `Record.vacAdd_occBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Emit

variable {s : Record} {E B₀ H₀ J C : CExpr Pd.R.signature} {cl il oJ pM pD : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **An old node other than `pM` and `pD` occurs in the emitted vector only where it occurs in the old content.** -/
theorem vacAdd_occAny
    (hC : EmitOccCases (Cat.plusProgram s.program) E B₀ H₀ J cl il oJ (Cat.flatAddr s.program pM, false)
      (Cat.flatAddr s.program pD, false))
    (X : FormRunsX Cat K s J C back fwd bBack bFwd NewM NewC) (hFR : Cat.FlatReach)
    (hB : Backward s.program) (hpM : ∃ c o, s.program.getD pM .empty = .letter c o)
    (hpD : s.program.getD pD .empty = .dual pM) (hDl : pD < s.program.length)
    (hB₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) B₀ (Cat.flatAddr s.program q) B)
    (hH₀ : ∀ q < s.program.length, ∀ B, ¬ OccAt (Cat.plusProgram s.program) H₀ (Cat.flatAddr s.program q) B) :
    ∀ q < s.program.length, q ≠ pM → q ≠ pD → ¬ Record.SharedLeaf K s q → ∀ p x,
      OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y := by
  intro q hql hqM hqD hsh p x hx
  obtain ⟨hp, B, hB', rfl⟩ := (occLetter_iff _ _ _ _ _).mp hx
  have nMD := emit_noReach_occ_any (Cat := Cat) hFR hB hpM hpD hDl hql hqM hqD false
  rcases hC _ B hB' with ⟨B', h⟩ | ⟨B', h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · exact absurd h (hB₀ q hql B')
  · exact absurd h (hH₀ q hql B')
  · rw [nMD.1] at h; exact absurd h List.not_mem_nil
  · rw [nMD.2] at h; exact absurd h List.not_mem_nil
  · exact ⟨_, (occLetter_iff _ _ _ _ _).mpr ⟨hp, _, X.block q hql hsh _ h, rfl⟩⟩

end Emit

section Shape

variable {r R : Record} {fD fB kM pM pD : ℕ} {βD φD : ℕ × ℕ → ℕ × ℕ} {ND GD NB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A B₀ H₀ J C Y Bx : CExpr Pd.R.signature} {cl : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- **A crossing added with an emitted vector sends the old occurrences back**: every occurrence of the letter `p` of
an old node other than `pM` and `pD`, not shared, has an occurrence of the letter `p` of the node before. -/
theorem Record.AddShape.vacOccBack
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (D : VacDiskShape Cat K r R fD pM pD E A B₀ H₀ J cl)
    (X : FormRunsX Cat K r J C back fwd bBack bFwd NewM NewC)
    (hC : Record.nodeTagged Cat K r (Record.faceContent r fD) = C)
    (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
    (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)
    (hBx : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) Bx (Cat.flatAddr r.program q) B)
    (hFR : Cat.FlatReach) (hBk : Backward r.program) (hpM : ∃ c o, r.program.getD pM .empty = .letter c o)
    (hpD : r.program.getD pD .empty = .dual pM) (hDl : pD < r.program.length) :
    ∀ q < r.program.length, q ≠ pM → q ≠ pD → ¬ Record.SharedLeaf K r q → ∀ p x,
      Record.WOcc Cat K R q p x → ∃ y, Record.WOcc Cat K r q p y := by
  intro q hql hqM hqD hsh p x hx
  cases x with
  | content f y =>
    obtain ⟨hf, ho⟩ := hx
    have hf' : f < r.faces.length := by rw [← h.len]; exact hf
    rw [h.plusW, h.prog] at ho
    by_cases hfD : f = fD
    · subst hfD
      rw [D.content] at ho
      obtain ⟨y', hy'⟩ := vacAdd_occAny D.cases X hFR hBk hpM hpD hDl D.box₀ D.box₁ q hql hqM hqD hsh p y ho
      exact ⟨.content f y', hf', by rw [hC]; exact hy'⟩
    · by_cases hfB : f = fB
      · subst hfB
        rw [hYe] at ho
        obtain ⟨-, y', hy', -⟩ := vacAdd_occB (hBx q hql) ho
        exact ⟨.content f y', hf', by rw [hYo]; exact hy'⟩
      · rw [h.tag f hfD hfB] at ho
        exact ⟨.content f y, hf', ho⟩
  | side κ c k =>
    by_cases hκ : κ = kM
    · subst hκ
      exfalso
      obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hx
      have hp'M : p' = pM := by
        rcases hp' with hc | ⟨d, hd⟩
        · exact (h.crossM p').mp hc
        · exact absurd hd (h.freshR p' d)
      subst hp'M
      rw [h.prog, (emit_noReach_occ_any (Cat := Cat) hFR hBk hpM hpD hDl hql hqM hqD _).1] at hkd
      exact List.not_mem_nil hkd
    · exact ⟨.side κ c k, (h.wOcc_side_iff hκ).mp hx⟩

end Shape

section Cross

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

include C in
/-- **The addition with the right wire is a crossing added with a wire, and covers its faces.** -/
theorem Record.vacAdd_crossSomeOcc (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hinj : Cat.LettersApart)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hw1 : ∀ b s, K.bank s (K.wire b) → (Cat.wl (K.wire b)).length = 1) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    {b : ℕ} (hRb : fm.right = some b)
    (hP : PlusInv Cat K r) (hR₂ : PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    ∃ (βD φD : ℕ × ℕ → ℕ × ℕ) (ND NewC NB : ℕ × ℕ → Prop) (uD uB : ℕ × ℕ),
      Record.AddCross Cat K (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)
        (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) r.program.length βD φD id id ND NewC NB (fun _ => False) uD uB
        (Record.legsAgree Cat K (r.vacTrackY₁ ops i N fm fm₂)) Eq (fun q => q = r.program.length) ∧
      FaceCover Cat K (r.vacTrack₃ ops i N fm fm₂) ∧
      Record.OccBack Cat K r.program.length (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) := by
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
  obtain ⟨m, k₂, hcBm, j6m, em, hc₁m, hk₂, hBc⟩ := Record.vacAdd_beyondNodes ops C hF hfm hL hfm₂ hE₃
  have huN : (Cat.flatW (legWord s₃.program [r.program.length])).length = 1 := by
    have hlwN : legWord s₃.program [r.program.length] = [K.wire N] := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hwN
    rw [hlwN]; simpa [PlusCatalogue.flatW] using hw1 N false hNb
  obtain ⟨oN, cN, gBx, hcN⟩ : ∃ (oN cN : ℕ → ℕ), GatherShape (Cat.plusProgram s₃.program)
      (Cat.wrapOcc s₃.program (Cat.legTag s₃.program m 0) k₂ (Cat.flatW (legWord s₃.program []))
        (Cat.flatW (legWord s₃.program [r.program.length]))) 0 1 oN cN ∧ cN 0 = legCode m 0 0 := by
    have g := gatherShape_fixed s₃.program m _ _ _ hk₂
    rw [h0, huN] at g
    exact ⟨_, _, g, by simp⟩
  set Bx := Cat.wrapOcc s₃.program (Cat.legTag s₃.program m 0) k₂ (Cat.flatW (legWord s₃.program []))
    (Cat.flatW (legWord s₃.program [r.program.length])) with hBxdef
  have hD := hX
  rw [← show vacDiskNode n (some b) = n + 7 from rfl, ← hRb, ← Record.vacAdd_contentD ops C (fm₂ := fm₂) (N := N) hfm] at hD
  have hM1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1 := by
    unfold Record.itemLen
    rw [← Record.vacTrack₃_program ops (N := N) (fm := fm) (fm₂ := fm₂), hwN]
    simp [PlusCatalogue.flatW, haM]
  have hsh := Record.vacAdd_addShape ops C hF hWL hOW hfm hL hfm₂ F₂ hM1 X hD hwI hBc gBx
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
  -- the facts of the leaves, the chains, the codes and the cover
  have newArcs := fun x hx hn => H.newArcs X O x hx hn
  have newStarts := fun x hx hn ha => H.newStarts X O S x hx hn ha
  have hp₂F : s₂.program = (r.vacFull ops i).program := Record.vacTrackY₁_program ops
  obtain ⟨nA, nD, nDl, nAD⟩ := Record.vacAdd_nodes ops (r := r) (i := i) (N := N) (fm := fm) hfm hL
  have hpM : ∃ c o, s₂.program.getD r.program.length .empty = .letter c o := ⟨_, _, by rw [hp₂F]; exact nA⟩
  have hpD : s₂.program.getD (r.vacTrees i (K.wire N)).program.length .empty = .dual r.program.length := by
    rw [hp₂F]; exact nD
  have hDl : (r.vacTrees i (K.wire N)).program.length < s₂.program.length := by rw [hp₂F]; exact nDl
  have noM := (Record.vacAdd_absent ops C hF hK hdim PL hrot M hbl hvac hCat hNew hFC hFR hfm hL hfm₂ F₂
    (q := r.program.length) le_rfl (by rw [Record.vacTrackY₁_program]; omega)).2
  have noD := (Record.vacAdd_absent ops C hF hK hdim PL hrot M hbl hvac hCat hNew hFC hFR hfm hL hfm₂ F₂
    (q := (r.vacTrees i (K.wire N)).program.length) (by omega) hDl).2
  have hitems := Record.vacAdd_itemNodes ops C (N := N) (fm := fm) hmem₂ hnode₂
  have hfA : Cat.flatAddr s₃.program r.program.length = Cat.flatAddr s₂.program r.program.length := by rw [hp]
  have hfAd : Cat.flatAddr s₃.program (r.vacTrees i (K.wire N)).program.length =
      Cat.flatAddr s₂.program (r.vacTrees i (K.wire N)).program.length := by rw [hp]
  have hwA₂ : (portWordAt (Cat.plusProgram s₂.program) (Cat.flatAddr s₃.program r.program.length, false)).length = 1 := by
    rw [← hW]; exact hwA
  have hwI₂ : (portWordAt (Cat.plusProgram s₂.program)
      (Cat.flatAddr s₃.program (r.vacTrees i (K.wire N)).program.length, false)).length = 1 := hwI
  have hplM : Cat.plen s₂.program (Cat.flatAddr s₂.program r.program.length, false) = 1 := by
    show (portWordAt _ _).length = 1; rw [← hfA]; exact hwA₂
  have hplD : Cat.plen s₂.program (Cat.flatAddr s₂.program (r.vacTrees i (K.wire N)).program.length, false) = 1 := by
    show (portWordAt _ _).length = 1; rw [← hfAd]; exact hwI₂
  have hdual : Record.sideDual s₃ (r.vacKM i) 1 = false := by
    unfold Record.sideDual; rw [Record.vacAdd_lookupKM ops]; rfl
  have hBk₃ : Backward s₃.program := by rw [hp]; exact F₂.backward
  have boxF : ∀ (i₀ : ℕ) (k₀ : Fin Pd.R.signature.coupons) (w₁ w₂ : Word), ∀ q < s₂.program.length, ∀ B,
      ¬ OccAt (Cat.plusProgram s₂.program) (Cat.wrapOcc s₃.program (Cat.legTag s₃.program i₀ 0) k₀ (Cat.flatW w₁)
        (Cat.flatW w₂)) (Cat.flatAddr s₂.program q) B := by
    intro i₀ k₀ w₁ w₂ q hq B
    rw [← hp]
    exact wrapOcc_noOccAt hBk₃ hFR (by rw [hp]; exact hq) i₀ k₀ _ _ (vac_flatW_listed _) (vac_flatW_listed _) B
  have hC : Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx i)) = Record.nodeTagged Cat K s₂ fm.node := by
    unfold Record.faceContent; rw [hs₂, Record.vacAdd_faceD ops C, ← hnode]
  have hlegO : ∀ f, f ≠ r.vacFaceIdx i → f ≠ r.vacFaceIdx (r.graph.vacKb i) →
      s₃.exprLegs K (Record.faceContent s₃ f) = s₂.exprLegs K (Record.faceContent s₂ f) := by
    intro f h1 h2
    rw [Record.vacAdd_exprLegs₃ ops]
    congr 1
    unfold Record.faceContent
    by_cases hf : f < r.faces.length
    · obtain ⟨e3, e2⟩ := Record.vacAdd_faceOther ops C hf h1 h2 hnode₂
      rw [e3, e2]
    · rw [List.getD_eq_default _ _ (by rw [Record.vacTrack₃_length]; omega),
        List.getD_eq_default _ _ (by rw [Record.vacTrackY₁_length]; omega)]
  have hreadO : ∀ f, f ≠ r.vacFaceIdx i → f ≠ r.vacFaceIdx (r.graph.vacKb i) →
      (s₃.faces.getD f ([], [], 0)).2.1 = (s₂.faces.getD f ([], [], 0)).2.1 := by
    intro f h1 h2
    by_cases hf : f < r.faces.length
    · obtain ⟨e3, e2⟩ := Record.vacAdd_faceOther ops C hf h1 h2 hnode₂
      rw [e3, e2]
    · rw [List.getD_eq_default _ _ (by rw [Record.vacTrack₃_length]; omega),
        List.getD_eq_default _ _ (by rw [Record.vacTrackY₁_length]; omega)]
  have hlegD := Record.vacAdd_legsD ops C hF hK hdim PL hrot M hbl hvac hfm hL hfm₂
  have hlegB := Record.vacAdd_legsB ops C hF hfm hL hfm₂ hE₃
  -- the codes
  obtain ⟨-, -, -, -, -, hbF, -, -, -, -, -, hEF, -⟩ :=
    vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hback₂ : s₂.ExprsBackward := by
    unfold Record.ExprsBackward at hbF ⊢
    simp only [hs₂, Record.vacTrackY₁_exprs]; exact hbF
  have hext : r.Extends s₂ := by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := hEF
    exact ⟨⟨m1, by rw [hs₂, Record.vacTrackY₁_program]; exact h1⟩, ⟨m2, by rw [hs₂, Record.vacTrackY₁_exprs]; exact h2⟩⟩
  obtain ⟨b₀, f₀, bB₀, bF₀, nM₀, nC₀, H₀⟩ := hP.forms fm hmem _ C.site.fi_lt hnode.symm
  have hJinj := codes_lift hCat hK hS.growInv hP.covered hext hml H₀.codes
  have hJlt : ∀ e ∈ markers (Record.nodeTagged Cat K s₂ fm.map), (legOfCode e.2.1).1 < n := by
    intro e he
    have h1 := markers_code_reach htr F₂.covered _ e he
    have := below_le hback₂ _ _ hm₂ _ h1
    omega
  have hc₁lt : r.vacC₁ ops i N fm fm₂ < s₂.exprs.length := by
    have h6 : m + 6 < s₂.exprs.length := by rw [← he]; exact (List.getElem?_eq_some_iff.mp j6m).1
    omega
  have hinjB : ∀ e ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)))),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)))),
      e.2.1 = e'.2.1 → e = e' := by
    rw [hBc, hT]
    refine vacB_codes_inj (o := oN 0) (c := cN 0) ?_ (fun e he => ?_) (fun e he hc => ?_)
    · intro e he e' he' hc
      rw [← hc₂B] at he he'
      have hfj₂ : r.vacFaceIdx (r.graph.vacKb i) < s₂.faces.length := by rw [hs₂, Record.vacTrackY₁_length]; exact hfj
      exact (hR₂.codes _ _ e e' he he' hfj₂ hfj₂ hc).2
    · rcases gBx.marks e he with ⟨j, hj, -⟩ | ⟨j, hj, h1, h2⟩
      · omega
      · obtain rfl : j = 0 := by omega
        exact ⟨h1, h2⟩
    · rw [hcN] at hc
      have h1 := markers_code_reach htr F₂.covered _ e he
      have := below_le hback₂ _ _ hc₁lt _ h1
      rw [hc, legOfCode_legCode] at this
      simp only at this
      omega
  have hinjD : ∀ e ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx i))),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx i))),
      e.2.1 = e'.2.1 → e = e' := by
    rw [hD, h0']
    exact vacL_codes_inj (show n < n + 6 by omega) hJinj hJlt
  have codes := Record.vacAdd_codes₃ ops C hF hK hdim PL hrot M hbl hvac htr hfm hL hfm₂ hE₃.cov hR₂ hinjD hinjB
  have D := vacDiskShape_some (r := s₂) hD hfA hfAd (boxF _ _ _ _) (boxF _ _ _ _) hwA₂ hwI₂
    (by rw [← hW]; exact gH.tgtLen) hk2
  refine ⟨_, _, _, _, _, _, _, (hsh.vacAddCross D X hC hYe rfl (by rw [hBxdef]; exact boxF _ _ _ _) gBx.tgtLen hFC hFR
    F₂.backward hpM hpD hDl hplM hplD hdual hR₂ hlegD hlegB hlegO hreadO F₂.cover noM noD hitems newArcs newStarts
    codes).1, (hsh.vacAddCross D X hC hYe rfl (by rw [hBxdef]; exact boxF _ _ _ _) gBx.tgtLen hFC hFR
    F₂.backward hpM hpD hDl hplM hplD hdual hR₂ hlegD hlegB hlegO hreadO F₂.cover noM noD hitems newArcs newStarts
    codes).2, ?_⟩
  have hshEq := hsh.vacSharedEq hpM hitems
  have hlenS : r.program.length ≤ s₂.program.length := by
    rw [hp₂F]; exact (Nat.lt_trans nAD nDl).le
  intro q hq hshq p x hx
  have hqM : q ≠ r.program.length := by omega
  have hqD : q ≠ (r.vacTrees i (K.wire N)).program.length := by omega
  exact hsh.vacOccBack D X hC hYe rfl (by rw [hBxdef]; exact boxF _ _ _ _) hFR F₂.backward hpM hpD hDl q (Nat.lt_of_lt_of_le hq hlenS)
    hqM hqD (fun h' => hshq ((hshEq q hqM).mpr h')) p x hx

include C in
/-- **The addition without the right wire is a crossing added with a wire, and covers its faces.** -/
theorem Record.vacAdd_crossNoneOcc (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hinj : Cat.LettersApart)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters)
    (hw1 : ∀ b s, K.bank s (K.wire b) → (Cat.wl (K.wire b)).length = 1) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hRb : fm.right = none)
    (hP : PlusInv Cat K r) (hR₂ : PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂))
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) :
    ∃ (βD φD : ℕ × ℕ → ℕ × ℕ) (ND NewC NB : ℕ × ℕ → Prop) (uD uB : ℕ × ℕ),
      Record.AddCross Cat K (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) (r.vacFaceIdx i)
        (r.vacFaceIdx (r.graph.vacKb i)) (r.vacKM i) r.program.length βD φD id id ND NewC NB (fun _ => False) uD uB
        (Record.legsAgree Cat K (r.vacTrackY₁ ops i N fm fm₂)) Eq (fun q => q = r.program.length) ∧
      FaceCover Cat K (r.vacTrack₃ ops i N fm fm₂) ∧
      Record.OccBack Cat K r.program.length (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) := by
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
  obtain ⟨m, k₂, hcBm, j6m, em, hc₁m, hk₂, hBc⟩ := Record.vacAdd_beyondNodes ops C hF hfm hL hfm₂ hE₃
  have huN : (Cat.flatW (legWord s₃.program [r.program.length])).length = 1 := by
    have hlwN : legWord s₃.program [r.program.length] = [K.wire N] := by
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hwN
    rw [hlwN]; simpa [PlusCatalogue.flatW] using hw1 N false hNb
  obtain ⟨oN, cN, gBx, hcN⟩ : ∃ (oN cN : ℕ → ℕ), GatherShape (Cat.plusProgram s₃.program)
      (Cat.wrapOcc s₃.program (Cat.legTag s₃.program m 0) k₂ (Cat.flatW (legWord s₃.program []))
        (Cat.flatW (legWord s₃.program [r.program.length]))) 0 1 oN cN ∧ cN 0 = legCode m 0 0 := by
    have g := gatherShape_fixed s₃.program m _ _ _ hk₂
    rw [h0, huN] at g
    exact ⟨_, _, g, by simp⟩
  set Bx := Cat.wrapOcc s₃.program (Cat.legTag s₃.program m 0) k₂ (Cat.flatW (legWord s₃.program []))
    (Cat.flatW (legWord s₃.program [r.program.length])) with hBxdef
  have hD := hX
  rw [← show vacDiskNode n none = n + 5 from rfl, ← hRb, ← Record.vacAdd_contentD ops C (fm₂ := fm₂) (N := N) hfm] at hD
  have hM1 : Record.itemLen Cat (r.vacFull ops i) r.program.length = 1 := by
    unfold Record.itemLen
    rw [← Record.vacTrack₃_program ops (N := N) (fm := fm) (fm₂ := fm₂), hwN]
    simp [PlusCatalogue.flatW, haM]
  have hsh := Record.vacAdd_addShape ops C hF hWL hOW hfm hL hfm₂ F₂ hM1 X hD hwI hBc gBx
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
  -- the facts of the leaves, the chains, the codes and the cover
  have newArcs := fun x hx hn => H.newArcs X O x hx hn
  have newStarts := fun x hx hn ha => H.newStarts X O S x hx hn ha
  have hp₂F : s₂.program = (r.vacFull ops i).program := Record.vacTrackY₁_program ops
  obtain ⟨nA, nD, nDl, nAD⟩ := Record.vacAdd_nodes ops (r := r) (i := i) (N := N) (fm := fm) hfm hL
  have hpM : ∃ c o, s₂.program.getD r.program.length .empty = .letter c o := ⟨_, _, by rw [hp₂F]; exact nA⟩
  have hpD : s₂.program.getD (r.vacTrees i (K.wire N)).program.length .empty = .dual r.program.length := by
    rw [hp₂F]; exact nD
  have hDl : (r.vacTrees i (K.wire N)).program.length < s₂.program.length := by rw [hp₂F]; exact nDl
  have noM := (Record.vacAdd_absent ops C hF hK hdim PL hrot M hbl hvac hCat hNew hFC hFR hfm hL hfm₂ F₂
    (q := r.program.length) le_rfl (by rw [Record.vacTrackY₁_program]; omega)).2
  have noD := (Record.vacAdd_absent ops C hF hK hdim PL hrot M hbl hvac hCat hNew hFC hFR hfm hL hfm₂ F₂
    (q := (r.vacTrees i (K.wire N)).program.length) (by omega) hDl).2
  have hitems := Record.vacAdd_itemNodes ops C (N := N) (fm := fm) hmem₂ hnode₂
  have hfA : Cat.flatAddr s₃.program r.program.length = Cat.flatAddr s₂.program r.program.length := by rw [hp]
  have hfAd : Cat.flatAddr s₃.program (r.vacTrees i (K.wire N)).program.length =
      Cat.flatAddr s₂.program (r.vacTrees i (K.wire N)).program.length := by rw [hp]
  have hwA₂ : (portWordAt (Cat.plusProgram s₂.program) (Cat.flatAddr s₃.program r.program.length, false)).length = 1 := by
    rw [← hW]; exact hwA
  have hwI₂ : (portWordAt (Cat.plusProgram s₂.program)
      (Cat.flatAddr s₃.program (r.vacTrees i (K.wire N)).program.length, false)).length = 1 := hwI
  have hplM : Cat.plen s₂.program (Cat.flatAddr s₂.program r.program.length, false) = 1 := by
    show (portWordAt _ _).length = 1; rw [← hfA]; exact hwA₂
  have hplD : Cat.plen s₂.program (Cat.flatAddr s₂.program (r.vacTrees i (K.wire N)).program.length, false) = 1 := by
    show (portWordAt _ _).length = 1; rw [← hfAd]; exact hwI₂
  have hdual : Record.sideDual s₃ (r.vacKM i) 1 = false := by
    unfold Record.sideDual; rw [Record.vacAdd_lookupKM ops]; rfl
  have hBk₃ : Backward s₃.program := by rw [hp]; exact F₂.backward
  have boxF : ∀ (i₀ : ℕ) (k₀ : Fin Pd.R.signature.coupons) (w₁ w₂ : Word), ∀ q < s₂.program.length, ∀ B,
      ¬ OccAt (Cat.plusProgram s₂.program) (Cat.wrapOcc s₃.program (Cat.legTag s₃.program i₀ 0) k₀ (Cat.flatW w₁)
        (Cat.flatW w₂)) (Cat.flatAddr s₂.program q) B := by
    intro i₀ k₀ w₁ w₂ q hq B
    rw [← hp]
    exact wrapOcc_noOccAt hBk₃ hFR (by rw [hp]; exact hq) i₀ k₀ _ _ (vac_flatW_listed _) (vac_flatW_listed _) B
  have hC : Record.nodeTagged Cat K s₂ (Record.faceContent s₂ (r.vacFaceIdx i)) = Record.nodeTagged Cat K s₂ fm.node := by
    unfold Record.faceContent; rw [hs₂, Record.vacAdd_faceD ops C, ← hnode]
  have hlegO : ∀ f, f ≠ r.vacFaceIdx i → f ≠ r.vacFaceIdx (r.graph.vacKb i) →
      s₃.exprLegs K (Record.faceContent s₃ f) = s₂.exprLegs K (Record.faceContent s₂ f) := by
    intro f h1 h2
    rw [Record.vacAdd_exprLegs₃ ops]
    congr 1
    unfold Record.faceContent
    by_cases hf : f < r.faces.length
    · obtain ⟨e3, e2⟩ := Record.vacAdd_faceOther ops C hf h1 h2 hnode₂
      rw [e3, e2]
    · rw [List.getD_eq_default _ _ (by rw [Record.vacTrack₃_length]; omega),
        List.getD_eq_default _ _ (by rw [Record.vacTrackY₁_length]; omega)]
  have hreadO : ∀ f, f ≠ r.vacFaceIdx i → f ≠ r.vacFaceIdx (r.graph.vacKb i) →
      (s₃.faces.getD f ([], [], 0)).2.1 = (s₂.faces.getD f ([], [], 0)).2.1 := by
    intro f h1 h2
    by_cases hf : f < r.faces.length
    · obtain ⟨e3, e2⟩ := Record.vacAdd_faceOther ops C hf h1 h2 hnode₂
      rw [e3, e2]
    · rw [List.getD_eq_default _ _ (by rw [Record.vacTrack₃_length]; omega),
        List.getD_eq_default _ _ (by rw [Record.vacTrackY₁_length]; omega)]
  have hlegD := Record.vacAdd_legsD ops C hF hK hdim PL hrot M hbl hvac hfm hL hfm₂
  have hlegB := Record.vacAdd_legsB ops C hF hfm hL hfm₂ hE₃
  -- the codes
  obtain ⟨-, -, -, -, -, hbF, -, -, -, -, -, hEF, -⟩ :=
    vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hback₂ : s₂.ExprsBackward := by
    unfold Record.ExprsBackward at hbF ⊢
    simp only [hs₂, Record.vacTrackY₁_exprs]; exact hbF
  have hext : r.Extends s₂ := by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := hEF
    exact ⟨⟨m1, by rw [hs₂, Record.vacTrackY₁_program]; exact h1⟩, ⟨m2, by rw [hs₂, Record.vacTrackY₁_exprs]; exact h2⟩⟩
  obtain ⟨b₀, f₀, bB₀, bF₀, nM₀, nC₀, H₀⟩ := hP.forms fm hmem _ C.site.fi_lt hnode.symm
  have hJinj := codes_lift hCat hK hS.growInv hP.covered hext hml H₀.codes
  have hJlt : ∀ e ∈ markers (Record.nodeTagged Cat K s₂ fm.map), (legOfCode e.2.1).1 < n := by
    intro e he
    have h1 := markers_code_reach htr F₂.covered _ e he
    have := below_le hback₂ _ _ hm₂ _ h1
    omega
  have hc₁lt : r.vacC₁ ops i N fm fm₂ < s₂.exprs.length := by
    have h6 : m + 6 < s₂.exprs.length := by rw [← he]; exact (List.getElem?_eq_some_iff.mp j6m).1
    omega
  have hinjB : ∀ e ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)))),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx (r.graph.vacKb i)))),
      e.2.1 = e'.2.1 → e = e' := by
    rw [hBc, hT]
    refine vacB_codes_inj (o := oN 0) (c := cN 0) ?_ (fun e he => ?_) (fun e he hc => ?_)
    · intro e he e' he' hc
      rw [← hc₂B] at he he'
      have hfj₂ : r.vacFaceIdx (r.graph.vacKb i) < s₂.faces.length := by rw [hs₂, Record.vacTrackY₁_length]; exact hfj
      exact (hR₂.codes _ _ e e' he he' hfj₂ hfj₂ hc).2
    · rcases gBx.marks e he with ⟨j, hj, -⟩ | ⟨j, hj, h1, h2⟩
      · omega
      · obtain rfl : j = 0 := by omega
        exact ⟨h1, h2⟩
    · rw [hcN] at hc
      have h1 := markers_code_reach htr F₂.covered _ e he
      have := below_le hback₂ _ _ hc₁lt _ h1
      rw [hc, legOfCode_legCode] at this
      simp only at this
      omega
  have hinjD : ∀ e ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx i))),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s₃ (Record.faceContent s₃ (r.vacFaceIdx i))),
      e.2.1 = e'.2.1 → e = e' := by
    rw [hD, h0']
    refine vacN_codes_inj ?_ hJinj
    refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
    rcases wrapOcc_marker_code _ _ _ _ _ he with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> simp at hj
  have codes := Record.vacAdd_codes₃ ops C hF hK hdim PL hrot M hbl hvac htr hfm hL hfm₂ hE₃.cov hR₂ hinjD hinjB
  have D := vacDiskShape_none (r := s₂) hD hfA hfAd (boxF _ _ _ _) hwA₂ hwI₂ (by rw [hJlen]; rfl)
  refine ⟨_, _, _, _, _, _, _, (hsh.vacAddCross D X hC hYe rfl (by rw [hBxdef]; exact boxF _ _ _ _) gBx.tgtLen hFC hFR
    F₂.backward hpM hpD hDl hplM hplD hdual hR₂ hlegD hlegB hlegO hreadO F₂.cover noM noD hitems newArcs newStarts
    codes).1, (hsh.vacAddCross D X hC hYe rfl (by rw [hBxdef]; exact boxF _ _ _ _) gBx.tgtLen hFC hFR
    F₂.backward hpM hpD hDl hplM hplD hdual hR₂ hlegD hlegB hlegO hreadO F₂.cover noM noD hitems newArcs newStarts
    codes).2, ?_⟩
  have hshEq := hsh.vacSharedEq hpM hitems
  have hlenS : r.program.length ≤ s₂.program.length := by
    rw [hp₂F]; exact (Nat.lt_trans nAD nDl).le
  intro q hq hshq p x hx
  have hqM : q ≠ r.program.length := by omega
  have hqD : q ≠ (r.vacTrees i (K.wire N)).program.length := by omega
  exact hsh.vacOccBack D X hC hYe rfl (by rw [hBxdef]; exact boxF _ _ _ _) hFR F₂.backward hpM hpD hDl q (Nat.lt_of_lt_of_le hq hlenS)
    hqM hqD (fun h' => hshq ((hshEq q hqM).mpr h')) p x hx

end Cross

end SymPlGH.Paper.Section14Record
