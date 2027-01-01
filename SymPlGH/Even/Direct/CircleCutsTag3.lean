module

public import SymPlGH.Even.Direct.CircleCutsGather
public import SymPlGH.Even.Direct.Tag3.Tag3GatherLabels

/-!
# The circle cuts of the move of tag 3

Theorem 14.10 and Lemmas 14.11, 14.23 and 14.34.

The gather of the interior of a chord fuses one disk or two. Each gather of a fused disk adds at most one circle cut per
strand start and a number polynomial in the size of the disk (`FoldedExtraction.nodeCutSum_ownerGatherD`), at a state
with the label invariants: the state of the drawing after the clearing for the first disk, and for the second the state
the run of the gather of the first reaches, which carries the label invariants (`GatherLabels`). So the gather adds at
most two circle cuts per strand start and `gatherPoly` of the interior (`FoldedExtraction.nodeCutSum_chordGather_one`,
`FoldedExtraction.nodeCutSum_chordGather_two`), and so does the gather followed by the bundling, a run of one step
(`FoldedExtraction.nodeCutSum_chordGather_bundle`). The clearing keeps the circle cuts of the old nodes, the state
after it with the starts of the born wires (at most two, `length_bornStarts`) has the label invariants, so the clearing,
the gather and the bundling add at most two circle cuts per strand start of the state, four, and `gatherPoly`
(`Shape.tag3Gather_circle`); the move on the bigon read as one chord keeps the circle cuts
(`nodeCutSum_tag3StateChord`), which gives the bound for the move of tag 3 (`Shape.tag3State_circle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The circle cuts the gather of an interior may add beside its strand starts** (Section 14): for the
interior `O` with internal ribbons `IO`, a number polynomial in its ports, its internal ribbons and its nodes. -/
def gatherPoly (O : List MacroVertex) (IO : List ℕ) : ℕ :=
  (4 * (O.flatMap Prod.snd).length + 12) * IO.length + 12 * O.length + 20

/-- The polynomial of two disks is at most that of their union. -/
theorem gatherPoly_split (Pu Pw Iu Iw : ℕ) :
    (4 * Pw + 12) * Iw + (4 * Pu + 12) * Iu ≤ (4 * (Pu + Pw) + 12) * (Iu + Iw) := by
  have h : (4 * (Pu + Pw) + 12) * (Iu + Iw) = (4 * Pw + 12) * Iw + (4 * Pu + 12) * Iu + 4 * Pu * Iw + 4 * Pw * Iu := by
    ring
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

namespace FoldedExtraction

variable {X : T.FoldedExtraction}

/-- **The gather of an interior on one disk adds at most one circle cut per strand start** and `gatherPoly` of the
interior (Section 14), at a state of the drawing after the clearing with the
label invariants and the replay facts. -/
theorem nodeCutSum_chordGather_one (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData}
    {b e₀ : ℕ} {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) {st : MacroState} (hst : st.1 = D.m) (hRL : T.RouteLabels listOne tsrc st)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    nodeCutSum listOne tsrc rail (X.chordGatherPre M D d b u w Oold rest IO).1.m.1
        (X.chordGatherPre M D d b u w Oold rest IO).1.old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + 2 * st.strands.length + gatherPoly Oold IO := by
  have H := X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold
  have G := GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
    fun _ _ _ => entranceLabel_of_nil rfl
  have hP : (X.chordGatherPre M D d b u w Oold rest IO).1 =
      (X.ownerGatherD M D d b 8 Oold rest IO [(u, false), (w, true)]).1 := by
    simp only [chordGatherPre, link, ↓reduceIte]
  rw [hP]
  have h := X.nodeCutSum_ownerGatherD listOne tsrc rail htr hvac G H hst hRL lr d b 8
  simp only [List.length_cons, List.length_nil] at h
  unfold gatherPoly
  omega

/-- **The gather of an interior on two disks adds at most two circle cuts per strand start** and `gatherPoly` of the
interior (Theorem 14.10 and Lemmas 14.11, 14.23 and 14.34), at a state of the drawing after the
clearing with the label invariants and the replay facts, whose labelled letters on the slots from the step `8` on are
those of the born wires and whose labels on them stay there: the first fused disk at that state, the second at the state
the run of the gather of the first reaches; given the strand correspondence of the fusion, when the transport continues
the letters it copies, the old labels have no table source and the owner recipes of the old nodes continue every letter
at most once. -/
theorem nodeCutSum_chordGather_two (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none)
    (holdT : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc) {ws : WordProgram} {M : LiveMap}
    {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec)
    (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ}
    {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hl : ¬ NamesLinked Oold u w) (split : Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u))
    (ioSplit : IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u))
    (portsU : (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])))
    (portsW : (portList (unlinkedPart Oold u)).Perm
      (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])))
    (du : DiskOn (linkedPart Oold u) [u]) (dw : DiskOn (unlinkedPart Oold u) [w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) (opp₀ : OldOpposite T.oldLetters D₀.m)
    (once : ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc) {st : MacroState} (hst : st.1 = D.m)
    (rec : WiringWellFormed (st.wiring ++ X.chordEvents M D d b u w Oold rest IO)) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L)
    (hB : ∀ k j, 8 ≤ k → L (sweepName b k j) =
      entranceLabel (bornWb (X.chordBorn M D d b u w Oold rest IO)) (sweepName b k j))
    (own : OwnLabels (BornFrom b 8) st) (hRL : T.RouteLabels listOne tsrc st) :
    nodeCutSum listOne tsrc rail (X.chordGatherPre M D d b u w Oold rest IO).1.m.1
        (X.chordGatherPre M D d b u w Oold rest IO).1.old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + 2 * st.strands.length + gatherPoly Oold IO := by
  have hP : X.chordGatherPre M D d b u w Oold rest IO = X.chordGatherTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordGatherPre, hl, ↓reduceIte]
  have hBn : X.chordBorn M D d b u w Oold rest IO = X.chordBornTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordBorn, hl, ↓reduceIte]
  have hE : X.chordEvents M D d b u w Oold rest IO = X.chordEventsTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordEvents, hl, ↓reduceIte]
  rw [hP]
  rw [hBn] at hB
  rw [hE] at rec
  set Ou := linkedPart Oold u with hOu
  set Ow := unlinkedPart Oold u with hOw
  set IOu := linkedNames IO Oold u with hIOu
  set IOw := unlinkedNames IO Oold u with hIOw
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have nd := chordAt_names_nodup T W bg C
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have ndUW : (IOu ++ IOw).Nodup := ioSplit.nodup_iff.mp ndIO
  have apart : ∀ e ∈ IOu ++ [(u,false)].map Prod.fst, e ∉ IOw := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact fun h' => (List.nodup_append.mp ndUW).2.2 e h e h' rfl
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      exact fun h' => uIO (ioSplit.symm.subset (List.mem_append_right _ h'))
  obtain ⟨Hw, Hu⟩ :=
    X.chordFuse_two S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du dw hold
  have Hu₁ := DiskFuse.afterFuse S.written Hw Hu apart
  have inW : ∀ v ∈ Ow, v ∈ D.old := fun v hv =>
    hold.symm.subset (List.mem_append_left _ (split.symm.subset (List.mem_append_right _ hv)))
  have onceW : ∀ v ∈ Ow, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc := fun v hv => once v (inW v hv)
  have G₀ := GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
    fun _ _ _ => entranceLabel_of_nil rfl
  -- the sizes of the two disks
  have sP : (Oold.flatMap Prod.snd).length = (Ou.flatMap Prod.snd).length + (Ow.flatMap Prod.snd).length := by
    rw [(split.flatMap_right Prod.snd).length_eq, List.flatMap_append, List.length_append]
  have sIO : IO.length = IOu.length + IOw.length := by rw [ioSplit.length_eq, List.length_append]
  have sO : Oold.length = Ou.length + Ow.length := by rw [split.length_eq, List.length_append]
  have key : (4 * (Ow.flatMap Prod.snd).length + 12) * IOw.length +
      (4 * (Ou.flatMap Prod.snd).length + 12) * IOu.length ≤ (4 * (Oold.flatMap Prod.snd).length + 12) * IO.length := by
    rw [sP, sIO]
    exact gatherPoly_split _ _ _ _
  -- the first disk, at the state after the clearing
  have A₁ := X.nodeCutSum_ownerGatherD listOne tsrc rail htr hvac G₀ Hw hst hRL lr d b 8
  simp only [List.length_cons, List.length_nil] at A₁
  set Bn := X.chordBornTwo M D d b u w Ou Ow rest IOu IOw with hBndef
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none =>
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] =
        (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)], 8) := by
      simp only [ownerGatherD, hfw]
    have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] =
        rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]] := by
      simp only [ownerRest, hfw]
    have hP' : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 =
        (X.ownerGatherD M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) d b 8 Ou
          (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu [(u,false)]).1 := by
      simp only [chordGatherTwo, hgw, hrestU]
    rw [hP']
    simp only [hgw] at A₁
    -- the labels after the fusion of the first disk
    have LG := (GatherLabels.start S.written b 8 (entranceLabel (bornWb Bn))).fuse S.written Hw (fun _ => htr.2)
      holdT FJ FS onceW
    obtain ⟨RS, -, -⟩ := LG st L hst (by rw [List.append_nil]; exact wiringWellFormed_of_append_left rec) lr hB own
    have A₂ := X.nodeCutSum_ownerGatherD listOne tsrc rail htr hvac (G₀.fuseDisk Hw) Hu₁
      (st := st.afterMove (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).m []) rfl (RS.1 hRL) RS.2 d b 8
    simp only [MacroState.afterMove_strands, List.length_cons, List.length_nil] at A₂
    unfold gatherPoly
    omega
  | some ωw =>
    have stemQ₀ : D.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] =
        (T.exitD M (unglueD (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) (X.fusedOwner D.m Ow IOw [(w,true)])
          (Ou ++ rest) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)]) (X.fusedNode D.m Ow IOw [(w,true)]).2.fb)
          (X.fusedNode D.m Ow IOw [(w,true)]).2.map (X.currentCup ωw) ωw (X.fuseF D.m Ow IOw [(w,true)]).e₀
          ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
          (M.bigonQ d) [] w e₃ ωw (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1), 8 + 2) := by
      simp only [ownerGatherD, hfw, stemQ₀, lastLinkY₁, lastLinkY₂, List.dropLast_singleton, List.getLast?_singleton,
        Option.map_some, Option.getD_some]
    have hgw₂ : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 = 8 + 2 := by rw [hgw]
    -- the second disk and the facts of the gather after the first
    obtain ⟨-, Hu₃, -⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
    obtain ⟨G₃, -⟩ := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw (bornWords b 8 [(X.vacLetter ωw,true)] fun _ => [])
      (fun k j hk => by rw [bornWords_off j _ _ (by omega)]) (bornWords_born b 8 _ _) (bornWords_off 1 _ _ (by omega))
    -- the words of the born wires
    have hBw : X.ownerBorn D b 8 Ow IOw [(w,true)] = [(sweepName b 8 0, [(X.vacLetter ωw, true)])] := by
      simp only [ownerBorn, hfw]
    have hBu := X.ownerBorn_cases (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 b
      (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 Ou IOu [(u,false)]
    rw [hgw₂] at hBu
    have hBn' : Bn = (sweepName b 8 0, [(X.vacLetter ωw, true)]) ::
        X.ownerBorn (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 b
          (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 Ou IOu [(u,false)] := by
      rw [hBndef]
      show X.ownerBorn D b 8 Ow IOw [(w,true)] ++ _ = _
      rw [hBw]
      rfl
    rw [hgw₂] at hBn'
    set Bu := X.ownerBorn (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 b (8 + 2) Ou IOu [(u,false)]
      with hBudef
    have Wb_eq : ∀ e, bornWb Bn e = bornWords b 8 [(X.vacLetter ωw,true)] (bornWb Bu) e := fun e => by
      show ((Bn.lookup e).getD []) = _
      rw [hBn', lookup_born]
      rfl
    have offU : ∀ k j, k ≠ 8 + 2 → bornWb Bu (sweepName b k j) = [] := by
      intro k j hk
      rcases hBu with h | ⟨a, h⟩
      · show ((Bu.lookup _).getD []) = []
        rw [h]
        rfl
      · show ((Bu.lookup _).getD []) = []
        rw [h, lookup_born, bornWords_off j _ _ hk]
        rfl
    have h0 : ∀ k j, k < 8 → bornWb Bn (sweepName b k j) = [] := fun k j hk => by
      rw [Wb_eq, bornWords_off j _ _ (by omega), offU k j (by omega)]
    have h8 : bornWb Bn (sweepName b 8 0) = [(X.vacLetter ωw,true)] := by rw [Wb_eq, bornWords_born]
    have h9 : bornWb Bn (sweepName b (8 + 1) 1) = [] := by
      rw [Wb_eq, bornWords_off 1 _ _ (by omega), offU 9 1 (by omega)]
    -- the labels after the gather of the first disk
    obtain ⟨hvW, hxW, hbW, hsrcW, htgtW, yWordW, -⟩ := Hw.lastFactor S.written hfw
    have gvW := Hw.fusedGather S.written
    have hold₁ : (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).old.Perm
        (X.fusedOwner D.m Ow IOw [(w,true)] :: (Ou ++ rest)) := List.perm_append_comm
    obtain ⟨-, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
    have rowW := Hw.row S.written
    have hfW : ∀ p ∈ (X.fusedOwner D.m Ow IOw [(w,true)]).2,
        M.SameFace (M.pair (M.bigonQ d)) ((X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).rf p.1) ∧
          M.SameFace ((X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).rf p.1) (M.pair (M.bigonQ d)) := by
      rw [rowW]
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨fw, fw'⟩
    have hstem₁ : (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).stem (M.bigonQ d) =
        [] ++ [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
    have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel (bornWb Bn))
      fun k j hk => entranceLabel_of_nil (h0 k j hk)).fuseDisk Hw
    have LG₃ := ((GatherLabels.start S.written b 8 (entranceLabel (bornWb Bn))).fuse S.written Hw (fun _ => htr.2)
      holdT FJ FS onceW).exitOwner G₁ opp₀ holdT bg [] w e₃ hstem₁ _ (Ou ++ rest) hold₁ hvW gvW hxW hbW hsrcW htgtW
      yWordW hfW (by rw [entranceLabel_words, h8]) (entranceLabel_of_nil h9)
    rw [List.nil_append] at LG₃
    have hEw : X.ownerEvents D b 8 Ow IOw [(w,true)] = exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
      simp only [ownerEvents, hfw]
    have rec₃ : WiringWellFormed (st.wiring ++ exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1)) := by
      have r : WiringWellFormed (st.wiring ++ (X.ownerEvents D b 8 Ow IOw [(w,true)] ++
          X.ownerEvents (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 b
            (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 Ou IOu [(u,false)])) := rec
      rw [hEw, ← List.append_assoc] at r
      exact wiringWellFormed_of_append_left r
    obtain ⟨RS, -, -⟩ := LG₃ st L hst rec₃ lr hB own
    have hD₃ : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 =
        T.exitD M (unglueD (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) (X.fusedOwner D.m Ow IOw [(w,true)])
          (Ou ++ rest) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)]) (X.fusedNode D.m Ow IOw [(w,true)]).2.fb)
          (X.fusedNode D.m Ow IOw [(w,true)]).2.map (X.currentCup ωw) ωw (X.fuseF D.m Ow IOw [(w,true)]).e₀
          ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
          (M.bigonQ d) [] w e₃ ωw (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) := by
      rw [hgw]
    have RS' : RouteStep T listOne tsrc st
        (st.afterMove (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1.m
          (exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1)))
        (replayRecord L (exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1))) := by
      rw [hD₃]
      exact RS
    -- the second disk, at the state the run of the first reaches
    have A₂ := X.nodeCutSum_ownerGatherD listOne tsrc rail htr hvac G₃ Hu₃ rfl (RS'.1 hRL) RS'.2 d b
      (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2
    simp only [MacroState.afterMove_strands, List.length_cons, List.length_nil] at A₂
    show nodeCutSum listOne tsrc rail (X.ownerGatherD M (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 d b
        (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 Ou
        (X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)]) IOu [(u,false)]).1.m.1
      (X.ownerGatherD M (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).1 d b
        (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)]).2 Ou
        (X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)]) IOu [(u,false)]).1.old ≤ _
    unfold gatherPoly
    omega

/-- **The gather of the interior of a chord and the bundling add at most two circle cuts per strand start** and
`gatherPoly` of the interior (Theorem 14.10 and Lemmas 14.11, 14.23 and 14.34): the gather
on one disk or on two (`nodeCutSum_chordGather_one`, `nodeCutSum_chordGather_two`), then the bundling from the corner, a
run of one step, which keeps them. At a state of the drawing after the clearing with the label invariants and the
replay facts, whose labelled letters on the slots from the step `8` on are those of the born wires and whose labels on
them stay there; given the strand correspondence of the fusion, when the transport continues the letters it copies, the
vacua and the old labels have no table source and the owner recipes of the old nodes continue every letter at most
once. -/
theorem nodeCutSum_chordGather_bundle (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none)
    (holdT : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc) {ws : WordProgram} {M : LiveMap}
    {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec)
    (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ}
    {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hdisks : (NamesLinked Oold u w ∧ DiskOn Oold [u, w]) ∨
      (¬ NamesLinked Oold u w ∧ Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u) ∧
        IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u) ∧
        (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])) ∧
        (portList (unlinkedPart Oold u)).Perm (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])) ∧
        DiskOn (linkedPart Oold u) [u] ∧ DiskOn (unlinkedPart Oold u) [w]))
    {rest : List MacroVertex} (hold : D.old.Perm (Oold ++ rest)) (opp₀ : OldOpposite T.oldLetters D₀.m)
    (once : ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc)
    {Pg : ClearData × ℕ × List MacroVertex} (hPg : X.chordGatherPre M D d b u w Oold rest IO = Pg)
    {ws' : WordProgram} {B' : ℕ → LabelledWord} {E' : List WiringEvent} {sc : K}
    (Gd : X.GatherFacts ws' M D₀ Pg.1 b 0 Pg.2.1 e₀ B' E' sc) (GA : GatherAt M Pg.1 d e₁ u Pg.2.2)
    {st : MacroState} (hst : st.1 = D.m)
    (rec : WiringWellFormed (st.wiring ++ X.chordEvents M D d b u w Oold rest IO)) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L)
    (hB : ∀ k j, 8 ≤ k → L (sweepName b k j) =
      entranceLabel (bornWb (X.chordBorn M D d b u w Oold rest IO)) (sweepName b k j))
    (own : OwnLabels (BornFrom b 8) st) (hRL : T.RouteLabels listOne tsrc st) :
    nodeCutSum listOne tsrc rail (T.bundleCornerD M Pg.1 (M.bigonQ d) b Pg.2.1 e₀).m.1
        (T.bundleCornerD M Pg.1 (M.bigonQ d) b Pg.2.1 e₀).old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + 2 * st.strands.length + gatherPoly Oold IO := by
  subst hPg
  have hG : nodeCutSum listOne tsrc rail (X.chordGatherPre M D d b u w Oold rest IO).1.m.1
      (X.chordGatherPre M D d b u w Oold rest IO).1.old ≤
      nodeCutSum listOne tsrc rail D.m.1 D.old + 2 * st.strands.length + gatherPoly Oold IO := by
    rcases hdisks with ⟨link, disk⟩ | ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact nodeCutSum_chordGather_one listOne tsrc rail htr hvac S wf₀ slots₀ bg C kinds recNodes opp based oldP
        link disk hold hst hRL lr
    · exact nodeCutSum_chordGather_two listOne tsrc rail htr hvac holdT FJ FS S wf₀ slots₀ bg C kinds recNodes opp
        based oldP hl split ioSplit portsU portsW du dw hold opp₀ once hst rec lr hB own hRL
  have W : WrittenData T M (X.chordGatherPre M D d b u w Oold rest IO).1.m
      (X.chordGatherPre M D d b u w Oold rest IO).1.hostIn (X.chordGatherPre M D d b u w Oold rest IO).1.legs
      (T.stemPhysical M (X.chordGatherPre M D d b u w Oold rest IO).1.root
        (X.chordGatherPre M D d b u w Oold rest IO).1.stem (X.chordGatherPre M D d b u w Oold rest IO).1.fringe)
      (X.chordGatherPre M D d b u w Oold rest IO).1.old (X.chordGatherPre M D d b u w Oold rest IO).1.root
      (X.chordGatherPre M D d b u w Oold rest IO).1.stem (X.chordGatherPre M D d b u w Oold rest IO).1.fringe :=
    Gd.written
  have hby := bg.byShore W.coloured W.shored
  obtain ⟨⟨-, qB, -, -⟩, -, -, -⟩ := hby
  have RB := T.bundleCornerD_record M (X.chordGatherPre M D d b u w Oold rest IO).1 Gd.written qB GA.ne b
    (X.chordGatherPre M D d b u w Oold rest IO).2.1 e₀ Gd.slots Gd.empty Gd.helen
    (X.chordGatherPre M D d b u w Oold rest IO).1.m.1 ⟨[], by simp⟩
  have hBundle := RB.nodeCutSum_old listOne tsrc rail fun v hv recipe hr =>
    W.wf.recipes v (W.nodes.symm.subset (List.mem_append_right _ hv)) recipe hr
  omega

end FoldedExtraction

/-- The starts of born wires of one letter each are one per wire. -/
theorem length_bornStarts {Bn : List (ℕ × Word)} (h : ∀ p ∈ Bn, p.2.length = 1) :
    (bornStarts Bn).length = Bn.length := by
  induction Bn with
  | nil => rfl
  | cons p Bn ih =>
    have hp : p.2.length = 1 := h p List.mem_cons_self
    have ih' := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold bornStarts at ih' ⊢
    rw [List.flatMap_cons, List.length_append, ih', List.length_map, List.length_range, hp, List.length_cons]
    omega

/-- **The move on a white bigon read as one chord keeps the circle cuts of the old nodes**
(Theorem 14.10): the drawing it
writes is written data of the live map after the cut, whose old nodes are the old nodes off the interior, the interior
renamed and grouping junctions. -/
theorem nodeCutSum_tag3StateChord {M M' : LiveMap} {s₂ : MacroState} {hostIn root : ℕ → ℕ} {legs : ℕ → List ℕ}
    {fringe : ℕ → List FringeLeaf} {physical old : List MacroVertex} {stem : ℕ → List StripLink}
    (Wg : WrittenData T M s₂.1 hostIn legs physical old root stem fringe) {d : ℕ} (bg : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    nodeCutSum listOne tsrc rail (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s₂).1.1
        (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s₂).1.2.2 =
      nodeCutSum listOne tsrc rail s₂.1.1 old := by
  have W' := tag3WriteChord_written T Wg bg s₂.freshBase (fun _ hx => s₂.drawingName_lt_freshBase hx)
    s₂.freshBase_mod C col' sh' step
  have hw : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within s₂.1.1.length := fun v hv recipe hr =>
    Wg.wf.recipes v (Wg.nodes.symm.subset (List.mem_append_right _ hv)) recipe hr
  have prog : (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s₂).1.1 = s₂.1.1 ++ [WordNode.empty] :=
    rfl
  have nodes : (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s₂).1.2.2 =
      (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s₂.freshBase s₂.1).2.2 := rfl
  rw [prog, nodes, W'.nodeCutSum_eq listOne tsrc rail (s₂.1.1 ++ [WordNode.empty])]
  exact nodeCutSum_chordOldAfter listOne tsrc rail M hostIn root fringe d e₁ u w e₃ s₂.freshBase s₂.1 C.interior hw

/-- The arithmetic of the clearing and the gather of a white bigon. -/
theorem tag3Gather_arith {a c c₀ f st n e g : ℕ} (hP : a ≤ c + 2 * st + g) (hC : c = c₀) (hS : c₀ = f)
    (hstr : st = n + e) (he : e ≤ 2) : a ≤ f + 2 * n + 4 + g := by
  omega

/-- **The clearing and the gather of a white bigon add at most two circle cuts per strand start and four** and
`gatherPoly` of the interior of the chord the clearing reads (Theorem 14.10 and Lemmas 14.20 and 14.23): the
clearing keeps the circle cuts of the old nodes; the gather fuses one disk or two at states with the label invariants,
the state after the clearing with the starts of the born wires, of which there are at most two; the bundling keeps
them. The data after the gather, for some list `rest` of the other old nodes, write the live map and read the bigon as
one chord. At the host ribbons and COPY legs of a route-typed shape with the label invariants, and roots, stems and
fringe leaves of written data of it with a face assignment of its stems; given the strand correspondence of the
fusion, when the transport continues the letters it copies, the vacua and the old labels have no table source and the
owner recipes of the old nodes continue every letter at most once. -/
theorem Shape.tag3Gather_circle [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (htr : T.TransportContinues listOne tsrc) (hvac : ∀ s', ∀ ω ∈ T.vacua s', ∀ j, tsrc ω 0 1 j = none)
    (holdT : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1 listOne tsrc) (hRL : T.RouteLabels listOne tsrc s) :
    ∃ rest : List MacroVertex,
      nodeCutSum listOne tsrc rail
          (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).m.1
          (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).old ≤
        nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 + 2 * s.strands.length + 4 +
          gatherPoly (T.tag3Interior M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)
            (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)
              (sweepName s.freshBase 5 4)
              (T.tag3ClearedW M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)) ∧
      (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).Written
        T M ∧
      ChordAt M (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length
          rest).old
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).stem
        (T.tag3Gathered X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length rest).fringe
        d (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4)
        (sweepName s.freshBase (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
          s.1.1.length rest).2.1 3)
        (sweepName s.freshBase (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
          s.1.1.length rest).2.1 4)
        (((T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
          s.1.1.length rest).1.stem (M.bigonQ d)).map (·.1))
        ((T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
          s.1.1.length rest).2.2 ++
          [gatherJunction M (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
            s.1.1.length rest).1 d s.freshBase
            (T.tag3GatherPre X M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase
              s.1.1.length rest).2.1 s.1.1.length]) := by
  obtain ⟨rest, facts, wf₀, slots₀, C', kinds, recNodes, opp, based, oldP, attached, planar, hold₀⟩ :=
    Shape.tag3Clear_gather T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne vacTypes
      vacPorts cupsOld W F
  refine ⟨rest, ?_⟩
  have hdisks := chordAt_disks_ports T facts.written bg C' attached planar
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  -- the steps of the clearing carry the labels
  have hby := bg.byShore col sh
  obtain ⟨⟨-, qB, qSB, pSB⟩, -, -, -⟩ := hby
  have hox := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col pSB
  obtain ⟨bsx, dsx, hx, rx, hdsx, adjx, lastx⟩ := hox
  have hoy := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col qSB
  obtain ⟨bsy, dsy, hy, ry, hdsy, adjy, lasty⟩ := hoy
  obtain rfl := LiveMap.eq_vertexAfter hdsx adjx
  obtain rfl := LiveMap.eq_vertexAfter hdsy adjy
  have hstart := T.clearData₀_start (s := s) (rf := rf) W F
  obtain ⟨W₀, F₀, slots₀', empty₀, helen₀, -⟩ := hstart
  have CL := T.tag3ClearD_labels M D₀ W₀ F₀ bg s.freshBase s.1.1.length slots₀' empty₀ helen₀ _ bsx hx rx hdsx adjx
    lastx _ bsy hy ry hdsy adjy lasty
  set D := T.tag3ClearedD M D₀ d s.freshBase s.1.1.length with hD
  set Ec := T.tag3ClearEvents M D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) with hEc
  have Wc : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := facts.written
  have W₀' : WrittenData T M D₀.m D₀.hostIn D₀.legs (T.stemPhysical M D₀.root D₀.stem D₀.fringe) D₀.old D₀.root
      D₀.stem D₀.fringe := W₀
  -- the old nodes of the state
  have h₀ := NamesOK.of_wellFormed shape.wellFormed
  have kw : ∀ e ∈ s.1.2.1.map Prod.fst, macroWord D₀.m e = macroWord s.1 e := fun e he =>
    clearData₀_word h₀ hostIn legs old root stem fringe rf he
  have opp₀ : OldOpposite T.oldLetters D₀.m := fun e he hold' => by
    have he' : e ∈ s.1.2.1.map Prod.fst := he
    rw [kw e he'] at hold'
    exact shape.opposite e he' hold'
  have hpre := facts.pre
  obtain ⟨moreD, hmoreD⟩ := hpre
  have onceD : ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc := by
    intro v hv r hr
    obtain ⟨J, eJ, hJ⟩ := facts.record.olds
    rw [eJ] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have vs : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hv)
      rw [hmoreD]
      exact Expr.tablesOnce_append _ r (shape.wellFormed.recipes v vs r hr) (once v hv r hr)
    · obtain ⟨⟨w', hw', -⟩, -⟩ := hJ v hv
      rw [hw'] at hr
      cases hr
      exact ⟨⟨trivial, trivial⟩, trivial⟩
  -- the gather of the interior and its facts
  have done : X.GatherDone s.1.1 M D₀ s.freshBase s.1.1.length
      (Ec ++ T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest)
      d (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4) (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherScale X M D₀ d s.freshBase s.1.1.length rest) := by
    rcases hdisks with ⟨link, disk⟩ |
      ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact FoldedExtraction.chordGather_one (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP link disk
        hold₀
    · exact FoldedExtraction.chordGather_two (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP hl split
        ioSplit portsU portsW du dw hold₀
  have hfin := FoldedExtraction.GatherDone.finishChord done bg
  obtain ⟨G, CA, -, -⟩ := hfin
  set Bn := T.tag3Born X M D₀ d s.freshBase s.1.1.length rest with hBn
  have bornNodup : (Bn.map Prod.fst).Nodup := T.tag3Born_nodup X M D₀ d s.freshBase s.1.1.length rest
  have hag := Shape.afterGather T X entrance M s hostIn legs physical old root stem fringe rf shape G Bn
    (fun p hp => by
      obtain ⟨k, -, j, -, e⟩ := T.tag3Born_names X M D₀ d s.freshBase s.1.1.length rest p hp
      rw [e]
      exact Nat.le_add_right _ _) bornNodup fun _ _ => rfl
  obtain ⟨-, shape₂, -⟩ := hag
  set Ei := T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest with hEi
  set Gp := (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest) with hGp
  set Eb := bundleEventsD Gp.1.m (revLinks (Gp.1.root (M.bigonQ d)) (Gp.1.stem (M.bigonQ d))) s.freshBase Gp.2.1
    with hEb
  have recAll : WiringWellFormed (s.wiring ++ (Ec ++ Ei ++ Eb)) := wiringWellFormed_of_append_left shape₂.wiring
  -- the start: the labelled letters of the history of the shape
  have hlr := shape.labelReplay
  obtain ⟨Wh, -, -, lr, emptyB⟩ := hlr
  set L₀ := replayRecord (entranceLabel Wh) s.wiring with hL₀
  -- the empty word
  have hext := T.extendWords_carries listOne tsrc s [.empty] shape.wiring W.wf lr
  obtain ⟨c₀, lr₀⟩ := hext
  have E0 : LabelStep T listOne tsrc s (s.afterMove D₀.m []) L₀ :=
    ⟨⟨c₀, lr₀⟩, fun _ hs => T.extendWords_owners listOne tsrc s [.empty] shape.wiring W.wf hs⟩
  -- the clearing
  have rec₁ : WiringWellFormed ((s.wiring ++ Ec) ++ (Ei ++ Eb)) := by simpa only [List.append_assoc] using recAll
  have E1 := CL listOne tsrc (s.afterMove D₀.m []) L₀ rfl opp₀
    (by
      rw [MacroState.wiring_afterMove, List.append_nil]
      exact wiringWellFormed_of_append_left rec₁)
    lr₀ fun k j => emptyB _ (by unfold sweepName; omega)
  set s₁ := (s.afterMove D₀.m []).afterMove D.m Ec with hs₁
  -- the starts of the born wires
  classical
  set L₂ : ℕ → LabelledWord := fun e =>
    if BornFrom s.freshBase 8 e then entranceLabel (bornWb Bn) e else replayRecord L₀ Ec e with hL₂
  have bornIn : ∀ p ∈ Bn, BornFrom s.freshBase 8 p.1 :=
    FoldedExtraction.chordBorn_from (X := X) M _ d s.freshBase _ _ _ rest _
  have hws := labelStep_withStarts (T := T) (listOne := listOne) (tsrc := tsrc) E1.1.2 Wc.wf
    (bornStarts Bn) (BornFrom s.freshBase 8) L₂
    (fun e he => by
      refine ⟨fun hm => not_bornFrom (facts.slots e hm) he, fun hm => ?_, fun st hst e' => ?_⟩
      · obtain ⟨ev, hev, iv, hiv, rfl⟩ := mem_recordNames hm
        rcases List.mem_append.mp hev with hev | hev
        · rw [MacroState.wiring_afterMove, List.append_nil] at hev
          have lt := s.recordName_lt_freshBase hev hiv
          obtain ⟨k, j, -, e''⟩ := he
          rw [e''] at lt
          unfold sweepName at lt
          omega
        · exact not_bornFrom (facts.record.names ev hev iv hiv) he
      · have lt := startsBelow_of_named shape.strands st hst
        obtain ⟨k, j, -, e''⟩ := he
        rw [e', e''] at lt
        unfold sweepName at lt
        omega)
    (fun st hst => by
      obtain ⟨p, hp, hst'⟩ := List.mem_flatMap.mp hst
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hst'
      exact bornIn p hp)
    (fun e he => by simp only [hL₂, he, ↓reduceIte])
    (fun e he => by
      simp only [hL₂, he, ↓reduceIte]
      exact (startsLabelled_bornStarts_length bornNodup e).symm)
    (fun e _ i t ht => startsLabelled_bornStarts_get bornNodup e i t ht)
  obtain ⟨E2, own₂⟩ := hws
  -- the state after the clearing with the starts of the born wires has the label invariants
  have hRLg : T.RouteLabels listOne tsrc (s₁.withStarts (bornStarts Bn)) :=
    ((E0.route.trans E1.route).trans E2.route).1 hRL
  have hBg : ∀ k j, 8 ≤ k → L₂ (sweepName s.freshBase k j) =
      entranceLabel (bornWb (X.chordBorn M D d s.freshBase (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length) (T.tag3Interior M D₀ d s.freshBase s.1.1.length) rest
        (bigonIO (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
          (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)))) (sweepName s.freshBase k j) := fun k j hk => by
    simp only [hL₂, show BornFrom s.freshBase 8 (sweepName s.freshBase k j) from ⟨k, j, hk, rfl⟩, ↓reduceIte]
    rfl
  have recg : WiringWellFormed ((s₁.withStarts (bornStarts Bn)).wiring ++ Ei) := by
    show WiringWellFormed (s.wiring ++ [] ++ Ec ++ Ei)
    have r : WiringWellFormed ((s.wiring ++ [] ++ Ec ++ Ei) ++ Eb) := by
      simpa only [List.append_nil, List.append_assoc] using recAll
    exact wiringWellFormed_of_append_left r
  -- the gather of the interior and the bundling
  have hP := FoldedExtraction.nodeCutSum_chordGather_bundle listOne tsrc rail htr hvac holdT FJ FS facts wf₀ slots₀ bg
    C' kinds recNodes opp based oldP hdisks hold₀ opp₀ onceD (Pg := Gp) rfl done.1 done.2.1
    (st := s₁.withStarts (bornStarts Bn)) rfl
    recg E2.1.2 hBg own₂ hRLg
  -- the clearing keeps the circle cuts of the old nodes, and they are those of the state
  have hClear : nodeCutSum listOne tsrc rail D.m.1 D.old = nodeCutSum listOne tsrc rail D₀.m.1 D₀.old :=
    facts.record.nodeCutSum_old listOne tsrc rail fun v hv recipe hr =>
      W₀'.wf.recipes v (W₀'.nodes.symm.subset (List.mem_append_right _ hv)) recipe hr
  have hStart : nodeCutSum listOne tsrc rail D₀.m.1 D₀.old = nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 := by
    rw [W.nodeCutSum_eq listOne tsrc rail s.1.1]
    show nodeCutSum listOne tsrc rail (s.1.1 ++ [WordNode.empty]) old = _
    exact nodeCutSum_append listOne tsrc rail [WordNode.empty] fun v hv recipe hr =>
      shape.wellFormed.recipes v (W.nodes.symm.subset (List.mem_append_right _ hv)) recipe hr
  -- the born wires, at most two of one letter each
  have hbsz := T.tag3Born_size X M D₀ d s.freshBase s.1.1.length rest
  obtain ⟨bl, bw⟩ := hbsz
  have hbs : (bornStarts Bn).length ≤ 2 := (length_bornStarts bw).trans_le bl
  have hstr : (s₁.withStarts (bornStarts Bn)).strands.length = s.strands.length + (bornStarts Bn).length :=
    List.length_append
  have Gw := G.written
  have eG : T.bundleCornerD M Gp.1 (M.bigonQ d) s.freshBase Gp.2.1 s.1.1.length =
      T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest := rfl
  simp only [eG] at hP Gw CA
  exact ⟨tag3Gather_arith hP hClear hStart hstr hbs, Gw, CA⟩

/-- **The move of tag 3 on a white bigon adds at most two circle cuts per strand start and four** and `gatherPoly` of
the interior of the chord the clearing reads (Theorem 14.10 and Lemmas 14.20 and 14.23): the clearing and
the gather (`Shape.tag3Gather_circle`), then the move on the chord, which keeps them
(`nodeCutSum_tag3StateChord`). At the host ribbons and COPY legs of a route-typed shape with the label invariants, and
roots, stems and fringe leaves of written data of it with a face assignment of its stems; given the strand
correspondence of the fusion, when the transport continues the letters it copies, the vacua and the old labels have no
table source and the owner recipes of the old nodes continue every letter at most once. -/
theorem Shape.tag3State_circle [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (htr : T.TransportContinues listOne tsrc) (hvac : ∀ s', ∀ ω ∈ T.vacua s', ∀ j, tsrc ω 0 1 j = none)
    (holdT : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1 listOne tsrc) (hRL : T.RouteLabels listOne tsrc s) :
    nodeCutSum listOne tsrc rail (T.tag3State X M hostIn legs root stem fringe d s).1.1
        (T.tag3State X M hostIn legs root stem fringe d s).1.2.2 ≤
      nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 + 2 * s.strands.length + 4 +
        gatherPoly (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
          s.1.1.length)
          (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
            s.1.1.length) (sweepName s.freshBase 5 4)
            (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
              s.1.1.length)) := by
  have h1 := Shape.tag3Gather_circle listOne tsrc rail X entrance M s hostIn legs physical old shape col sh bg P typed
    vacOne vacTypes vacPorts cupsOld W F htr hvac holdT FJ FS once hRL
  obtain ⟨rest, hb, Wg₀, CA⟩ := h1
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  set Gb := T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest with hGb
  set s₂ := T.tag3GatherState X M D₀ d rest s with hs₂
  have Wg : WrittenData T M s₂.1 Gb.hostIn Gb.legs (T.stemPhysical M Gb.root Gb.stem Gb.fringe) Gb.old Gb.root
      Gb.stem Gb.fringe := Wg₀
  have hChord := nodeCutSum_tag3StateChord listOne tsrc rail Wg bg CA col' sh' step
  have e : T.tag3State X M hostIn legs root stem fringe d s = T.tag3StateFrom X M D₀ d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  have eF : T.tag3StateFrom X M D₀ d rest s = T.tag3StateChord M Gb.hostIn Gb.root Gb.legs Gb.fringe d
      (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4)
      (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 3)
      (sweepName s.freshBase (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 4)
      (((T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).1.stem (M.bigonQ d)).map (·.1))
      ((T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.2 ++
        [gatherJunction M (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).1 d s.freshBase
          (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1 s.1.1.length]) s₂ := rfl
  have hm₂ : s₂.1 = Gb.m := rfl
  have hc := clearData₀_sameCore s hostIn legs old [] root stem fringe rf (fun _ => 0)
  rw [← T.tag3Interior_eq M hc d s.freshBase s.1.1.length, ← T.tag3ClearedW_eq M hc d s.freshBase s.1.1.length, e, eF,
    hChord, hm₂]
  exact hb

end ReplayTable

end SymPlGH.Record.Direct
