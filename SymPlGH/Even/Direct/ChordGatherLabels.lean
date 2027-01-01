module

public import SymPlGH.Even.Direct.GatherStepLabels
public import SymPlGH.Even.Direct.GatherBigonTwo

/-!
# The label invariants along the gather of the interior of a chord

Theorem 14.10 and Lemmas 14.11 and 14.23. The gather of the interior of a chord before the bundling
(`chordGatherPre`) carries the
label invariants along its run from the data after the clearing, with the born wires of the gather
(`ReplayTable.FoldedExtraction.chordGather_one_labels` on one disk,
`ReplayTable.FoldedExtraction.chordGather_two_labels` on two): each fusion, given the strand correspondence of the
fusion, and each ungluing and exit of the vacuum of a gathered owner (`GatherLabels.exitOwner`) extends the run. The
bundling of the stem of `Q` from the corner extends it once more (`GatherDone.finishChord_labels`), no wire being born
at its step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

namespace ReplayTable

variable {X : T.FoldedExtraction}

/-- **The ungluing and exit of the vacuum of a gathered owner extend the run** (Section 14): the
owner `v`, its last factor the vacuum `ω` on its current, unglued onto the born wire of the slot `0` of the step `kk`,
which carries the current, and the vacuum moved out through the last strip of the stem of `Q`, no wire being born on
the second wire of the exit; the facts of the gather at the data before the steps give their data, and the old labels
have no table source. -/
theorem GatherLabels.exitOwner {ws : WordProgram} {M : LiveMap} {D₀ D₁ D : ClearData} {b k₀ k₁ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E E' : List WiringEvent} {sc : K} (LG : T.GatherLabels listOne tsrc D₁ D b k₀ kk B E)
    (G : X.GatherFacts ws M D₀ D b k₁ kk e₀ B E' sc) (opp₀ : OldOpposite T.oldLetters D₀.m)
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none) {d : ℕ} (bg : M.WhiteBigonAt d)
    (pre : List StripLink) (y₁ y₂ : ℕ)
    (hstem : D.stem (M.bigonQ d) = pre ++ [(y₁,y₂,legName (M.name (M.bigonQ d)),false)])
    (v : MacroVertex) (rest : List MacroVertex) (hv₀ : D.old.Perm (v :: rest)) {vb J : Expr} {ω x y : ℕ}
    (hv : v.1 = .inr (.comp (.tensor vb (.coupon ω x y)) J)) (gv : T.GatherNode D.m v)
    (hx : D.m.1.word x = []) (hb : vb.src D.m.1 = []) (hsrc : J.src D.m.1 = vb.tgt D.m.1 ++ D.m.1.word y)
    (htgt : J.tgt D.m.1 = v.2.flatMap (portWord (macroWord D.m))) (yWord : D.m.1.word y = [(X.vacLetter ω,true)])
    (hf : ∀ p ∈ v.2, M.SameFace (M.pair (M.bigonQ d)) (D.rf p.1) ∧ M.SameFace (D.rf p.1) (M.pair (M.bigonQ d)))
    (bornR : (B (sweepName b kk 0)).map Prod.fst = [(X.vacLetter ω,true)])
    (unbornR'' : B (sweepName b (kk + 1) 1) = []) :
    T.GatherLabels listOne tsrc D₁ (T.exitD M (unglueD D v rest vb J (X.currentCup ω) ω x y (sweepName b kk 0)
      (M.pair (M.bigonQ d))) (M.bigonQ d) pre y₁ y₂ ω (sweepName b kk 0) (sweepName b (kk + 1) 0)
      (sweepName b (kk + 1) 1)) b k₀ (kk + 2) B (E ++ exitEvents (sweepName b kk 0) 1 (sweepName b (kk + 1) 1)) := by
  set Q := M.bigonQ d with hQ
  set r := sweepName b kk 0 with hr
  set D₂ := unglueD D v rest vb J (X.currentCup ω) ω x y r (M.pair Q) with hD₂
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := G.written
  have col := W.coloured
  obtain ⟨⟨-, qB, -, -⟩, ⟨-, qS, -, -⟩, -, -⟩ := bg.byShore col W.shored
  have hω : ω ∈ T.vacua false := (gv.2.2.1 _ hv).vacua_last
  have hω' : ω ∈ T.vacua (!M.shore Q) := by rw [qS]; exact hω
  have hκ : ∀ u t, Valid T.alphabet.dim (WordNode.dualWord (D.m.1.word y)) u → Valid T.alphabet.dim (D.m.1.word y) t →
      T.alphabet.coupon (X.currentCup ω) [] (WordNode.dualWord (D.m.1.word y) ++ D.m.1.word y) (u ++ t) [] =
        if t = u.reverse then 1 else 0 := by
    rw [yWord]; exact X.cup_entries hω
  have fresh : r ∉ D.m.2.1.map Prod.fst := G.slots.fresh 0
  have fWhite : M.count ≠ 0 → M.pair Q ∈ M.darts ∧ M.black (M.pair Q) = false := fun _ =>
    ⟨List.mem_range.mpr (col.pair_white qB).1, (col.pair_white qB).2⟩
  have hn : D.m.2.2.Perm (v :: ((M.corners T.L D.hostIn ++ M.copies T.L D.legs ++
      ([] : List (List ℕ)).map (copyNode T.L) ++ T.stemPhysical M D.root D.stem D.fringe) ++ rest)) :=
    (W.nodes.trans ((List.Perm.refl _).append hv₀)).trans List.perm_middle
  have rWord : macroWord D₂.m r = D.m.1.word y :=
    (unglueWriteLast_spec T.alphabet D.m W.wf hn hv hx hb hsrc htgt fresh hκ (by rw [yWord]; rfl)).2.2.2.2.1
  have oldY : ∀ a ∈ D.m.1.word y, a.1 ∈ T.oldLetters := by
    rw [yWord]
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact X.letterOld false ω hω
  have G₂ := G.unglue v rest hv₀ hv gv hx hb hsrc htgt yWord (M.pair Q) hf fWhite 0 bornR
  have vac : ((.inl ω,[(r,false)]) : MacroVertex) ∈ D₂.old := by
    show _ ∈ rest ++ [_, _]
    simp
  have oldR : ∀ a ∈ macroWord D₂.m r, a.1 ∈ T.oldLetters := by rw [rWord]; exact oldY
  have len : (macroWord D₂.m r).length = 1 := by rw [rWord, yWord]; rfl
  have hstem₂ : D₂.stem Q = pre ++ [(y₁,y₂,legName (M.name Q),false)] := hstem
  have LG₂ := LG.unglue G.written G.slots (G.record.opposite opp₀) hold v rest hv₀ (M.pair Q) 0 hv hω hx hb hsrc
    htgt yWord bornR
  have LG₃ := LG₂.exit G₂.written G₂.slots (G₂.record.opposite opp₀) qB pre y₁ y₂ hstem₂ hω' vac oldR unbornR''
  rw [len] at LG₃
  exact LG₃

namespace FoldedExtraction

/-- The fusion of a disk extends the word program. -/
theorem DiskFuse.prog_ext {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) :
    ∃ more : WordProgram, (X.fuseD D O rest IO Bd).m.1 = D.m.1 ++ more := by
  obtain ⟨-, -, -, -, -, -, -, -, prog, -, -, -⟩ := X.fuseWrite_spec D.m O IO Bd hW.wf (fuseD_nodes M D hW H.hold)
    H.kinds H.ports H.nd H.bd_out H.bdNd (fuseD_inNames M D hW H.hold H.ports) H.oldBased H.plane H.joined
  exact ⟨_, prog⟩

/-- **The bundling of a gathered bigon extends the run of the gather** (Theorem 14.10 and
Lemma 14.23): no wire is born at its
step. -/
theorem GatherDone.finishChord_labels {ws : WordProgram} {M : LiveMap} {D₀ : ClearData} {b e₀ : ℕ}
    {E : List WiringEvent} {d e₁ u : ℕ} {Bn : List (ℕ × Word)} {P : ClearData × ℕ × List MacroVertex} {sc : K}
    (done : X.GatherDone ws M D₀ b e₀ E d e₁ u Bn P sc) (bg : M.WhiteBigonAt d) {D₁ : ClearData} {k₀ : ℕ}
    {E' : List WiringEvent}
    (LG : T.GatherLabels listOne tsrc D₁ P.1 b k₀ P.2.1 (entranceLabel fun e => (Bn.lookup e).getD []) E') :
    T.GatherLabels listOne tsrc D₁ (T.bundleCornerD M P.1 (M.bigonQ d) b P.2.1 e₀) b k₀ (P.2.1 + 1)
      (entranceLabel fun e => (Bn.lookup e).getD [])
      (E' ++ bundleEventsD P.1.m (revLinks (P.1.root (M.bigonQ d)) (P.1.stem (M.bigonQ d))) b P.2.1) := by
  obtain ⟨G, GA, -, born⟩ := done
  have W : WrittenData T M P.1.m P.1.hostIn P.1.legs (T.stemPhysical M P.1.root P.1.stem P.1.fringe) P.1.old
      P.1.root P.1.stem P.1.fringe := G.written
  obtain ⟨⟨-, qB, -, -⟩, -, -, -⟩ := bg.byShore W.coloured W.shored
  exact LG.bundleCorner G.written qB GA.ne G.slots G.empty G.helen fun j => entranceLabel_of_nil (born j)

/-- **The gather of the interior of a chord on one disk carries the label invariants**
(Theorem 14.10 and Lemmas 14.11 and 14.23): from the data after the clearing, whose interior is one
disk with `u` and `w`
linked through it beside the other old nodes `rest`, along the run of the gather before the bundling with its born
wires, given the strand correspondence of the fusion, when the transport continues the letters it copies, the old labels
have no table source and the owner recipes of the old nodes continue every letter at most once. -/
theorem chordGather_one_labels {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) (opp₀ : OldOpposite T.oldLetters D₀.m)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold' : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc) :
    T.GatherLabels listOne tsrc D (X.chordGatherPre M D d b u w Oold rest IO).1 b 8
      (X.chordGatherPre M D d b u w Oold rest IO).2.1
      (entranceLabel fun e => ((X.chordBorn M D d b u w Oold rest IO).lookup e).getD [])
      (X.chordEvents M D d b u w Oold rest IO) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  obtain ⟨⟨fu, fu'⟩, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
  have H := X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold
  have row := H.row S.written
  set Bd : List (ℕ × Bool) := [(u,false),(w,true)] with hBd
  set D₁ := X.fuseD D Oold rest IO Bd with hD₁
  set O₁ := X.fusedOwner D.m Oold IO Bd with hO₁
  have onceO : ∀ v ∈ Oold, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc := fun v hv =>
    once v (hold.symm.subset (List.mem_append_left _ hv))
  cases hfa : (X.fusedNode D.m Oold IO Bd).2.fa with
  | none =>
    have hfa' : (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.fa = none := hfa
    have hP : X.chordGatherPre M D d b u w Oold rest IO = (D₁, 8, [O₁]) := by
      simp only [chordGatherPre, link, ↓reduceIte, ownerGatherD, ownerAfter, hfa']
      try rfl
    have hB : X.chordBorn M D d b u w Oold rest IO = [] := by
      simp only [chordBorn, link, ↓reduceIte, ownerBorn, hfa']
    have hE : X.chordEvents M D d b u w Oold rest IO = [] := by
      simp only [chordEvents, link, ↓reduceIte, ownerEvents, hfa']
    rw [hP, hB, hE]
    exact (GatherLabels.start S.written b 8 _).fuse S.written H htr hold' FJ FS onceO
  | some ω =>
    obtain ⟨hv, hx, hb, hsrc, htgt, yWord, -⟩ := H.lastFactor S.written hfa
    set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ω,true)] (fun _ => []) with hWb
    have off : ∀ k j, k ≠ 8 → Wb (sweepName b k j) = [] := fun k j h8 => by rw [hWb, bornWords_off j _ _ h8]
    have born₀ : ∀ k j, k < 8 → entranceLabel Wb (sweepName b k j) = [] := fun k j hk =>
      entranceLabel_of_nil (off k j (by omega))
    have bornR : (entranceLabel Wb (sweepName b 8 0)).map Prod.fst = [(X.vacLetter ω,true)] :=
      bornWords_label b 8 _ _
    have unbornR'' : entranceLabel Wb (sweepName b (8 + 1) 1) = [] := entranceLabel_of_nil (off 9 1 (by omega))
    have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) born₀).fuseDisk H
    have gv := H.fusedGather S.written
    have hold₁ : D₁.old.Perm (O₁ :: rest) := List.perm_append_comm
    have hf : ∀ p ∈ O₁.2, M.SameFace (M.pair (M.bigonQ d)) (D₁.rf p.1) ∧
        M.SameFace (D₁.rf p.1) (M.pair (M.bigonQ d)) := by
      rw [row]
      intro p hp
      simp only [hBd, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨fu, fu'⟩
      · exact ⟨fw, fw'⟩
    have hstem₁ : D₁.stem (M.bigonQ d) = [] ++ [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
    have LG₃ := ((GatherLabels.start S.written b 8 (entranceLabel Wb)).fuse S.written H htr hold' FJ FS
      onceO).exitOwner G₁ opp₀ hold' bg [] w e₃ hstem₁ O₁ rest hold₁ hv gv hx hb hsrc htgt yWord hf bornR unbornR''
    have hfa' : (X.fusedNode D.m Oold IO [(u,false),(w,true)]).2.fa = some ω := hfa
    have hP : X.chordGatherPre M D d b u w Oold rest IO = (T.exitD M (unglueD D₁ O₁ rest
        (X.vexprE (X.fuseF D.m Oold IO Bd) (X.fusedNode D.m Oold IO Bd).2.fb) (X.fusedNode D.m Oold IO Bd).2.map
        (X.currentCup ω) ω (X.fuseF D.m Oold IO Bd).e₀ ((X.fuseF D.m Oold IO Bd).letter (X.vacLetter ω) true)
        (sweepName b 8 0) (M.pair (M.bigonQ d))) (M.bigonQ d) [] w e₃ ω (sweepName b 8 0) (sweepName b (8 + 1) 0)
        (sweepName b (8 + 1) 1), 8 + 2, [X.ownerAfter D b 8 Oold rest IO Bd]) := by
      simp only [chordGatherPre, link, ↓reduceIte, ownerGatherD, hfa', C.stemQ, lastLinkY₁, lastLinkY₂,
        List.dropLast_singleton, List.getLast?_singleton, Option.map_some, Option.getD_some]
      try rfl
    have hB : X.chordBorn M D d b u w Oold rest IO = [(sweepName b 8 0, [(X.vacLetter ω, true)])] := by
      simp only [chordBorn, link, ↓reduceIte, ownerBorn, hfa']
    have hE : X.chordEvents M D d b u w Oold rest IO = exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
      simp only [chordEvents, link, ↓reduceIte, ownerEvents, hfa']
    have hW : (fun e => (([(sweepName b 8 0, [(X.vacLetter ω, true)])] : List (ℕ × Word)).lookup e).getD []) = Wb :=
      funext fun e => by
        rw [lookup_born]
        rfl
    rw [hP, hB, hE, hW]
    rw [List.nil_append] at LG₃
    exact LG₃

/-- **The gather of the interior of a chord on two disks carries the label invariants**
(Theorem 14.10 and Lemmas 14.11 and 14.23): from the data after the clearing, whose inner sides are not joined through
the interior, the part joined to `u` a disk on `u` and the other part a disk on `w`, beside the other old nodes `rest`,
along the run of the gather before the bundling with its born wires, given the strand correspondence of the fusion,
when the transport continues the letters it copies, the old labels have no table source and the owner recipes of the
old nodes continue every letter at most once over every longer program. -/
theorem chordGather_two_labels {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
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
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold' : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ more : WordProgram, ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce (D.m.1 ++ more) listOne tsrc) :
    T.GatherLabels listOne tsrc D (X.chordGatherPre M D d b u w Oold rest IO).1 b 8
      (X.chordGatherPre M D d b u w Oold rest IO).2.1
      (entranceLabel fun e => ((X.chordBorn M D d b u w Oold rest IO).lookup e).getD [])
      (X.chordEvents M D d b u w Oold rest IO) := by
  have hP : X.chordGatherPre M D d b u w Oold rest IO = X.chordGatherTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordGatherPre, hl, ↓reduceIte]
  have hB : X.chordBorn M D d b u w Oold rest IO = X.chordBornTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordBorn, hl, ↓reduceIte]
  have hE : X.chordEvents M D d b u w Oold rest IO = X.chordEventsTwo M D d b u w (linkedPart Oold u)
      (unlinkedPart Oold u) rest (linkedNames IO Oold u) (unlinkedNames IO Oold u) := by
    simp only [chordEvents, hl, ↓reduceIte]
  rw [hP, hB, hE]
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
  have inOld : ∀ v ∈ Oold, v ∈ D.old := fun v hv => hold.symm.subset (List.mem_append_left _ hv)
  have inU : ∀ v ∈ Ou, v ∈ D.old := fun v hv => inOld v (split.symm.subset (List.mem_append_left _ hv))
  have inW : ∀ v ∈ Ow, v ∈ D.old := fun v hv => inOld v (split.symm.subset (List.mem_append_right _ hv))
  have onceW : ∀ v ∈ Ow, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc := fun v hv r hr => by
    simpa using once [] v (inW v hv) r hr
  obtain ⟨⟨fu, fu'⟩, ⟨fw, fw'⟩⟩ := chordSides_face S.written S.faces bg C
  have rowW := Hw.row S.written
  set D₁ := X.fuseD D Ow (Ou ++ rest) IOw [(w,true)] with hD₁
  set Ow₁ := X.fusedOwner D.m Ow IOw [(w,true)] with hOw₁
  obtain ⟨m₁, hm₁⟩ := Hw.prog_ext S.written
  have W₁ : D₁.Written T M := ((GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
    fun _ _ _ => entranceLabel_of_nil rfl).fuseDisk Hw).written
  have hstem₁ : D.stem (M.bigonQ d) = [] ++ [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  have stemQ₀ : D.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none =>
    have onceU₁ : ∀ v ∈ Ou, ∀ r, v.1 = .inr r → r.TablesOnce D₁.m.1 listOne tsrc := fun v hv r hr => by
      rw [hm₁]
      exact once m₁ v (inU v hv) r hr
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] = (D₁, 8) := by
      simp only [ownerGatherD, hfw, hD₁]
    have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] = rest ++ [Ow₁] := by
      simp only [ownerRest, hfw, hOw₁]
    have hOwA : X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)] = Ow₁ := by
      simp only [ownerAfter, hfw, hOw₁]
    have rowU := Hu₁.row W₁
    set D₂ := X.fuseD D₁ Ou (rest ++ [Ow₁]) IOu [(u,false)] with hD₂
    set Ou₂ := X.fusedOwner D₁.m Ou IOu [(u,false)] with hOu₂
    have LG₂ : ∀ B : ℕ → LabelledWord, T.GatherLabels listOne tsrc D D₂ b 8 8 B [] := fun B =>
      ((GatherLabels.start S.written b 8 B).fuse S.written Hw htr hold' FJ FS onceW).fuse W₁ Hu₁ htr hold' FJ FS
        onceU₁
    cases hfu : (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fa with
    | none =>
      have hgu : X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = (D₂, 8) := by
        simp only [ownerGatherD, hfu, hD₂]
      have hOuA : X.ownerAfter D₁ b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = Ou₂ := by
        simp only [ownerAfter, hfu, hOu₂]
      have hP' : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = (D₂, 8, [Ow₁, Ou₂]) := by
        simp only [chordGatherTwo, hgw, hrestU, hOwA, hgu, hOuA]
      have hB' : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = [] := by
        simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.append_nil]
      have hE' : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw = [] := by
        simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu, List.append_nil]
      rw [hP', hB', hE']
      exact LG₂ _
    | some ωu =>
      set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ωu,true)] (fun _ => []) with hWb
      have born₀ : ∀ k j, k < 8 → entranceLabel Wb (sweepName b k j) = [] := fun k j hk =>
        entranceLabel_of_nil (by rw [hWb, bornWords_off j _ _ (by omega)])
      have bR := bornWords_label b 8 [(X.vacLetter ωu,true)] (fun _ => [])
      have uR'' : entranceLabel Wb (sweepName b (8 + 1) 1) = [] :=
        entranceLabel_of_nil (by rw [hWb, bornWords_off 1 _ _ (by omega)])
      have G₂ := ((GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) born₀).fuseDisk Hw).fuseDisk Hu₁
      obtain ⟨hv, hx, hb, hsrc, htgt, yWord, -⟩ := Hu₁.lastFactor W₁ hfu
      have gv := Hu₁.fusedGather W₁
      have hold₂ : D₂.old.Perm (Ou₂ :: (rest ++ [Ow₁])) := List.perm_append_comm
      have hf : ∀ p ∈ Ou₂.2, M.SameFace (M.pair (M.bigonQ d)) (D₂.rf p.1) ∧
          M.SameFace (D₂.rf p.1) (M.pair (M.bigonQ d)) := by
        rw [rowU]
        intro p hp
        rw [List.mem_singleton.mp hp]
        exact ⟨fu, fu'⟩
      have LG₄ := (LG₂ (entranceLabel Wb)).exitOwner G₂ opp₀ hold' bg [] w e₃ hstem₁ Ou₂ (rest ++ [Ow₁]) hold₂ hv gv hx
        hb hsrc htgt yWord hf bR uR''
      have stem₁ : D₁.stem (M.bigonQ d) = [(w,e₃,legName (M.name (M.bigonQ d)),false)] := C.stemQ
      have hgu : X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)] = (T.exitD M (unglueD D₂ Ou₂
          (rest ++ [Ow₁]) (X.vexprE (X.fuseF D₁.m Ou IOu [(u,false)]) (X.fusedNode D₁.m Ou IOu [(u,false)]).2.fb)
          (X.fusedNode D₁.m Ou IOu [(u,false)]).2.map (X.currentCup ωu) ωu (X.fuseF D₁.m Ou IOu [(u,false)]).e₀
          ((X.fuseF D₁.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
          (M.bigonQ d) [] w e₃ ωu (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1), 8 + 2) := by
        simp only [ownerGatherD, hfu, stem₁, lastLinkY₁, lastLinkY₂, List.dropLast_singleton,
          List.getLast?_singleton, Option.map_some, Option.getD_some]
        try rfl
      have hP₁ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 =
          (X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)]).1 := by
        simp only [chordGatherTwo, hgw, hrestU]
      have hP₂ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).2.1 =
          (X.ownerGatherD M D₁ d b 8 Ou (rest ++ [Ow₁]) IOu [(u,false)]).2 := by
        simp only [chordGatherTwo, hgw, hrestU]
      have hB' : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = [(sweepName b 8 0, [(X.vacLetter ωu, true)])] := by
        simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.nil_append]
      have hE' : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
          exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
        simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu, List.nil_append]
      have hW : (fun e => (([(sweepName b 8 0, [(X.vacLetter ωu, true)])] : List (ℕ × Word)).lookup e).getD []) =
          Wb := funext fun e => by
        rw [lookup_born]
        rfl
      rw [hP₁, hP₂, hgu, hB', hE', hW]
      rw [List.nil_append] at LG₄
      exact LG₄
  | some ωw =>
    set Ow₁' : MacroVertex := (.inr (unglueLast (X.currentCup ωw) (X.fuseF D.m Ow IOw [(w,true)]).e₀
      (D₁.m.1.length + 1) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
      (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map
      ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) D₁.m.1.length),
      Ow₁.2 ++ [(sweepName b 8 0,true)]) with hOw₁'
    set D₃ := T.exitD M (unglueD D₁ Ow₁ (Ou ++ rest) (X.vexprE (X.fuseF D.m Ow IOw [(w,true)])
      (X.fusedNode D.m Ow IOw [(w,true)]).2.fb) (X.fusedNode D.m Ow IOw [(w,true)]).2.map (X.currentCup ωw) ωw
      (X.fuseF D.m Ow IOw [(w,true)]).e₀
      ((X.fuseF D.m Ow IOw [(w,true)]).letter (X.vacLetter ωw) true) (sweepName b 8 0) (M.pair (M.bigonQ d)))
      (M.bigonQ d) [] w e₃ ωw (sweepName b 8 0) (sweepName b (8 + 1) 0) (sweepName b (8 + 1) 1) with hD₃
    set rest₃ : List MacroVertex := (rest ++ [Ow₁']) ++ [(.inl ωw,[(sweepName b (8 + 1) 1,false)])] with hrest₃
    have hgw : X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w,true)] = (D₃, 8 + 2) := by
      simp only [ownerGatherD, hfw, stemQ₀, lastLinkY₁, lastLinkY₂, List.dropLast_singleton, List.getLast?_singleton,
        Option.map_some, Option.getD_some]
      try rfl
    have hOwA : X.ownerAfter D b 8 Ow (Ou ++ rest) IOw [(w,true)] = Ow₁' := by
      simp only [ownerAfter, hfw]
      try rfl
    have hrestU : X.ownerRest D b 8 Ow (Ou ++ rest) rest IOw [(w,true)] = rest₃ := by
      simp only [ownerRest, hfw, hOwA]
      try rfl
    -- the gather of the owner on `w`, for born words carrying its current at the step `8`
    obtain ⟨hvW, hxW, hbW, hsrcW, htgtW, yWordW, -⟩ := Hw.lastFactor S.written hfw
    have gvW := Hw.fusedGather S.written
    have hold₁ : D₁.old.Perm (Ow₁ :: (Ou ++ rest)) := List.perm_append_comm
    have hfW : ∀ p ∈ Ow₁.2, M.SameFace (M.pair (M.bigonQ d)) (D₁.rf p.1) ∧
        M.SameFace (D₁.rf p.1) (M.pair (M.bigonQ d)) := by
      rw [rowW]
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨fw, fw'⟩
    have wLab : ∀ Wb : ℕ → Word, (∀ k j, k < 8 → Wb (sweepName b k j) = []) →
        Wb (sweepName b 8 0) = [(X.vacLetter ωw,true)] → Wb (sweepName b (8 + 1) 1) = [] →
        T.GatherLabels listOne tsrc D D₃ b 8 (8 + 2) (entranceLabel Wb)
          (exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1)) := by
      intro Wb h0 h8 h9
      have G₁ := (GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel Wb) fun k j hk =>
        entranceLabel_of_nil (h0 k j hk)).fuseDisk Hw
      have LG₃ := ((GatherLabels.start S.written b 8 (entranceLabel Wb)).fuse S.written Hw htr hold' FJ FS
        onceW).exitOwner G₁ opp₀ hold' bg [] w e₃ hstem₁ Ow₁ (Ou ++ rest) hold₁ hvW gvW hxW hbW hsrcW htgtW yWordW hfW
        (by rw [entranceLabel_words, h8]) (entranceLabel_of_nil h9)
      rw [List.nil_append] at LG₃
      exact LG₃
    -- the disk on `u` stays a disk the fusion takes, over an extended program
    obtain ⟨W₃, Hu₃, rfU⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
    simp only [hgw, hrestU] at W₃ Hu₃ rfU
    obtain ⟨-, -, -, ⟨m₃, hm₃⟩, -, -⟩ := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw
      (bornWords b 8 [(X.vacLetter ωw,true)] fun _ => []) (fun k j hk => by rw [bornWords_off j _ _ (by omega)])
      (bornWords_born b 8 _ _) (bornWords_off 1 _ _ (by omega))
    simp only [hgw] at hm₃
    have onceU₃ : ∀ v ∈ Ou, ∀ r, v.1 = .inr r → r.TablesOnce D₃.m.1 listOne tsrc := fun v hv r hr => by
      rw [hm₃, hm₁, List.append_assoc]
      exact once _ v (inU v hv) r hr
    have rowU := Hu₃.row W₃
    have stemQ₃ : D₃.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false),
        (sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := by
      show Function.update D.stem (M.bigonQ d) _ (M.bigonQ d) = _
      rw [Function.update_self]
      rfl
    set D₄ := X.fuseD D₃ Ou rest₃ IOu [(u,false)] with hD₄
    set Ou₄ := X.fusedOwner D₃.m Ou IOu [(u,false)] with hOu₄
    cases hfu : (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fa with
    | none =>
      have LG₄ := (wLab (bornWords b 8 [(X.vacLetter ωw,true)] fun _ => [])
        (fun k j hk => by rw [bornWords_off j _ _ (by omega)]) (bornWords_born b 8 _ _)
        (bornWords_off 1 _ _ (by omega))).fuse W₃ Hu₃ htr hold' FJ FS onceU₃
      have hgu : X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)] = (D₄, 8 + 2) := by
        simp only [ownerGatherD, hfu, hD₄]
      have hOuA : X.ownerAfter D₃ b (8 + 2) Ou rest₃ IOu [(u,false)] = Ou₄ := by
        simp only [ownerAfter, hfu, hOu₄]
      have hP' : X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw = (D₄, 8 + 2, [Ow₁', Ou₄]) := by
        simp only [chordGatherTwo, hgw, hrestU, hOwA, hgu, hOuA]
      have hB' : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw = [(sweepName b 8 0, [(X.vacLetter ωw, true)])] := by
        simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.append_nil]
      have hE' : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
          exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) := by
        simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu, List.append_nil]
      have hW : (fun e => (([(sweepName b 8 0, [(X.vacLetter ωw, true)])] : List (ℕ × Word)).lookup e).getD []) =
          bornWords b 8 [(X.vacLetter ωw,true)] fun _ => [] := funext fun e => by
        rw [lookup_born]
        rfl
      rw [hP', hB', hE', hW]
      exact LG₄
    | some ωu =>
      set Wb : ℕ → Word := bornWords b 8 [(X.vacLetter ωw,true)]
        (bornWords b 10 [(X.vacLetter ωu,true)] fun _ => []) with hWb
      have offU : ∀ k j, k ≠ 8 → Wb (sweepName b k j) =
          bornWords b 10 [(X.vacLetter ωu,true)] (fun _ => []) (sweepName b k j) := fun k j h8 =>
        bornWords_off j _ _ h8
      have h0 : ∀ k j, k < 8 → Wb (sweepName b k j) = [] := fun k j hk => by
        rw [offU k j (by omega), bornWords_off j _ _ (by omega)]
      have h9 : Wb (sweepName b (8 + 1) 1) = [] := by rw [offU 9 1 (by omega), bornWords_off 1 _ _ (by omega)]
      obtain ⟨G₃, -⟩ := chordGather_two_exit S wf₀ slots₀ bg C Hw hfw Wb h0 (bornWords_born b 8 _ _) h9
      simp only [hgw, hOwA] at G₃
      have bRu : (entranceLabel Wb (sweepName b 10 0)).map Prod.fst = [(X.vacLetter ωu,true)] := by
        rw [entranceLabel_words, offU 10 0 (by omega)]
        exact bornWords_born b 10 _ _
      have uRu'' : entranceLabel Wb (sweepName b (10 + 1) 1) = [] :=
        entranceLabel_of_nil (by rw [offU 11 1 (by omega), bornWords_off 1 _ _ (by omega)])
      have G₄ := G₃.fuseDisk Hu₃
      obtain ⟨hv, hx, hb, hsrc, htgt, yWord, -⟩ := Hu₃.lastFactor W₃ hfu
      have gv := Hu₃.fusedGather W₃
      have hold₄ : D₄.old.Perm (Ou₄ :: rest₃) := List.perm_append_comm
      have hf : ∀ p ∈ Ou₄.2, M.SameFace (M.pair (M.bigonQ d)) (D₄.rf p.1) ∧
          M.SameFace (D₄.rf p.1) (M.pair (M.bigonQ d)) := by
        rw [rowU]
        intro p hp
        rw [List.mem_singleton.mp hp]
        show M.SameFace _ (D₃.rf u) ∧ M.SameFace (D₃.rf u) _
        rw [rfU]
        exact ⟨fu, fu'⟩
      have hstem₄ : D₄.stem (M.bigonQ d) = [(w,e₃,sweepName b (8 + 1) 0,false)] ++
          [(sweepName b 8 0,sweepName b (8 + 1) 1,legName (M.name (M.bigonQ d)),false)] := stemQ₃
      have LG₆ := ((wLab Wb h0 (bornWords_born b 8 _ _) h9).fuse W₃ Hu₃ htr hold' FJ FS onceU₃).exitOwner
        (kk := 8 + 2) G₄ opp₀ hold' bg [(w,e₃,sweepName b (8 + 1) 0,false)] (sweepName b 8 0)
        (sweepName b (8 + 1) 1) hstem₄ Ou₄ rest₃ hold₄ hv gv hx hb hsrc htgt yWord hf bRu uRu''
      have hgu : X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)] = (T.exitD M (unglueD D₄ Ou₄ rest₃
          (X.vexprE (X.fuseF D₃.m Ou IOu [(u,false)]) (X.fusedNode D₃.m Ou IOu [(u,false)]).2.fb)
          (X.fusedNode D₃.m Ou IOu [(u,false)]).2.map (X.currentCup ωu) ωu (X.fuseF D₃.m Ou IOu [(u,false)]).e₀
          ((X.fuseF D₃.m Ou IOu [(u,false)]).letter (X.vacLetter ωu) true) (sweepName b (8 + 2) 0)
          (M.pair (M.bigonQ d))) (M.bigonQ d) [(w,e₃,sweepName b (8 + 1) 0,false)] (sweepName b 8 0)
          (sweepName b (8 + 1) 1) ωu (sweepName b (8 + 2) 0) (sweepName b (8 + 2 + 1) 0)
          (sweepName b (8 + 2 + 1) 1), 8 + 2 + 2) := by
        simp only [ownerGatherD, hfu, stemQ₃, lastLinkY₁, lastLinkY₂, List.dropLast_cons_cons,
          List.dropLast_singleton, List.getLast?_cons_cons, List.getLast?_singleton, Option.map_some,
          Option.getD_some]
        try rfl
      have hP₁ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).1 =
          (X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)]).1 := by
        simp only [chordGatherTwo, hgw, hrestU]
      have hP₂ : (X.chordGatherTwo M D d b u w Ou Ow rest IOu IOw).2.1 =
          (X.ownerGatherD M D₃ d b (8 + 2) Ou rest₃ IOu [(u,false)]).2 := by
        simp only [chordGatherTwo, hgw, hrestU]
      have hB' : X.chordBornTwo M D d b u w Ou Ow rest IOu IOw =
          [(sweepName b 8 0, [(X.vacLetter ωw, true)]), (sweepName b (8 + 2) 0, [(X.vacLetter ωu, true)])] := by
        simp only [chordBornTwo, ownerBorn, hfw, hgw, hfu, List.cons_append, List.nil_append]
      have hE' : X.chordEventsTwo M D d b u w Ou Ow rest IOu IOw =
          exitEvents (sweepName b 8 0) 1 (sweepName b (8 + 1) 1) ++
            exitEvents (sweepName b (8 + 2) 0) 1 (sweepName b (8 + 2 + 1) 1) := by
        simp only [chordEventsTwo, ownerEvents, hfw, hgw, hfu]
      have hW : (fun e => (([(sweepName b 8 0, [(X.vacLetter ωw, true)]),
          (sweepName b (8 + 2) 0, [(X.vacLetter ωu, true)])] : List (ℕ × Word)).lookup e).getD []) = Wb :=
        funext fun e => by
          rw [lookup_born, hWb]
          congr 1
          funext e'
          rw [lookup_born]
          rfl
      rw [hP₁, hP₂, hgu, hB', hE', hW]
      exact LG₆

end FoldedExtraction

end ReplayTable

end SymPlGH.Record.Direct
