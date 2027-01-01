module

public import SymPlGH.Even.Direct.ChordSegLabels
public import SymPlGH.Even.Direct.White.WhiteBigonChordShape

/-!
# The label invariants through the move of a white bigon read as one chord

Theorem 14.10 and Lemmas 14.23 and 14.34. In a written
state the move on a white bigon read as one chord (`ReplayTable.tag3StateChord`) is the renaming of the legs of the
corners of the segment, which carry strand letters only (`labelStep_renamePhysical`), the empty word appended
(`extendWords_carries`), and the writer of the chord with the continuations of `e₃` onto the new `Y` ribbons, whose
hypotheses the written state gives (`ReplayTable.chordSegHyps_written`, `ChordSegHyps.routeStep`). So the move carries
the label invariants of a state (`ReplayTable.tag3StateChord_routeStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The renaming of the move moves only the legs of the corners of the segment** (Theorem 14.10): a ribbon of the
drawing it moves carries the strand letter of its corner. -/
theorem chordRename_moved (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    ∀ e ∈ m.ribbonNames, chordRename M fringe base d e ≠ e →
      macroWord m e ≠ [] ∧ ∀ a ∈ macroWord m e, a.1 ∉ T.oldLetters := by
  obtain ⟨-, -, -, fix, -⟩ := chordRename_written T W b base mod
  obtain ⟨-, -, -, -, -, DB, -, -, -⟩ := chordDarts_facts W.coloured W.shored b
  intro e he hne
  by_contra hno
  apply hne
  refine fix e (fun o ho h => hno ?_) fun k h => ?_
  · rw [h, WrittenData.legWord T W (DB o ho)]
    refine ⟨by simp, fun a ha => ?_⟩
    rw [List.mem_singleton] at ha
    rw [ha]
    cases M.shore o
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  · have := below e he
    have := chordFresh_ge base k 4
    omega

include W b in
/-- **The hypotheses of the writer of the chord in a written state** (Section 14): on the prepared drawing, the
interior made of old nodes, every old ribbon with ends of both flags and the old nodes reading old letters. -/
theorem chordSegHyps_written (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (opp : OldOpposite T.oldLetters m) (oldP : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (recNodes : ∀ v ∈ old, T.RecordNode m v) (p : MacroState) (hp : p.1 = chordPrepared M fringe base d m) :
    T.ChordSegHyps p ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
      ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) IO Oold
      (chordNamesOf M hostIn root d e₁ u w e₃ base) (macroWord m u) (macroWord m w) m.1.length (m.address e₃)
      (liveTerm M base 0 (M.face (M.bigonQ d))) (chordRest M fringe base d) := by
  obtain ⟨d', r⟩ := p
  obtain rfl : d' = chordPrepared M fringe base d m := hp
  obtain ⟨⟨pB, qB, -, -⟩, -, -, -⟩ := b.byShore W.coloured W.shored
  obtain ⟨inj, invol, -, -, -⟩ := chordRename_written T W b base mod
  set σ := chordRename M fringe base d with hσ
  have wfR : (m.rename σ).WellFormed := Macro.wellFormed_rename m W.wf _ inj
  have word₀ : ∀ x, macroWord (chordPrepared M fringe base d m) x = macroWord m (σ x) :=
    macroWord_chordPrepared M fringe base d m W.wf inj invol
  obtain ⟨wf₀, last, sub, freshSeg, rxX, ryY, segNd⟩ := chordSeg_writer T W b base below mod C
  obtain ⟨ndX, -, -, ndY, -, lyY⟩ := chordLegs_written T W b base below mod C
  obtain ⟨-, -, -, -, wu, we₁, ww, we₃, -, -, wa, wb, -, wts, oldU, oldW, -⟩ :=
    chordPrepared_words T W b base below mod C
  rw [chordSeg_eq] at wts
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have we₃m : macroWord m e₃ = macroWord m w :=
    ((W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false)
      (by rw [C.stemQ]; exact List.mem_singleton_self _)).1
  obtain ⟨-, -, -, bdName, -⟩ := T.tag3WriteChordSeg_names (chordPrepared M fringe base d m) wf₀
    ((legs (M.vertex (M.bigonP d))).map σ) ((legs (M.vertex (M.bigonQ d))).map σ) IO Oold
    (chordNamesOf M hostIn root d e₁ u w e₃ base) (liveTerm M base 0 (M.face (M.bigonQ d)))
    (chordRest M fringe base d) rfl last sub C.ports freshSeg rxX ryY segNd
  have moved := chordRename_moved T W b base below mod
  have fixOld : ∀ v ∈ old, ∀ q ∈ v.2, σ q.1 = q.1 := by
    intro v hv q hq
    by_contra hne
    have vS : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv)
    obtain ⟨ne, ph⟩ := moved q.1 (W.wf.ports v vS q hq) hne
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne
    exact ph a ha (oldP v hv q hq a ha)
  have physOf : ∀ i ∈ M.blackDarts, ∀ l ∈ (legs (M.vertex i)).map σ,
      ∀ a ∈ macroWord (chordPrepared M fringe base d m) l, a.1 ∉ T.oldLetters := by
    intro i hi l hl a ha
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    rw [word₀, invol, W.copy_leg_word hi l₀ hl₀, List.mem_singleton] at ha
    rw [ha]
    cases M.shore i
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  refine
    { wf := wf₀
      empty := WordProgram.word_snoc_empty m.1
      hW := ?_
      he₀ := by show m.1.length < (m.1 ++ [WordNode.empty]).length; simp
      haW := by
        show m.address e₃ < (m.1 ++ [WordNode.empty]).length
        have := Macro.address_lt m W.wf e₃ he₃
        simp only [List.length_append, List.length_singleton]
        omega
      r₁ := rfl
      o₁ := rfl
      last := last
      sub := sub
      Oports := C.ports
      freshSeg := freshSeg
      ndX := ndX
      rxX := rxX
      ndY := ndY
      ryY := ryY
      segNd := segNd
      rAddr := fun t ht => bdName _ (by
        rcases List.mem_cons.mp ht with rfl | ht
        · show (chordNamesOf M hostIn root d e₁ u w e₃ base).lx₂ ∈ chordSegBoundary _ _ _ _
          simp [chordSegBoundary]
        · simp only [chordSegBoundary, List.mem_append]
          exact Or.inr (List.mem_map_of_mem ht))
      wu := wu
      we₁ := we₁
      ww := ww
      we₃ := we₃
      oldU := oldU
      oldW := oldW
      uFlag := (chordOold_flags T W b C opp oldP).1
      kindsO := fun v hv => by
        rcases recNodes v (C.interior.subset hv) with ⟨l, hl, el⟩ | ⟨recipe, hr, -⟩
        · exact Or.inr ⟨l, hl, el⟩
        · exact Or.inl ⟨recipe, hr⟩
      ysNd := by
        have nd := chordSeg_segNd T W b base below C
        have := chordNewYs_nodup M fringe base d (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
          (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2).2).2
        rwa [chordNewYs, chordSeg_eq] at this
      wts := wts
      lyY := lyY
      wa := wa
      wb := wb
      physX := physOf _ pB
      physY := physOf _ qB
      opp := (opp.rename_inj inj).extendWords (NamesOK.of_wellFormed wfR) _
      oldO := fun v hv q hq a ha => by
        have hvO := C.interior.subset hv
        rw [word₀, fixOld v hvO q hq] at ha
        exact oldP v hvO q hq a ha }
  show (m.1 ++ [WordNode.empty]).word (m.address e₃) = macroWord m w
  rw [WordProgram.word_append m.1 _ (Macro.address_lt m W.wf e₃ he₃), ← we₃m]
  rfl

end Chord

namespace ReplayTable

variable {T}

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) in
/-- **The move on a white bigon read as one chord carries the label invariants of a state** (for
Lemma 14.13) on a written shape: the renaming of the legs of the corners of the segment, the empty word and the writer
of the chord, with the labelled letters replayed along the continuations of `e₃` onto the new `Y` ribbons. -/
theorem tag3StateChord_routeStep {entrance : MacroState} {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    {L : ℕ → LabelledWord} (lr : LabelReplay T s L) :
    RouteStep T listOne tsrc s (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s)
      (replayRecord L (contEvents e₃ (macroWord s.1 e₃).length (chordNewYs M fringe s.freshBase d))) := by
  set base := s.freshBase with hbase
  have below : ∀ x ∈ s.1.2.1.map Prod.fst, x < base := fun x hx => s.drawingName_lt_freshBase hx
  have mod : base % 3 = 2 := s.freshBase_mod
  obtain ⟨inj, invol, -, -, -⟩ := chordRename_written T W b base mod
  obtain ⟨⟨-, qB, -, -⟩, -, -, -⟩ := b.byShore W.coloured W.shored
  set σ := chordRename M fringe base d with hσ
  let σe : ℕ ≃ ℕ := ⟨σ, σ, invol, invol⟩
  -- the renaming of the legs of the segment
  have A := labelStep_renamePhysical T listOne tsrc s σe W.wf lr (chordRename_moved T W b base below mod)
  set s₁ := s.afterMove (s.1.rename σ) [] with hs₁
  have wfR : s₁.1.WellFormed := Macro.wellFormed_rename s.1 W.wf σ inj
  have rec₁ : WiringWellFormed s₁.wiring := by
    rw [hs₁, MacroState.wiring_afterMove, List.append_nil]
    exact shape.wiring
  -- the empty word
  obtain ⟨c₂, lr₂⟩ := T.extendWords_carries listOne tsrc s₁ [.empty] rec₁ wfR A.1.2
  have B : LabelStep T listOne tsrc s₁ (s₁.afterMove (s₁.1.extendWords [.empty]) []) L :=
    ⟨⟨c₂, lr₂⟩, fun _ hs => T.extendWords_owners listOne tsrc s₁ [.empty] rec₁ wfR hs⟩
  set p := s₁.afterMove (s₁.1.extendWords [.empty]) [] with hp
  -- the writer of the chord
  have H := chordSegHyps_written T W b base below mod C shape.opposite shape.oldPorts shape.oldNodes p rfl
  have we₃m : macroWord s.1 e₃ = macroWord s.1 w :=
    ((W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false)
      (by rw [C.stemQ]; exact List.mem_singleton_self _)).1
  have hE : contEvents (chordNamesOf M hostIn root d e₁ u w e₃ base).e₃ (macroWord s.1 w).length
      (segYs (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d)) =
      contEvents e₃ (macroWord s.1 e₃).length (chordNewYs M fringe base d) := by
    rw [we₃m, chordNewYs, chordSeg_eq]
    rfl
  obtain ⟨recC, -⟩ := T.tag3StateChord_record entrance M s hostIn legs physical old root stem fringe shape W d b C
  have recE : WiringWellFormed (p.wiring ++ contEvents (chordNamesOf M hostIn root d e₁ u w e₃ base).e₃
      (macroWord s.1 w).length (segYs (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d))) := by
    rw [hE]
    show WiringWellFormed (s.wiring ++ [] ++ [] ++
      contEvents e₃ (macroWord s.1 e₃).length (chordNewYs M fringe base d))
    have recC' : WiringWellFormed (s.wiring ++ contEvents e₃ (macroWord s.1 e₃).length (chordNewYs M fringe base d)) :=
      recC
    simpa only [List.append_nil] using recC'
  have fY : ∀ y ∈ segYs (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d),
      replayRecord (startsLabelled p.strands) p.wiring y = [] := by
    intro y hy
    have hy' : y ∈ chordNewYs M fringe base d := by rw [chordNewYs, chordSeg_eq]; exact hy
    have hge : base ≤ y := by
      obtain ⟨k, hk⟩ := chordNewYs_kind M fringe base d y hy'
      rcases hk with rfl | rfl
      · exact le_trans (by omega) (chordFresh_ge base k 2)
      · exact le_trans (by omega) (chordFresh_ge base k 3)
    show replayRecord (startsLabelled s.strands) (s.wiring ++ [] ++ []) y = []
    rw [List.append_nil, List.append_nil, replayRecord_off _ _ _ fun hm => by
      obtain ⟨ev, hev, iv, hiv, e⟩ := mem_recordNames hm
      have := s.recordName_lt_freshBase hev hiv
      omega]
    exact startsLabelled_off fun hm => by
      obtain ⟨st, hst, e⟩ := List.mem_map.mp (List.mem_dedup.mp hm)
      have := startsBelow_of_named shape.strands st hst
      omega
  have Cst := H.routeStep listOne tsrc recE fY lr₂
  rw [hE] at Cst
  refine (A.route.trans (B.route.trans Cst)).of_eq ?_
  show (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base s.1,
      (s.wiring ++ [] ++ [] ++ contEvents e₃ (macroWord s.1 e₃).length (chordNewYs M fringe base d),
        (s.strands, (s.probes, (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base s.1).nestingOf)))) =
    _
  simp only [List.append_nil]
  rfl

end ReplayTable

end SymPlGH.Record.Direct
