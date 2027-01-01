module

public import SymPlGH.Even.Direct.ChordGatherLabels
public import SymPlGH.Even.Direct.GatherBigonNext
public import SymPlGH.Even.Direct.Tag3.Tag3Core
public import SymPlGH.Even.Direct.Core.CoreGatherChord
public import SymPlGH.Even.Direct.ShapeLabelReplay

/-!
# The label invariants through the clearing and the gather of a white bigon

Theorem 14.10 and Lemmas 14.20, 14.23 and 14.34. The
state after the clearing and the gather of a white bigon (`tag3GatherState`) is reached from a written shape by steps
that carry the label invariants of a state (`ReplayTable.Shape.tag3Gather_labels`): the empty word, the eight steps of
the clearing (`tag3ClearD_labels`), the starts of the born wires added to the state (`labelStep_withStarts`: the
drawing and the replays on its ribbons are kept, and the labels of the born wires stay on them), the gather of the
interior and the bundling (`chordGather_one_labels`, `chordGather_two_labels`, `GatherDone.finishChord_labels`), and
the continuations of the born wires onto themselves, which keep the replay (`labelStep_sameReplay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The state with further strand starts**: the drawing, the record and the probes kept. -/
def MacroState.withStarts (p : MacroState) (S : List StrandStart) : MacroState :=
  (p.1, (p.wiring, (p.strands ++ S, p.2.2.2)))

/-- **The starts of the born wires carry the labels of their positions.** -/
theorem startsLabelled_bornStarts_get {Bn : List (ℕ × Word)} (nd : (Bn.map Prod.fst).Nodup) (e : ℕ) (i : ℕ)
    (t : Letter × StrandStart) (ht : (startsLabelled (bornStarts Bn) e)[i]? = some t) : t.2 = (e, i) := by
  have h := startsLabelled_bornStarts Bn nd e
  rw [entranceLabel_snd] at h
  have h' := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, ht, Option.map_some] at h'
  rcases hj : (List.range (bornWb Bn e).length)[i]? with _ | j
  · rw [hj] at h'
    simp at h'
  · rw [hj] at h'
    simp only [Option.map_some, Option.some.injEq] at h'
    obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_range] at hget
    rw [h', hget]

/-- The labelled letters of the starts of the born wires have the lengths of their words. -/
theorem startsLabelled_bornStarts_length {Bn : List (ℕ × Word)} (nd : (Bn.map Prod.fst).Nodup) (e : ℕ) :
    (startsLabelled (bornStarts Bn) e).length = (entranceLabel (bornWb Bn) e).length := by
  have h := congrArg List.length (startsLabelled_bornStarts Bn nd e)
  simpa only [List.length_map] using h

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **Adding strand starts on names off the drawing and the record carries the labels** (Lemmas 14.23 and 14.34): the
drawing is kept and the replays on its ribbons are kept, the labelled letters `L₂` are those of the state off the names
`P` of the new starts and have the lengths of the new starts on them; the labels of the names `P` stay on them. -/
theorem labelStep_withStarts {p : MacroState} {L : ℕ → LabelledWord} (lr : LabelReplay T p L) (wf : p.1.WellFormed)
    (S : List StrandStart) (P : ℕ → Prop) (L₂ : ℕ → LabelledWord)
    (hP : ∀ e, P e → e ∉ p.1.ribbonNames ∧ e ∉ recordNames p.wiring ∧ ∀ st ∈ p.strands, st.1 ≠ e)
    (hS : ∀ st ∈ S, P st.1) (hL₂ : ∀ e, ¬ P e → L₂ e = L e)
    (hlen : ∀ e, P e → (L₂ e).length = (startsLabelled S e).length)
    (own : ∀ e, P e → ∀ (i : ℕ) t, (startsLabelled S e)[i]? = some t → t.2 = (e, i)) :
    LabelStep T listOne tsrc p (p.withStarts S) L₂ ∧ OwnLabels P (p.withStarts S) := by
  classical
  have offS : ∀ x, ¬ P x → startsLabelled S x = [] := fun x hx => by
    unfold startsLabelled
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro st hst hx'
    have e : st.1 = x := of_decide_eq_true hx'
    exact hx (e ▸ hS st hst)
  have offP : ∀ x, P x → startsLabelled p.strands x = [] := fun x hx => by
    unfold startsLabelled
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro st hst hx'
    exact (hP x hx).2.2 st hst (of_decide_eq_true hx')
  have names : ∀ e ∈ recordNames p.wiring, ¬ P e := fun e he hPe => (hP e hPe).2.1 he
  have agree : ∀ x, ¬ P x → replayRecord (startsLabelled (p.strands ++ S)) p.wiring x =
      replayRecord (startsLabelled p.strands) p.wiring x :=
    replayRecord_agree P p.wiring (fun x hx => by rw [startsLabelled_append, offS x hx, List.append_nil]) names
  have atP : ∀ x, P x → replayRecord (startsLabelled (p.strands ++ S)) p.wiring x = startsLabelled S x :=
    fun x hx => by
      rw [replayRecord_off _ _ _ fun h => names x h hx, startsLabelled_append, offP x hx, List.nil_append]
  have ribOff : ∀ e ∈ p.1.ribbonNames, ¬ P e := fun e he hPe => (hP e hPe).1 he
  have lr₂ : LabelReplay T (p.withStarts S) L₂ := by
    refine ⟨fun e he hold => ?_, fun e => ?_, lr.owners, lr.strip_ys⟩
    · rw [hL₂ e (ribOff e he)]
      exact lr.replays e he hold
    · show (replayRecord (startsLabelled (p.strands ++ S)) p.wiring e).length = _
      by_cases hPe : P e
      · rw [atP e hPe, hlen e hPe]
      · rw [agree e hPe, hL₂ e hPe]
        exact lr.lengths e
  refine ⟨labelStep_congr T listOne tsrc (p := p) (p' := p.withStarts S) rfl wf (fun e he => agree e (ribOff e he))
    lr₂, ?_⟩
  obtain ⟨r₁, r₂⟩ := OwnLabels.replay (P := P) (L := startsLabelled (p.strands ++ S))
    (fun q hq i t ht => by
      rw [startsLabelled_append, offP q hq, List.nil_append] at ht
      exact own q hq i t ht)
    (fun q _ x hx t ht => by
      unfold startsLabelled at ht
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp ht
      have e : st.1 = x := of_decide_eq_true (List.mem_filter.mp hst).2
      exact fun h => hx (e.symm.trans h))
    p.wiring fun ev hev iv hiv hP' => names iv.1 (List.mem_flatMap.mpr ⟨ev, hev, List.mem_map_of_mem hiv⟩) hP'
  exact fun q hq => ⟨r₁ q hq, r₂ q hq⟩

/-- **A move to a state with the same drawing and the same replay carries the labels**, with the same labelled
letters. -/
theorem labelStep_sameReplay {p p' : MacroState} (hd : p'.1 = p.1) (wf : p.1.WellFormed)
    (hr : ∀ e, replayRecord (startsLabelled p'.strands) p'.wiring e =
      replayRecord (startsLabelled p.strands) p.wiring e)
    {L : ℕ → LabelledWord} (lr : LabelReplay T p L) : LabelStep T listOne tsrc p p' L := by
  obtain ⟨d, r⟩ := p'
  obtain rfl : d = p.1 := hd
  exact labelStep_congr T listOne tsrc (p := p) (p' := (p.1, r)) rfl wf (fun e _ => hr e)
    ⟨lr.replays, fun e => by rw [hr]; exact lr.lengths e, lr.owners, lr.strip_ys⟩

namespace FoldedExtraction

variable {X : T.FoldedExtraction}

/-- **The born wires of the gather of an interior are slots from the step `8` on.** -/
theorem chordBorn_from (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest : List MacroVertex) (IO : List ℕ) :
    ∀ p ∈ X.chordBorn M D d b u w O rest IO, BornFrom b 8 p.1 := by
  intro p hp
  unfold chordBorn chordBornTwo at hp
  split_ifs at hp
  · exact ⟨8, 0, le_rfl, X.ownerBorn_names D b 8 O IO _ p hp⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact ⟨8, 0, le_rfl, X.ownerBorn_names D b 8 _ _ _ p hp⟩
    · have := X.ownerGatherD_snd M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest) (unlinkedNames IO O u)
        [(w, true)]
      exact ⟨_, 0, by omega, X.ownerBorn_names _ b _ _ _ _ p hp⟩

end FoldedExtraction

variable (listOne tsrc) in
/-- **The clearing and the gather of a white bigon carry the label invariants** (for Lemma 14.13):
from a route-typed shape with written data and a face assignment of its stems, the state after the
clearing and the gather is reached by steps that carry the label invariants of a state, keeping the replay facts, for
every list `rest`; given the strand correspondence of the fusion, when the transport continues the letters it copies,
the old labels have no table source and the owner recipes of the old nodes of the shape continue every letter at most
once. The typing data take the physical coupons, the vacua are not of list `1` and are typed at their current only,
and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3Gather_labels [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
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
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1 listOne tsrc) :
    ∃ L' : ℕ → LabelledWord, ∀ rest' : List MacroVertex,
      RouteStep T listOne tsrc s
        (T.tag3GatherState X M (clearData₀ s hostIn legs old root stem fringe rf) d rest' s) L' := by
  obtain ⟨rest, facts, wf₀, slots₀, C', kinds, recNodes, opp, based, oldP, attached, planar, hold₀⟩ :=
    Shape.tag3Clear_gather T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne vacTypes
      vacPorts cupsOld W F
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  -- the steps of the clearing carry the labels
  obtain ⟨⟨-, -, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  obtain ⟨bsx, dsx, hx, rx, hdsx, adjx, lastx⟩ := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col pSB
  obtain ⟨bsy, dsy, hy, ry, hdsy, adjy, lasty⟩ := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col qSB
  obtain rfl := LiveMap.eq_vertexAfter hdsx adjx
  obtain rfl := LiveMap.eq_vertexAfter hdsy adjy
  obtain ⟨W₀, F₀, slots₀', empty₀, helen₀, -⟩ := T.clearData₀_start (s := s) (rf := rf) W F
  have CL := T.tag3ClearD_labels M D₀ W₀ F₀ bg s.freshBase s.1.1.length slots₀' empty₀ helen₀ _ bsx hx rx hdsx adjx
    lastx _ bsy hy ry hdsy adjy lasty
  set D := T.tag3ClearedD M D₀ d s.freshBase s.1.1.length with hD
  set Ec := T.tag3ClearEvents M D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) with hEc
  have Wc : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := facts.written
  -- the old nodes of the state
  have h₀ := NamesOK.of_wellFormed shape.wellFormed
  have kw : ∀ e ∈ s.1.2.1.map Prod.fst, macroWord D₀.m e = macroWord s.1 e := fun e he =>
    clearData₀_word h₀ hostIn legs old root stem fringe rf he
  have opp₀ : OldOpposite T.oldLetters D₀.m := fun e he hold' => by
    have he' : e ∈ s.1.2.1.map Prod.fst := he
    rw [kw e he'] at hold'
    exact shape.opposite e he' hold'
  obtain ⟨moreD, hmoreD⟩ := facts.pre
  have onceD : ∀ more : WordProgram, ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce (D.m.1 ++ more) listOne tsrc := by
    intro more v hv r hr
    obtain ⟨J, eJ, hJ⟩ := facts.record.olds
    rw [eJ] at hv
    rcases List.mem_append.mp hv with hv | hv
    · have vs : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hv)
      rw [hmoreD, List.append_assoc]
      exact Expr.tablesOnce_append _ r (shape.wellFormed.recipes v vs r hr) (once v hv r hr)
    · obtain ⟨⟨w', hw', -⟩, -⟩ := hJ v hv
      rw [hw'] at hr
      cases hr
      exact ⟨⟨trivial, trivial⟩, trivial⟩
  have onceD₀ : ∀ v ∈ D.old, ∀ r, v.1 = .inr r → r.TablesOnce D.m.1 listOne tsrc := fun v hv r hr => by
    simpa using onceD [] v hv r hr
  -- the gather of the interior, its facts and its labels
  have done : X.GatherDone s.1.1 M D₀ s.freshBase s.1.1.length
      (Ec ++ T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest)
      d (sweepName s.freshBase 5 3) (sweepName s.freshBase 5 4) (T.tag3Born X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest)
      (T.tag3GatherScale X M D₀ d s.freshBase s.1.1.length rest) := by
    unfold tag3InteriorEvents tag3Born tag3GatherPre tag3GatherScale
    rw [← hD]
    rcases chordAt_disks_ports T facts.written bg C' attached planar with ⟨link, disk⟩ |
      ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact FoldedExtraction.chordGather_one (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP link disk
        hold₀
    · exact FoldedExtraction.chordGather_two (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP hl split
        ioSplit portsU portsW du dw hold₀
  have LGc : T.GatherLabels listOne tsrc D (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).1 s.freshBase 8
      (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest).2.1
      (entranceLabel fun e => ((T.tag3Born X M D₀ d s.freshBase s.1.1.length rest).lookup e).getD [])
      (T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest) := by
    unfold tag3InteriorEvents tag3Born tag3GatherPre
    rw [← hD]
    rcases chordAt_disks_ports T facts.written bg C' attached planar with ⟨link, disk⟩ |
      ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
    · exact FoldedExtraction.chordGather_one_labels (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP link
        disk hold₀ opp₀ htr hold FJ FS onceD₀
    · exact FoldedExtraction.chordGather_two_labels (X := X) facts wf₀ slots₀ bg C' kinds recNodes opp based oldP hl
        split ioSplit portsU portsW du dw hold₀ opp₀ htr hold FJ FS onceD
  have LGb := FoldedExtraction.GatherDone.finishChord_labels done bg LGc
  obtain ⟨G, -⟩ := FoldedExtraction.GatherDone.finishChord done bg
  set Bn := T.tag3Born X M D₀ d s.freshBase s.1.1.length rest with hBn
  have bornNodup : (Bn.map Prod.fst).Nodup := T.tag3Born_nodup X M D₀ d s.freshBase s.1.1.length rest
  obtain ⟨-, shape₂, -⟩ := Shape.afterGather T X entrance M s hostIn legs physical old root stem fringe rf shape G Bn
    (fun p hp => by
      obtain ⟨k, -, j, -, e⟩ := T.tag3Born_names X M D₀ d s.freshBase s.1.1.length rest p hp
      rw [e]
      exact Nat.le_add_right _ _) bornNodup fun _ _ => rfl
  set Ei := T.tag3InteriorEvents X M D₀ d s.freshBase s.1.1.length rest with hEi
  set Gp := (T.tag3GatherPre X M D₀ d s.freshBase s.1.1.length rest) with hGp
  set Eb := bundleEventsD Gp.1.m (revLinks (Gp.1.root (M.bigonQ d)) (Gp.1.stem (M.bigonQ d))) s.freshBase Gp.2.1
    with hEb
  have recAll : WiringWellFormed (s.wiring ++ (Ec ++ Ei ++ Eb)) := wiringWellFormed_of_append_left shape₂.wiring
  -- the start: the labelled letters of the history of the shape
  obtain ⟨Wh, -, -, lr, emptyB⟩ := shape.labelReplay
  set L₀ := replayRecord (entranceLabel Wh) s.wiring with hL₀
  -- the empty word
  obtain ⟨c₀, lr₀⟩ := T.extendWords_carries listOne tsrc s [.empty] shape.wiring W.wf lr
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
  obtain ⟨E2, own₂⟩ := labelStep_withStarts (T := T) (listOne := listOne) (tsrc := tsrc) E1.1.2 Wc.wf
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
  -- the gather from the data after the clearing
  obtain ⟨E3, -, -⟩ := LGb (s₁.withStarts (bornStarts Bn)) L₂ rfl
    (by
      show WiringWellFormed (s.wiring ++ [] ++ Ec ++ (Ei ++ Eb))
      simpa only [List.append_nil, List.append_assoc] using recAll)
    E2.1.2 (fun k j hk => by
      simp only [hL₂, show BornFrom s.freshBase 8 (sweepName s.freshBase k j) from ⟨k, j, hk, rfl⟩, ↓reduceIte]
      rfl) own₂
  -- the continuations of the born wires onto themselves keep the replay
  set mG := (T.bundleCornerD M Gp.1 (M.bigonQ d) s.freshBase Gp.2.1 s.1.1.length).m with hmG
  have E4 : LabelStep T listOne tsrc ((s₁.withStarts (bornStarts Bn)).afterMove mG (Ei ++ Eb))
      (s.afterBorn mG (Ec ++ Ei ++ Eb) Bn) (replayRecord L₂ (Ei ++ Eb)) :=
    labelStep_sameReplay (p := (s₁.withStarts (bornStarts Bn)).afterMove mG (Ei ++ Eb))
      (p' := s.afterBorn mG (Ec ++ Ei ++ Eb) Bn) rfl G.written.wf (fun e => by
      show replayRecord (startsLabelled (s.strands ++ bornStarts Bn))
          (s.wiring ++ (Ec ++ Ei ++ Eb) ++ bornEvents Bn) e =
        replayRecord (startsLabelled (s.strands ++ bornStarts Bn)) (s.wiring ++ [] ++ Ec ++ (Ei ++ Eb)) e
      rw [replayRecord_afterBorn]
      simp only [List.append_nil, List.append_assoc]) E3.2
  -- the state after the clearing and the gather, with the names of the proof
  have eG : T.tag3GatherState X M D₀ d rest s = s.afterBorn mG (Ec ++ Ei ++ Eb) Bn := by
    simp only [hmG, hGp, hEc, hEi, hEb, hBn]
    rfl
  have chain : RouteStep T listOne tsrc s (T.tag3GatherState X M D₀ d rest s) (replayRecord L₂ (Ei ++ Eb)) := by
    rw [eG]
    exact (((E0.route.trans E1.route).trans E2.route).trans E3).trans E4.route
  refine ⟨replayRecord L₂ (Ei ++ Eb), fun rest' => ?_⟩
  rw [T.tag3GatherState_eq X M (ClearData.SameCore.refl D₀) d rest' rest s]
  exact chain

end ReplayTable

end SymPlGH.Record.Direct
