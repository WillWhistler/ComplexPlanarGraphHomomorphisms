module

public import SymPlGH.Even.Direct.GatherLeafBorn
public import SymPlGH.Even.Direct.Tag3.Tag3ClearLeafFacts
public import SymPlGH.Even.Direct.Leaf.LeafBorn
public import SymPlGH.Even.Direct.Leaf.LeafChord
public import SymPlGH.Even.Direct.White.WhiteBigonMove

/-!
# The history of the leaves through the move of tag 3

See Theorem 14.10 and Lemma 14.23. The gather of the interior of a chord, on one disk or two, is done and carries the
leaf-labelled replay, its born leaf-labelled words read its born words and each reads a letter node of its letter
(`ReplayTable.FoldedExtraction.chordGather_leaf`). The clearing of a white bigon, that gather and the bundling of the
stem of `Q` form a leaf-labelled run from the drawing of the state, the words prescribed on the later steps being the
born leaf-labelled words of the gather; so the state after the clearing and the gather keeps the history of the leaves
(`ReplayTable.Shape.tag3GatherState_leafHistory`), and so does the move of tag 3, the move on the chord read after the
gather (`ReplayTable.Shape.tag3State_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace FoldedExtraction

variable {T} {X : T.FoldedExtraction}

/-- **The gather of the interior of a chord with its leaf-labelled run** (Theorem 14.10 and
Lemmas 14.20, 14.23 and 14.34): on one disk or on two, from the data after the clearing, the gather
is done; it carries the leaf-labelled
replay, the words prescribed on the later steps being its born leaf-labelled words; these read its born words, and
each reads a letter node of its letter in the program after the gather and in every extension of it. -/
theorem chordGather_leaf {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ} {Ec : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {O : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO O)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (attached : ∀ v ∈ O, ∃ q ∈ v.2, NamesLinked O u q.1 ∨ NamesLinked O w q.1) (planar : D.m.toMap.IsPlanar)
    {rest : List MacroVertex} (hold : D.old.Perm (O ++ rest)) :
    LeafRun T.oldLetters (SweepFrom b 8) (SweepFrom b (X.chordGatherPre M D d b u w O rest IO).2.1)
        (fun x => ((X.chordBornLeaf M D d b u w O rest IO).lookup x).getD []) D.m
        (X.chordGatherPre M D d b u w O rest IO).1.m (X.chordEvents M D d b u w O rest IO) ∧
      X.GatherDone ws M D₀ b e₀ (Ec ++ X.chordEvents M D d b u w O rest IO) d e₁ u
        (X.chordBorn M D d b u w O rest IO) (X.chordGatherPre M D d b u w O rest IO)
        (X.chordGatherScale M D d b u w O rest IO) ∧
      (X.chordBornLeaf M D d b u w O rest IO).map (fun p => (p.1, p.2.map Prod.fst)) =
        X.chordBorn M D d b u w O rest IO ∧
      ∀ p ∈ X.chordBornLeaf M D d b u w O rest IO, ∀ t ∈ p.2, ∀ more : WordProgram,
        ((X.chordGatherPre M D d b u w O rest IO).1.m.1 ++ more).getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  rcases chordAt_disks_ports T S.written bg C attached planar with ⟨link, disk⟩ |
    ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
  · exact ⟨X.chordGather_one_leafRun S wf₀ slots₀ bg C kinds recNodes opp based oldP link disk hold,
      chordGather_one S wf₀ slots₀ bg C kinds recNodes opp based oldP link disk hold,
      chordBornLeaf_map_one S bg C kinds recNodes opp based oldP link disk hold,
      X.chordBornLeaf_forward_one M D d b u w O rest IO link⟩
  · exact ⟨X.chordGather_two_leafRun S wf₀ slots₀ bg C kinds recNodes opp based oldP hl split ioSplit portsU portsW
        du dw hold,
      chordGather_two S wf₀ slots₀ bg C kinds recNodes opp based oldP hl split ioSplit portsU portsW du dw hold,
      chordBornLeaf_map_two S wf₀ slots₀ bg C kinds recNodes opp based oldP hl split ioSplit portsU portsW du dw hold,
      chordBornLeaf_forward_two S wf₀ slots₀ bg C kinds recNodes opp based oldP hl split ioSplit portsU portsW du dw
        hold⟩

end FoldedExtraction

/-- The program after a bundling from the corner: the program before it, then the nodes of the crossing of its chain. -/
theorem bundleCornerD_prog (M : LiveMap) (D : ClearData) (i b kk e₀ : ℕ) :
    (T.bundleCornerD M D i b kk e₀).m.1 =
      D.m.1 ++ crossNodes D.m.address D.m.1.length (chainCross (revLinks (D.root i) (D.stem i))) :=
  rfl

/-- **The state after the clearing and the gather of a white bigon keeps the history of the leaves**
(for Lemma 14.13): from the written data of a route-typed shape, the clearing, the gather of the
interior of the chord and the bundling of the stem of `Q` are a leaf-labelled run from the drawing of the state whose
prescribed words are the born leaf-labelled words of the gather, each the letter of a born wire labelled by its own
letter node in the program after the move, which extends that of the state; for any list `rest` of the other old
nodes. The typing data take the physical coupons, the vacua are not of list `1` and are typed at their current only,
and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3GatherState_leafHistory (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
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
    (h : s.LeafHistory T.oldLetters) (rest' : List MacroVertex) :
    (T.tag3GatherState X M (clearData₀ s hostIn legs old root stem fringe rf) d rest' s).LeafHistory
      T.oldLetters := by
  obtain ⟨rest, facts, wf₀, slots₀, C', kinds, recNodes, opp, based, oldP, attached, planar, hold⟩ :=
    Shape.tag3Clear_gather T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne vacTypes
      vacPorts cupsOld W F
  rw [T.tag3GatherState_eq X M (clearData₀_sameCore s hostIn legs old old root stem fringe rf rf) d rest' rest s]
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  obtain ⟨⟨-, qDB, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  -- the clearing, with its leaf-labelled run
  obtain ⟨bsx, dsx, hx, rx, hdsx, adjx, lastx⟩ := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col pSB
  obtain ⟨bsy, dsy, hy, ry, hdsy, adjy, lasty⟩ := LiveMap.CopyRot.order (legs := legs) (root := root) W.copy_rot col qSB
  obtain rfl := LiveMap.eq_vertexAfter hdsx adjx
  obtain rfl := LiveMap.eq_vertexAfter hdsy adjy
  obtain ⟨W₀, F₀, -, empty₀, helen₀, pre₀⟩ := T.clearData₀_start (s := s) (rf := rf) W F
  have LF := T.tag3ClearD_leafFacts M D₀ W₀ F₀ bg s.freshBase s.1.1.length slots₀ empty₀ helen₀ s.1.1 pre₀ _ bsx hx rx
    hdsx adjx lastx _ bsy hy ry hdsy adjy lasty
  -- the gather of the interior of the chord, with its leaf-labelled run
  obtain ⟨run₂, done, bmap, bfwd⟩ :=
    FoldedExtraction.chordGather_leaf facts wf₀ slots₀ bg C' kinds recNodes opp based oldP attached planar hold
  set Bl : ℕ → LabelledWord := fun x => ((X.chordBornLeaf M (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length) d
    s.freshBase (sweepName s.freshBase 5 4) (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)
    (T.tag3Interior M D₀ d s.freshBase s.1.1.length) rest
    (bigonIO (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
      (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length))).lookup x).getD [] with hBl
  have low : ∀ k j, k < 8 → Bl (sweepName s.freshBase k j) = [] := by
    intro k j hk
    simp only [hBl]
    rw [lookup_none_of_ne fun p hp => ?_]
    · rfl
    obtain ⟨k', hk', e⟩ := X.chordBornLeaf_names M _ d s.freshBase _ _ _ rest _ p hp
    rw [e]
    intro e'
    have := (sweepName_injective s.freshBase e').1
    omega
  have run₁ := LF.2.ofSteps (Bl := Bl) (Nat.zero_le 8) facts.record.names slots₀ facts.slots
    fun k j _ hk => low k j hk
  -- the bundling of the stem of `Q`
  obtain ⟨G, -, -, -⟩ := FoldedExtraction.GatherDone.finishChord done bg
  have run₃ := (T.bundleCornerD_leafRun M _ done.1.written qDB done.2.1.ne s.freshBase _ s.1.1.length done.1.slots
    done.1.empty done.1.helen s.1.1 done.1.pre).ofSteps (Bl := Bl) (Nat.le_succ _)
    (fun ev hev => G.record.names ev (List.mem_append_right _ hev)) done.1.slots G.slots fun k j hk hk' => by
      have hk₀ : k = _ := Nat.le_antisymm (Nat.le_of_lt_succ hk') hk
      subst hk₀
      have e := done.2.2.2 j
      rw [← bmap, lookup_getD_map_fst] at e
      exact List.map_eq_nil_iff.mp e
  -- the run from the drawing of the state
  have run₀ : LeafRun T.oldLetters (fun x => s.freshBase ≤ x) (SweepFrom s.freshBase 0) Bl s.1 D₀.m [] :=
    (LeafRun.extendWords (NamesOK.of_wellFormed W.wf) [WordNode.empty]).weaken (fun _ hx => hx) fun x hx => by
      obtain ⟨k, j, -, rfl⟩ := hx
      exact sweepName_ge _ k j
  have run := ((run₀.trans run₁).trans run₂).trans run₃
  rw [List.nil_append] at run
  simp only [tag3GatherState, tag3Gathered, tag3GatherEvents, tag3Born, tag3GatherPre, tag3InteriorEvents]
  refine h.afterBorn (startsBelow_of_named shape.strands) _ Bl (fun p hp => ?_)
    (X.chordBorn_nodup M _ d s.freshBase _ _ _ rest _) (fun x _ => ?_) (fun x _ t ht => ?_) run G.pre
  · obtain ⟨k, -, j, -, e⟩ := X.chordBorn_names M _ d s.freshBase _ _ _ rest _ p hp
    rw [e]
    exact sweepName_ge _ k j
  · simp only [hBl, bornWb]
    rw [← bmap, lookup_getD_map_fst]
  · simp only [hBl] at ht
    obtain ⟨p, hp, htp⟩ := mem_of_mem_lookup_getD ht
    rw [T.bundleCornerD_prog]
    exact bfwd p hp t htp _

/-- **The move of tag 3 keeps the history of the leaves** (for Lemma 14.13): at the host
ribbons and COPY legs of a route-typed shape and roots, stems and fringe leaves of written data of it, with a face
assignment of its stems, the clearing and the gather keep the history (`Shape.tag3GatherState_leafHistory`), and so
does the move on the chord read after them. The typing data take the physical coupons and the fusion, the vacua are
not of list `1` and are typed at their current only, and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3State_leafHistory [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (h : s.LeafHistory T.oldLetters) :
    (T.tag3State X M hostIn legs root stem fringe d s).LeafHistory T.oldLetters := by
  obtain ⟨rest, -, -, shape₂, W₂, -, CA, -, -, -, -, -, -⟩ := Shape.tag3Gather_next T X entrance M s hostIn legs
    physical old shape col sh bg P FR typed vacOne vacTypes vacPorts cupsOld W F
  have hG := Shape.tag3GatherState_leafHistory T X entrance M s hostIn legs physical old shape col sh bg P typed
    vacOne vacTypes vacPorts cupsOld W F h rest
  have hC := tag3StateChord_leafHistory T entrance M _ _ _ _ _ _ _ _ shape₂ W₂ d bg CA hG
  show (T.tag3StateFrom X M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d [] s).LeafHistory
    T.oldLetters
  rw [T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s]
  exact hC

end ReplayTable

end SymPlGH.Record.Direct
