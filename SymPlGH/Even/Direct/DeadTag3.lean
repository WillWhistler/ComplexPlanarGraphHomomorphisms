module

public import SymPlGH.Even.Direct.DeadTag3Gather
public import SymPlGH.Even.Direct.Core.CoreTag3Shapes

/-!
# The dead ends and the ports of the owners through the move of tag 3

Theorem 14.10 and Lemmas 14.20 and 14.23.

The move of tag 3 on a white bigon, the clearing and the gather followed by the move on the bigon read as one chord,
keeps the shapes of the owners with their dead ends fed and their ports (`RouteDeadShapes`): the move on the chord
writes the owners of the state renamed with their ports and grouping junctions
(`ReplayTable.tag3StateChord_deadShapes`), so the move of tag 3 keeps them (`ReplayTable.Shape.tag3State_deadShapes`,
`CoreProg.tag3Core_deadShapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Chord

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

namespace ReplayTable

/-- **The move on a white bigon read as one chord keeps the dead ends fed and the ports** (Section 14):
the owners after it are owners of the state renamed with their ports, the interior renamed, and grouping junctions. -/
theorem tag3StateChord_deadShapes {M : LiveMap} {hostIn root : ℕ → ℕ} {legs : ℕ → List ℕ}
    {fringe : ℕ → List FringeLeaf} {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (s : MacroState)
    (wf : s.1.WellFormed) (sub : ∀ v ∈ Oold, v ∈ s.1.2.2) (hs : RouteDeadShapes T X listOne decoder tsrc rail tl s) :
    RouteDeadShapes T X listOne decoder tsrc rail tl
      (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s) := by
  refine hs.of_nodes wf.recipes (more := [WordNode.empty]) rfl (tag3StateChord_shapes _ wf sub hs.1)
    fun v hv r hr => ?_
  change v ∈ eraseAll ((s.1.2.2.map (renameNode (chordRename M fringe s.freshBase d)))) _ ++ _ at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp ((eraseAll_sublist' _ _).subset hv)
    exact Or.inl ⟨u', hu', rfl, fun h => by simpa [renameNode] using h⟩
  · simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · cases hr
    · cases hr
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hv
      exact Or.inl ⟨u', sub u' hu', rfl, fun h => by simpa [renameNode] using h⟩
    · cases hr
    · have hv' := (unfoldNodes_perm T _ _ _ _ _ _ _).subset hv
      rcases List.mem_append.mp hv' with hv' | hv'
      · rcases List.mem_append.mp hv' with hv' | hv'
        · obtain ⟨l, hl⟩ := unfoldStrips_inl T _ _ v hv'
          rw [hl] at hr
          cases hr
        · obtain ⟨w', hw'⟩ := unfoldJunctions_junction _ _ _ _ v hv'
          rw [hw'] at hr
          exact Or.inr ⟨_, w', (Sum.inr.inj hr).symm⟩
      · obtain ⟨l, hl⟩ := unfoldCorners_inl T.L _ _ _ v hv'
        rw [hl] at hr
        cases hr

variable (T)

/-- **The move of tag 3 on a white bigon keeps the dead ends fed and the ports** (Section 14): the clearing
and the
gather, then the move on the bigon read as one chord, when the transport continues the letters it copies, no old label
is of list `1` or a decoder, the transport label is no decoder, the old letters are off the rails, and a letter and its
dual are rails together. The typing data take the physical coupons and the fusion, the vacua are not of list `1` and
are typed at their current only, and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3State_deadShapes [CharZero K] (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel s) :
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
      (T.tag3State X M hostIn legs root stem fringe d s) := by
  obtain ⟨rest, -, -, shape₂, W₂, -, C, -, -, -, -, -, -⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      vacPorts cupsOld W F
  have s₂ := Shape.tag3Gather_deadShapes T htc oldNot decNot decTr oldOff hdual X entrance M s hostIn legs physical old
    shape col sh bg P typed vacOne vacTypes vacPorts cupsOld W F rest hs
  have e : T.tag3State X M hostIn legs root stem fringe d s =
      T.tag3StateFrom X M (clearData₀ s hostIn legs old root stem fringe rf) d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  rw [e]
  exact tag3StateChord_deadShapes _ shape₂.wellFormed
    (fun v hv => W₂.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv))) s₂

end ReplayTable

end Chord

namespace CoreProg

section Core

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k) {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-- **The move of tag 3 at a state and a row keeps the dead ends fed and the ports** (Section 14): on a
written
route-typed shape whose corner-labelled nodes on the live legs are the corners, at a row whose map is the live map and
whose dart is a white bigon; when the transport continues the letters it copies, no old label is of list `1` or a
decoder, the transport label is no decoder, the old letters are off the rails, and a letter and its dual are rails
together. -/
theorem tag3Core_deadShapes [CharZero K] (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (htab : tab.Correct T X) (hlt : lt.Correct X val) (entrance : MacroState) (M : LiveMap)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) :
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel s.1 →
      RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel (tag3Core T tab lt s step).1 := by
  intro hs
  have A := readDataTab_agree hM W hcn
  obtain ⟨hu, -⟩ := tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes vacPorts cupsOld W F _ A
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg, hu]
  exact ReplayTable.Shape.tag3State_deadShapes T htc oldNot decNot decTr oldOff hdual X entrance M s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg P FR typed vacOne vacTypes vacPorts cupsOld (W.of_agree A)
    (F.of_agree A.stem A.fringe) hs

end Core

end CoreProg

end SymPlGH.Record.Direct
