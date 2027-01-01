module

public import SymPlGH.Even.Direct.Tag3.Tag3GatherShapes
public import SymPlGH.Even.Direct.Tag3.Tag3ChordLabels

/-!
# The shapes of the owners through the move of tag 3

Theorem 14.10 and Lemma 14.23. The move on a white bigon read as one
chord renames the legs of the corners of the segment, appends the empty word and writes the chord in region form; its
new owners are the interior with its ports renamed, whose recipes are those of old owners, and the grouping junctions
of the unfolded segment. So it keeps the shapes of the owners (`ReplayTable.tag3StateChord_shapes`), and so does the
move of tag 3, the clearing and the gather followed by the move on the chord (`ReplayTable.Shape.tag3State_shapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

namespace ReplayTable

/-- **The move on a white bigon read as one chord keeps the shapes of the owners** (Section 14): the
owners after it are owners of the state renamed, the interior with its ports renamed, and grouping junctions. -/
theorem tag3StateChord_shapes {M : LiveMap} {hostIn root : ℕ → ℕ} {legs : ℕ → List ℕ} {fringe : ℕ → List FringeLeaf}
    {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (s : MacroState) (wf : s.1.WellFormed)
    (sub : ∀ v ∈ Oold, v ∈ s.1.2.2) (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl s) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl
      (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s) := by
  refine hs.of_owners wf.recipes (more := [WordNode.empty]) rfl fun v hv r hr => ?_
  change v ∈ eraseAll ((s.1.2.2.map (renameNode (chordRename M fringe s.freshBase d)))) _ ++ _ at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp ((eraseAll_sublist' _ _).subset hv)
    exact Or.inl ⟨u', hu', hr⟩
  · simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · cases hr
    · cases hr
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hv
      exact Or.inl ⟨u', sub u' hu', hr⟩
    · cases hr
    · have hv' := (unfoldNodes_perm T _ _ _ _ _ _ _).subset hv
      rcases List.mem_append.mp hv' with hv' | hv'
      · rcases List.mem_append.mp hv' with hv' | hv'
        · obtain ⟨l, hl⟩ := unfoldStrips_inl T _ _ v hv'
          rw [hl] at hr
          cases hr
        · obtain ⟨w', hw'⟩ := unfoldJunctions_junction _ _ _ _ v hv'
          rw [hw'] at hr
          obtain rfl := Sum.inr.inj hr
          exact Or.inr (ownerShapes_junction _ w')
      · obtain ⟨l, hl⟩ := unfoldCorners_inl T.L _ _ _ v hv'
        rw [hl] at hr
        cases hr

variable (T)

/-- **The move of tag 3 on a white bigon keeps the shapes of the owners** (Section 14): the clearing and the
gather, then the move on the bigon read as one chord, when the transport continues the letters it copies, no old label
is of list `1` or a decoder, the transport label is no decoder, the old letters are off the rails, and a letter and its
dual are rails together. The typing data take the physical coupons and the fusion, the vacua are not of list `1` and
are typed at their current only, and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3State_shapes [CharZero K] (htc : T.TransportContinues listOne tsrc)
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
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel s) :
    RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel
      (T.tag3State X M hostIn legs root stem fringe d s) := by
  obtain ⟨rest, -, -, shape₂, W₂, -, C, -, -, -, -, -, -⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      vacPorts cupsOld W F
  have s₂ := Shape.tag3Gather_shapes T htc oldNot decNot decTr oldOff hdual X entrance M s hostIn legs physical old
    shape col sh bg P typed vacOne vacTypes vacPorts cupsOld W F rest hs
  have e : T.tag3State X M hostIn legs root stem fringe d s =
      T.tag3StateFrom X M (clearData₀ s hostIn legs old root stem fringe rf) d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  rw [e]
  exact tag3StateChord_shapes _ shape₂.wellFormed
    (fun v hv => W₂.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv))) s₂

end ReplayTable

end SymPlGH.Record.Direct
