module

public import SymPlGH.Even.Direct.Core.CoreTag3Read
public import SymPlGH.Even.Direct.OldAnchor

/-!
# The anchor clauses through the move of tag 3

Theorem 14.10 and Lemmas 14.20, 14.22 and 14.23.a, Lemma 14.37. On written data the corners, the
COPY nodes and the physical material (strips, decoders, corners) are
coupon nodes off the vacua and off the host passage (`WrittenData.physical_off`), so the four clauses of the anchor of
the route at every node of the drawing follow from the anchor clauses of the old nodes (`WrittenData.anchorClauses`).
The move on the chord keeps the anchor clauses of the old nodes: the old nodes off the interior keep them on the
extended program, the interior is renamed, and the unfolded segment adds grouping junctions
(`tag3WriteChord_oldAnchor`). With the gather (`ReplayTable.Shape.tag3Gather_next`), the move of tag 3 keeps the four
clauses at every node (`ReplayTable.Shape.tag3State_anchor`), and so does the move at a state and a row
(`CoreProg.tag3Core_anchor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

section Written

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The physical material of written data is made of coupon nodes off the vacua and off the host
passage** (for Lemma 14.13):
strips, decoders and corners. -/
theorem WrittenData.physical_off {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    ∀ v ∈ physical, ∃ l, v.1 = .inl l ∧ (∀ s, l ∉ T.vacua s) ∧ l ≠ T.hostPass := by
  intro v hv
  obtain ⟨i, hi, hv'⟩ := List.mem_flatMap.mp (W.phys.subset hv)
  exact dartNodes_off (fun f hf => (W.leaves i hi f hf).1) v hv'

/-- **The four clauses of the anchor at every node of written data** (for Lemma 14.13): from the anchor
clauses of its old nodes, the corners, COPY nodes and physical material being coupon nodes off the vacua and off the
host passage. -/
theorem WrittenData.anchorClauses {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (h : T.OldAnchor m.1 old) :
    (∀ v ∈ m.2.2, v.1 ≠ .inl T.hostPass) ∧ T.NodeClauses m.1 m.2.2 := by
  have off : ∀ v ∈ M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical,
      ∃ l, v.1 = .inl l ∧ (∀ s, l ∉ T.vacua s) ∧ l ≠ T.hostPass := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · unfold LiveMap.corners at hv
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
          refine ⟨_, rfl, T.not_vacua_of_not_old ?_, ?_⟩
          · unfold LiveMap.cornerLabel
            split
            · exact T.physicalLabels.2.2
            · exact T.physicalLabels.2.1
          · unfold LiveMap.cornerLabel
            split
            · exact fun e => T.hostPassApart.2.2.2.1 e.symm
            · exact fun e => T.hostPassApart.2.2.1 e.symm
        · unfold LiveMap.copies at hv
          obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
          exact ⟨_, rfl, T.not_vacua_of_not_old T.physicalLabels.1, fun e => T.hostPassApart.2.1 e.symm⟩
      · exact absurd hv (by simp)
    · exact W.physical_off v hv
  refine ⟨fun v hv e => ?_, ReplayTable.NodeClauses.perm W.nodes (ReplayTable.NodeClauses.append
    (ReplayTable.NodeClauses.of_inl fun v hv => ?_) h.clauses)⟩
  · rcases List.mem_append.mp (W.nodes.subset hv) with hv | hv
    · obtain ⟨l, hl, -, hne⟩ := off v hv
      rw [hl, Sum.inl.injEq] at e
      exact hne e
    · exact h.noHostPass v hv e
  · obtain ⟨l, hl, hvac, -⟩ := off v hv
    exact ⟨l, hl, hvac⟩

end Written

/-! ## The move on the chord -/

/-- The junctions of an unfolded segment are grouping junctions. -/
theorem unfoldJunctions_junction (e₀ aW yOut : ℕ) :
    ∀ (ts : List SegTerm), ∀ v ∈ unfoldJunctions e₀ aW yOut ts, ∃ w, v.1 = .inr (junctionRecipe e₀ w)
  | [], v, hv => absurd hv List.not_mem_nil
  | [t], v, hv => ⟨aW, by rw [List.mem_singleton.mp hv]; rfl⟩
  | t :: t' :: ts, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨aW, rfl⟩
      · exact unfoldJunctions_junction e₀ aW yOut (t' :: ts) v hv

section Chord

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The move on the chord keeps the anchor clauses of the old nodes** (for Lemma 14.13): the old nodes off the
interior keep them on the program extended by the empty word, the interior is renamed, and the unfolded segment adds
grouping junctions, which read the program after the move. -/
theorem tag3WriteChord_oldAnchor {M M' : LiveMap} {hostIn root : ℕ → ℕ} {legs : ℕ → List ℕ}
    {fringe : ℕ → List FringeLeaf} {d e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold old : List MacroVertex} {base : ℕ}
    {m : Macro} {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {physical' : List MacroVertex} {root' : ℕ → ℕ}
    {stem' : ℕ → List StripLink} {fringe' : ℕ → List FringeLeaf}
    (W' : WrittenData T M' (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) hostIn' legs'
      physical' (chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m) root' stem' fringe')
    (sub : ∀ v ∈ Oold, v ∈ old) (h : T.OldAnchor m.1 old) :
    T.OldAnchor (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).1
      (chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m) := by
  have prog : (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).1 =
      m.1 ++ [WordNode.empty] := rfl
  have within : ∀ v ∈ chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m, ∀ recipe,
      v.1 = .inr recipe → recipe.Within (m.1 ++ [WordNode.empty]).length := fun v hv recipe hr => by
    rw [← prog]
    exact W'.wf.recipes v (W'.nodes.symm.subset (List.mem_append_right _ hv)) recipe hr
  rw [prog]
  unfold chordOldAfter chordInterior at within ⊢
  refine (((h.of_subset fun v hv => (eraseAll_sublist' old Oold).subset hv).extend _).append
    (((h.of_subset sub).rename _).extend _)).append ?_
  exact OldAnchor.of_junctions (unfoldJunctions_junction _ _ _ _) fun v hv => within v (List.mem_append_right _ hv)

end Chord

/-! ## The move of tag 3 -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of tag 3 keeps the anchor clauses at every node** (for Lemma 14.13): on a
white bigon of a route-typed shape, at written data of the shape with a face assignment of its stems, when no node of
the state is a host passage and every node satisfies the node clauses, the same holds at every node of the state after
the move. -/
theorem Shape.tag3State_anchor [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (noHostPass : ∀ v ∈ s.1.2.2, v.1 ≠ .inl T.hostPass) (clauses : T.NodeClauses s.1.1 s.1.2.2) :
    (∀ v ∈ (T.tag3State X M hostIn legs root stem fringe d s).1.2.2, v.1 ≠ .inl T.hostPass) ∧
      T.NodeClauses (T.tag3State X M hostIn legs root stem fringe d s).1.1
        (T.tag3State X M hostIn legs root stem fringe d s).1.2.2 := by
  have oldIn : ∀ v ∈ old, v ∈ s.1.2.2 := fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)
  have anchor₀ : T.OldAnchor s.1.1 old :=
    ⟨clauses.of_subset oldIn, fun v hv => noHostPass v (oldIn v hv),
      fun v hv recipe hr => W.wf.recipes v (oldIn v hv) recipe hr⟩
  obtain ⟨rest, -, -, -, W₂, -, C, -, -, -, -, -, anchorG⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      (fun v hv => clauses.vacuumPorts v (oldIn v hv)) (fun v hv => clauses.cupsOld v (oldIn v hv)) W F
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  set G := T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest with hG
  set s₂ := T.tag3GatherState X M D₀ d rest s with hs₂
  have Wg : WrittenData T M s₂.1 G.hostIn G.legs (T.stemPhysical M G.root G.stem G.fringe) G.old G.root G.stem
      G.fringe := W₂
  have W' := tag3WriteChord_written T Wg bg s₂.freshBase (fun _ hx => s₂.drawingName_lt_freshBase hx)
    s₂.freshBase_mod C col' sh' step
  have anchorF := tag3WriteChord_oldAnchor W' (fun v hv => C.interior.subset hv) (anchorG anchor₀)
  have e : T.tag3State X M hostIn legs root stem fringe d s = T.tag3StateFrom X M D₀ d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  rw [e]
  exact W'.anchorClauses anchorF

end ReplayTable

namespace CoreProg

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

variable {T}

/-- **The move of tag 3 at a state and a row keeps the four clauses of the anchor of the route at every node**
(for Lemma 14.13): no node a host passage, the owners avoiding every
label read by no writer of an owner, every vacuum reading one wire unflagged, and every cup factor of an owner reading a
word of old letters, on a written route-typed shape whose corner-labelled nodes on the live legs are the corners, at a
row whose map is the live map and whose dart is a white bigon. -/
theorem tag3Core_anchor [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (htab : tab.Correct T X) (hlt : lt.Correct X val) (entrance : MacroState) (M M' : LiveMap)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf)
    (noHostPass : ∀ v ∈ s.1.1.2.2, v.1 ≠ .inl T.hostPass)
    (avoid : ∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ s.1.1.2.2)
    (vacPorts : ∀ v ∈ s.1.1.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ s.1.1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) :
    (∀ v ∈ (tag3Core T tab lt s step).1.1.2.2, v.1 ≠ .inl T.hostPass) ∧
      (∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ (tag3Core T tab lt s step).1.1.2.2) ∧
      (∀ v ∈ (tag3Core T tab lt s step).1.1.2.2, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)])) ∧
      ∀ v ∈ (tag3Core T tab lt s step).1.1.2.2, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
        (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters ((tag3Core T tab lt s step).1.1.1.word w)) ∧
          ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters ((tag3Core T tab lt s step).1.1.1.word w) := by
  have oldIn : ∀ v ∈ old, v ∈ s.1.1.2.2 := fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)
  have A := readDataTab_agree hM W hcn
  obtain ⟨hu, -⟩ := tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes (fun v hv => vacPorts v (oldIn v hv)) (fun v hv => cupsOld v (oldIn v hv)) W F _ A
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg, hu]
  obtain ⟨h₁, h₂⟩ := ReplayTable.Shape.tag3State_anchor T X entrance M M' s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg col' sh' cut P FR typed vacOne vacTypes (W.of_agree A)
    (F.of_agree A.stem A.fringe) noHostPass ⟨avoid, vacPorts, cupsOld⟩
  exact ⟨h₁, h₂.avoid, h₂.vacuumPorts, h₂.cupsOld⟩

end Core

end CoreProg

end SymPlGH.Record.Direct
