module

public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.SweepOldSteps

/-!
# The grouping junctions and the new words of the black bigon move read old letters

See Section 14. The writer of the black
bigon move reads the empty word at the length of the word program before the move (`tag1Write_emptyWord`). Its steps
write grouping junctions on old words and new words of old and physical letters (`tag1Write_oldSteps`): the
preparation (`tag1Prepare_oldSteps`), the sweep (`sweep_oldSteps`), the closing of the face (`tag1Close_keep`) and the
two
merges, whose renaming fixes the old nodes. So the non-physical nodes of the written drawing are the old nodes and
grouping junctions reading old words (`tag1Write_oldJunctions`), and every word written at a new address of the program
has old and physical letters (`tag1Write_newLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The preparation of the black bigon move extends the word program with the empty word.** -/
theorem progExtends_tag1Prepare_empty (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends (m.extendWords [.empty]) (T.tag1Prepare M hostIn legs root stem fringe d b m) := by
  unfold tag1Prepare
  dsimp only
  refine ProgExtends.trans ?_ (T.progExtends_sideBY _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideA _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideBX _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_sideA _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
  exact ProgExtends.refl _

/-- **The writer of the black bigon move extends the word program with the empty word.** -/
theorem progExtends_tag1Write_empty (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends (m.extendWords [.empty]) (T.tag1Write M hostIn legs root stem fringe d b m) := by
  unfold tag1Write
  dsimp only
  exact progExtends_mergeRegion (progExtends_mergeRegion (((T.progExtends_tag1Prepare_empty M hostIn legs root stem
    fringe d b m).trans (T.progExtends_sweep _ _ _ _ _ _ _ _ _ _ _)).trans (T.progExtends_closeFace _ _ _ _ _ _ _ _ _))
    _ _ _) _ _ _

/-- **The empty word of the black bigon move**: the writer reads the empty word at the length of the word program of
the drawing before the move. -/
theorem tag1Write_emptyWord (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    (T.tag1Write M hostIn legs root stem fringe d b m).1.word m.1.length = [] ∧
      m.1.length < (T.tag1Write M hostIn legs root stem fringe d b m).1.length := by
  obtain ⟨more,e⟩ := T.progExtends_tag1Write_empty M hostIn legs root stem fringe d b m
  have e' : (T.tag1Write M hostIn legs root stem fringe d b m).1 = (m.1 ++ [WordNode.empty]) ++ more := e
  have lt : m.1.length < (m.1 ++ [WordNode.empty]).length := by simp
  refine ⟨?_,?_⟩
  · rw [e',WordProgram.word_append _ _ lt]
    exact WordProgram.word_snoc_empty m.1
  · rw [e',List.length_append]
    omega

/-- **The steps of the black bigon move write junctions on old words and new words of old and physical letters**
(Lemmas 14.9 and 14.23): the preparation, the sweep, the closing of the face and the two merges,
with a renaming that fixes
every name below the base other than the host ribbon written by the bare corner `bx`. -/
theorem tag1Write_oldSteps (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∃ ρ : ℕ → ℕ, (∀ x, x < b → x ≠ hostName (M.name (M.rotBefore (M.pair (M.face d)))) → ρ x = x) ∧
      T.OldSteps m.1 m.1.length ρ m (T.tag1Write M hostIn legs root stem fringe d b m) := by
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := tag1SideX M legs root stem fringe d b with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn with hE
  set mS := T.sweep se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  set mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName se b n 8 fs U V with hτ
  set ax := ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),
    sweepName b 0 3])).2.headD (0,false)).1 with hax
  set cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4])
    with hcy
  set ay := (cy.2.headD (0,false)).1 with hay
  set ay' := ((cy.2.drop 1).headD (0,false)).1 with hay'
  set m₁ := mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)] with hm₁
  have hw : T.tag1Write M hostIn legs root stem fringe d b m =
      m₁.mergeRegion [copyNode T.L [ay,ay']] [] [(ay,ay')] := rfl
  have physCopy : ∀ (a u : ℕ), ∀ v ∈ [copyNode T.L [a,u]], T.physNode v = true := fun a u v hv => by
    rw [List.mem_singleton.mp hv]; exact T.physNode_copy _
  have hP : T.OldSteps m.1 m.1.length (fun x => x) m m₈ :=
    T.tag1Prepare_oldSteps M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have hS : T.OldSteps m.1 m.1.length τ m₈ mS :=
    T.sweep_oldSteps se b m.1.length m.1 mates n 8 fs m₈ U V (hostIn (M.face d)) (hostName (M.name (M.face d))) vIn
      X le_rfl St (hP.pre T ⟨[],(List.append_nil _).symm⟩)
  obtain ⟨-,-,-,-,-,-,-,-,-,hC,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  have hM₁ : T.OldSteps m.1 m.1.length (mergeRename [(ax,sweepName b 0 3)]) mC m₁ :=
    T.oldSteps_mergeRegion m.1 m.1.length mC _ [] _ (physCopy _ _)
  have hM₂ := T.oldSteps_mergeRegion m.1 m.1.length m₁ [copyNode T.L [ay,ay']] [] [(ay,ay')] (physCopy _ _)
  have hay'τ : ay' = τ (sweepName b 0 4) := by
    show ((cy.2.drop 1).headD (0,false)).1 = _
    rw [hcy,sweepTrack_eq,renameNode_copyNode_two]; rfl
  rw [hw]
  refine ⟨_,fun x hx h₁ => ?_,(((hP.trans T hS).trans T hC).trans T hM₁).trans T hM₂⟩
  have below : ∀ k j, x ≠ sweepName b k j := fun k j e => by have := sweepName_ge b k j; omega
  have fx : τ x = x := sweepTrackName_fix se b n 8 fs U V x (fun k' _ => below k' 1) (below 0 4) h₁
  have xay' : x ≠ ay' := fun e => below 0 4 (sweepTrackName_injective se b n 8 fs U V
    (fx.trans (e.trans hay'τ)))
  simp only [Function.comp_apply]
  rw [fx,mergeRename_single_ne _ _ x (below 0 3),mergeRename_single_ne _ _ x xay']

/-- **The non-physical nodes after the black bigon move are the old nodes and grouping junctions on old words**
(Section 14): the renaming of the writer fixes every port of an old node, which reads a ribbon of old
letters, so no host ribbon. -/
theorem tag1Write_oldJunctions (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∃ J : List MacroVertex, (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d b m).2.2).Perm (old ++ J) ∧
      ∀ v ∈ J, T.OldJunction m.1.length (T.tag1Write M hostIn legs root stem fringe d b m) v := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨ρ,fix,⟨J,e,hJ⟩,-⟩ :=
    T.tag1Write_oldSteps M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have pm := T.nonPhys_written W oldNP
  have notHost : ∀ u ∈ old, ∀ p ∈ u.2, ∀ i ∈ M.blackDarts, p.1 ≠ hostName (M.name i) := fun u hu p hp i hi e =>
    T.physicalLetters.2.2 (oldPorts u hu p hp (T.L.host, false)
        (by rw [e, W.hostWord i hi]; exact List.mem_singleton_self _))
  have fixOld : ∀ u ∈ T.nonPhys m.2.2, renameNode ρ u = u := by
    intro u hu
    have hu' : u ∈ old := pm.subset hu
    have um : u ∈ m.2.2 := (List.mem_filter.mp hu).1
    exact renameNode_eq_self ρ u fun p hp => fix p.1 (hb _ (W.wf.ports u um p hp)) (notHost u hu' p hp _ bxB)
  refine ⟨J,?_,hJ⟩
  have em : (T.nonPhys m.2.2).map (renameNode ρ) = T.nonPhys m.2.2 := by
    conv_rhs => rw [← List.map_id (T.nonPhys m.2.2)]
    exact List.map_congr_left fixOld
  rw [e,em]
  exact pm.append_right J

/-- **The words written by the black bigon move have old and physical letters** (Section 14): every word at an
address past the word program of the drawing before the move. -/
theorem tag1Write_newLetters (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ w, m.1.length ≤ w → ∀ a ∈ (T.tag1Write M hostIn legs root stem fringe d b m).1.word w,
      a.1 ∈ T.oldLetters ∨ a.1 = T.L.strandL ∨ a.1 = T.L.strandR ∨ a.1 = T.L.host := by
  obtain ⟨-, -, -, more, e, ok⟩ := T.tag1Write_oldSteps M m hostIn legs physical old root stem fringe W d bb b hb mates
      hrx hry
  intro w hw a ha
  rw [e] at ha
  exact word_append_letters m.1 more T.LetterOK ok w hw a ha

end ReplayTable

end SymPlGH.Record.Direct
