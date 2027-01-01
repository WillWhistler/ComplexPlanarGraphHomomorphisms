module

public import SymPlGH.Even.Direct.Bigon.BigonWriteWritten
public import SymPlGH.Even.Direct.Bigon.BigonOldShape
public import SymPlGH.Even.Direct.MoveCreated
public import SymPlGH.Even.Direct.Bigon.BigonJunctionWords
public import SymPlGH.Even.Direct.WrittenLetters
public import SymPlGH.Even.Direct.Bigon.BigonTag1Opposite
public import SymPlGH.Even.Direct.WrittenPhysical

/-!
# The state after the black bigon move

See Section 14. The replay state after the black
bigon move keeps the clauses of its record (`tag1State_recordAll`): the record is well formed with the events of the
move, the strand starts stay named by the record, and the names of the entrance stay named. It writes the live map after
the cut (`tag1State_shape`): the written
data after the move (`tag1Write_written`) give the nodes and the physical clause; the non-physical nodes of the new
drawing are the old nodes, which keep their clauses (`tag1State_oldClauses`), and grouping junctions reading old words,
record nodes in the owner form whose ports read old letters (`junction_oldPorts`); every letter is old or physical
(`WrittenData.letters`); an island probe reads the old program or new words of old and physical letters. The planarity
of the new drawing, the based words of its old ribbons, the words of the junctions, the letters of the new words of the
program, the two ends of the old ribbons, the history and the face assignment after the cut are the hypotheses of
`tag1State_shape`; the move gives the words of the junctions, the letters and the two ends of the old ribbons
(`tag1State_shape_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The record clauses after the black bigon move** (for Lemma 14.13): the record well formed, the strand
starts named by the record, the entrance names kept. -/
theorem tag1State_recordAll (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    WiringWellFormed (T.tag1State M hostIn legs root stem fringe d s).wiring ∧
      (∀ st ∈ (T.tag1State M hostIn legs root stem fringe d s).strands,
        st.1 ∈ recordNames (T.tag1State M hostIn legs root stem fringe d s).wiring) ∧
      ∀ e ∈ entrance.1.2.1.map Prod.fst, e ∈ recordNames (T.tag1State M hostIn legs root stem fringe d s).wiring := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb mates hrx
    hry
  obtain ⟨-,inB,-⟩ := blackBigon_darts T s.1 hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have newWF := T.wiringWellFormed_tag1Events M hostIn legs root stem fringe d s.freshBase s.1 mates
    (fun j hj y hy => hb y (W.stemNames (inB j (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
      tauto)) y (List.mem_append_right _ hy)))
    (fun x hx => by
      obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
      exact hb x (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx⟩)))
    ((List.nodup_flatMap.mp W.leafOlds).1 d dB) X St
  obtain ⟨wiring,names⟩ := T.tag1State_record M hostIn legs root stem fringe d s shape.wiring newWF
  have hstr : (T.tag1State M hostIn legs root stem fringe d s).strands = s.strands := by
    unfold tag1State
    rw [MacroState.afterMove_strands]
  exact ⟨wiring,startsNamed_of_record shape.strands hstr names,fun e he => names e (shape.entranceNames e he)⟩

/-- **The state after the black bigon move writes the live map after the cut** (Section 14), given
the planarity of the new drawing, the based words of its old ribbons, the grouping junctions of the move reading old
words, the new words of the program reading old and physical letters, the two ends of its old ribbons, its history and
the face assignment after the cut. -/
theorem tag1State_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (planar : (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).toMap.IsPlanar)
    (based : ∀ e ∈ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).ribbonNames,
      (∀ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) e, a.1 ∈ T.oldLetters) →
      PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) e))
    (junctions : ∃ J : List MacroVertex,
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2).Perm (old ++ J) ∧
      ∀ v ∈ J, T.OldJunction s.1.1.length (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) v)
    (newLetters : ∀ w, s.1.1.length ≤ w →
      ∀ a ∈ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).1.word w,
        a.1 ∈ T.oldLetters ∨ a.1 = T.L.strandL ∨ a.1 = T.L.strandR ∨ a.1 = T.L.host)
    (opposite : OldOpposite T.oldLetters (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1))
    (history : ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag1State M hostIn legs root stem fringe d s).StartsOf Wh ∧
      (T.tag1State M hostIn legs root stem fringe d s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh) (T.tag1State M hostIn legs root stem fringe d s).wiring))
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).ribbonNames,
        (∃ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2, ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeBigon M hostIn legs root stem fringe d s.freshBase i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stemBigon M hostIn legs root stem fringe d s.freshBase i,
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    Shape T entrance M' (T.tag1State M hostIn legs root stem fringe d s)
      (hostInBigon M hostIn legs root stem fringe d s.freshBase)
      (legsBigon M hostIn legs root stem fringe d s.freshBase)
      [] (T.physicalBigon M M' hostIn legs root stem fringe d s.freshBase)
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have W' := T.tag1Write_written M M' s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb mates hrx hry
    oldNP col' sh' step
  obtain ⟨wiring,strands,entranceNames⟩ :=
    T.tag1State_recordAll entrance M s hostIn legs physical old root stem fringe shape W d bb mates hrx hry
  have oldC := T.tag1State_oldClauses entrance M s hostIn legs physical old root stem fringe shape W d bb mates hrx hry
  obtain ⟨J,pJ,hJ⟩ := junctions
  have e₀word := (T.tag1Write_emptyWord M hostIn legs root stem fringe d s.freshBase s.1).1
  have typed : TypedStep T allOneRoute s.1 (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) :=
    (T.tag1Write_value M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase hb mates hrx hry).2.2
      allOneRoute T.allOneRoute_physicalOne
  -- the state after the move: its drawing, its nesting record and its probes
  have d1 : (T.tag1State M hostIn legs root stem fringe d s).1 =
      T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1 := by
    simp only [tag1State,MacroState.afterMove]
  have dn : (T.tag1State M hostIn legs root stem fringe d s).nesting =
      (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).nestingOf := by
    simp only [tag1State,MacroState.afterMove,MacroState.nesting]
  have dp : (T.tag1State M hostIn legs root stem fringe d s).probes = s.probes := by
    simp only [tag1State,MacroState.afterMove,MacroState.probes]
  revert history wiring strands entranceNames oldC d1 dn dp
  generalize T.tag1State M hostIn legs root stem fringe d s = st
  intro history wiring strands entranceNames oldC d1 dn dp
  revert planar based newLetters opposite faces W' pJ hJ e₀word typed d1 dn
  generalize T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1 = m'
  intro planar based newLetters opposite faces W' pJ hJ e₀word typed d1 dn
  subst d1
  have cls : ∀ v ∈ T.nonPhys st.1.2.2, v ∈ old ∨ T.OldJunction s.1.1.length st.1 v := fun v hv =>
    (List.mem_append.mp (pJ.subset hv)).imp id (hJ v)
  have vIn : ∀ v ∈ T.nonPhys st.1.2.2, v ∈ st.1.2.2 := fun v hv => (List.mem_filter.mp hv).1
  have ext : ProgExtends s.1 st.1 := typed.1
  -- the ports of the non-physical nodes read old letters
  have oldPorts' : ∀ v ∈ T.nonPhys st.1.2.2, ∀ p ∈ v.2, ∀ a ∈ macroWord st.1 p.1, a.1 ∈ T.oldLetters := by
    intro v hv
    rcases cls v hv with ho | ⟨w,hrec,-,wold⟩
    · exact (oldC v ho).2.2.2
    · exact T.junction_oldPorts allOneRoute W.wf typed (vIn v hv) hrec le_rfl wold
  refine { wellFormed := W'.wf
           plane := by rw [dn]; exact Macro.isPlaneDrawing_nestingOf st.1 planar
           nodes := W'.nodes
           legWord := fun i hi => ?_
           hostWord := W'.hostWord
           oldNodes := ?_
           oldNatural := ?_
           normalForm := ?_
           letters := W'.letters T oldPorts'
           oldPorts := oldPorts'
           oldBased := based
           entranceNames := entranceNames
           probes := ?_
           probesWithin := fun p hp => by
             obtain ⟨more,e⟩ := ext
             rw [e,List.length_append]
             rw [dp] at hp
             exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
           wiring := wiring
           strands := strands
           opposite := opposite
           history := history
           physicalClause := ?_ }
  · rw [W'.legWord T hi]
    simp [LiveMap.letter,PhysicalLabels.strand]
  · -- the non-physical nodes are record nodes
    intro v hv
    rcases cls v hv with ho | ⟨w,hrec,-,wold⟩
    · exact (oldC v ho).1
    · refine Or.inr ⟨junctionRecipe s.1.1.length w,hrec,by simp [junctionRecipe,Expr.labels],
        fun w' hw' a ha => Or.inl ?_⟩
      simp [junctionRecipe,Expr.addresses] at hw'
      rcases hw' with rfl | rfl
      · rw [e₀word] at ha; exact absurd ha List.not_mem_nil
      · exact wold a ha
  · -- natural or vacua
    intro v hv hl
    rcases cls v hv with ho | ⟨w,hrec,-,-⟩
    · exact (oldC v ho).2.1 hl
    · obtain ⟨l,el⟩ := hl
      rw [hrec] at el
      cases el
  · -- the owner form
    intro v hv recipe hr
    rcases cls v hv with ho | ⟨w,hrec,-,wold⟩
    · exact (oldC v ho).2.2.1 recipe hr
    · rw [hrec] at hr
      cases hr
      exact (T.junctionRecipe_normalForm st.1.1 _ _ e₀word wold).ownerForm
  · -- the island probes read the old program or new words of old and physical letters
    intro p hp
    rw [dp] at hp
    obtain ⟨labels,words⟩ := shape.probes p hp
    refine ⟨labels,fun w hw a ha => ?_⟩
    by_cases hlt : w < s.1.1.length
    · obtain ⟨more,e⟩ := ext
      have same : st.1.1.word w = s.1.1.word w := by rw [e]; exact WordProgram.word_append _ _ hlt
      have ha' : a ∈ s.1.1.word w := by rw [← same]; exact ha
      exact words w hw a ha'
    · exact newLetters w (by omega) a ha
  · -- the physical material
    exact WrittenData.physicalClause W' faces

/-- **The state after the black bigon move writes the live map after the cut** (Section 14),
given the planarity of the new drawing, the based words of its old ribbons, its history and the face assignment after
the cut: the grouping junctions of the move read old words (`tag1Write_oldJunctions`), the new words of the program read
old and physical letters (`tag1Write_newLetters`), and the move keeps the two ends of the old ribbons
(`tag1Write_opposite`). -/
theorem tag1State_shape_of (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (planar : (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).toMap.IsPlanar)
    (based : ∀ e ∈ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).ribbonNames,
      (∀ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) e, a.1 ∈ T.oldLetters) →
      PathChain T.letterPath 1 (macroWord (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) e))
    (history : ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag1State M hostIn legs root stem fringe d s).StartsOf Wh ∧
      (T.tag1State M hostIn legs root stem fringe d s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh) (T.tag1State M hostIn legs root stem fringe d s).wiring))
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).ribbonNames,
        (∃ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1) e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2, ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeBigon M hostIn legs root stem fringe d s.freshBase i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stemBigon M hostIn legs root stem fringe d s.freshBase i,
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    Shape T entrance M' (T.tag1State M hostIn legs root stem fringe d s)
      (hostInBigon M hostIn legs root stem fringe d s.freshBase)
      (legsBigon M hostIn legs root stem fringe d s.freshBase)
      [] (T.physicalBigon M M' hostIn legs root stem fringe d s.freshBase)
      (T.nonPhys (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.2) :=
  T.tag1State_shape entrance M M' s hostIn legs physical old root stem fringe shape W d bb mates hrx hry col' sh' step
    planar based (T.tag1Write_oldJunctions M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase
      (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry
      (fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)) shape.oldPorts)
    (T.tag1Write_newLetters M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase
      (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry)
    (T.tag1Write_opposite M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase
      (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry shape.opposite) history faces

end ReplayTable

end SymPlGH.Record.Direct
