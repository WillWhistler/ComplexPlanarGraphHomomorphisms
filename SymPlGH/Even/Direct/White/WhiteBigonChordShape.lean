module

public import SymPlGH.Even.Direct.White.WhiteBigonChordFlags
public import SymPlGH.Even.Direct.ShapeHistory
public import SymPlGH.Even.Direct.ReplacePlanar
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeB
public import SymPlGH.Even.Direct.Seed.SeedShape
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.White.WhiteBigonChordPlane
public import SymPlGH.Even.Direct.White.WhiteBigonChordFaces
public import SymPlGH.Even.Direct.WrittenPhysical

/-!
# The state after the move on a white bigon read as one chord is a `Shape` of the live map after the cut

Theorem 14.10 and Lemma 14.23. `tag3StateChord_shape`: the
written data after the move (`tag3WriteChord_written`) give the nodes and the physical clause; the old nodes are the old
nodes of the state but the interior, the interior writing `e₁` in place of `u`, and the grouping junctions of the
unfolded segment: record nodes, natural or vacua, in the owner form, touching ribbons of old letters only. The record
(`tag3StateChord_record`) appends a continuation of the whole word of `e₃` onto every new `Y` ribbon and keeps the
strand starts, named by the record; the replay from labelled words emptied above the base whose positions are the starts
(`history_fresh_starts`) gives every new `Y` ribbon the word of `e₃`. Every old ribbon has ends with opposite flags
(`tag3WriteChord_opposite`). The new drawing is plane: the COPY legs follow the rotation, and every node of the interior
is joined to `u` or to `w` through its ribbons, so the interior is one disk on `u` and `w` or two disks
(`tag3WriteChord_isPlanar`). The face assignment after the cut comes from the one before it (`tag3WriteChord_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace ReplayTable

/-- **The record after the move on a white bigon read as one chord** (Lemmas 14.23 and 14.34): the wiring record
with the continuations onto the new `Y` ribbons is well formed, the ribbons of the entrance and the strand starts stay
named, and the replay from the entrance, whose positions are the starts, reproduces every ribbon of old letters. -/
theorem tag3StateChord_record (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (b : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    WiringWellFormed (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).wiring ∧
    (∀ e ∈ entrance.1.2.1.map Prod.fst,
      e ∈ recordNames (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).wiring) ∧
    (∀ st ∈ (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).strands,
      st.1 ∈ recordNames (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).wiring) ∧
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).StartsOf Wh ∧
      (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh)
          (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).wiring) := by
  set base := s.freshBase with hbase
  have below : ∀ x ∈ s.1.2.1.map Prod.fst, x < base := fun x hx => s.drawingName_lt_freshBase hx
  have mod : base % 3 = 2 := s.freshBase_mod
  have ribbons := tag3WriteChord_ribbons T W b base below mod C
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh; cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  have e₃Q : e₃ ∈ chainYs (stem (M.bigonQ d)) := by rw [C.stemQ]; simp [chainYs]
  have he₃ : e₃ ∈ s.1.2.1.map Prod.fst := W.stemNames qB e₃ (List.mem_append_right _ e₃Q)
  have lQ := (W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false)
    (by rw [C.stemQ]; exact List.mem_singleton_self _)
  simp only at lQ
  obtain ⟨we₃,oldW,-⟩ := lQ
  have oldE₃ : ∀ a ∈ macroWord s.1 e₃, a.1 ∈ T.oldLetters := by rw [we₃]; exact oldW
  set m' := T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base s.1 with hm'
  set Y := chordNewYs M fringe base d with hY
  set len := (macroWord s.1 e₃).length with hlen
  have s'eq : T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s =
      (m',(s.wiring ++ contEvents e₃ len Y,(s.strands,(s.probes,m'.nestingOf)))) := rfl
  rw [s'eq]
  -- the new `Y` ribbons: distinct, above the base
  have Ynd : Y.Nodup := chordNewYs_nodup M fringe base d (by
    have := chordSeg_segNd T W b base below C
    exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp this).2).2).2).2).2)
  have Yhigh : ∀ y ∈ Y, base ≤ y := fun y hy => by
    obtain ⟨k,hk⟩ := chordNewYs_kind M fringe base d y hy
    rcases hk with rfl | rfl
    · exact le_trans (by omega) (chordFresh_ge base k 2)
    · exact le_trans (by omega) (chordFresh_ge base k 3)
  have e₃Y : e₃ ∉ Y := fun h => by have := Yhigh e₃ h; have := below e₃ he₃; omega
  -- the wiring record
  have wiring : WiringWellFormed (s.wiring ++ contEvents e₃ len Y) :=
    wiringWellFormed_append_of_base s _ shape.wiring (wiringWellFormed_contEvents e₃ len Y e₃Y Ynd) (by
      intro ev hev out hout
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hev
      right
      simp [WiringEvent.outputs,WiringEvent.inputCount,WiringEvent.continuation,WiringEvent.join] at hout
      subst hout
      exact Yhigh y hy)
  -- the history: the replay from labelled words emptied above the base
  obtain ⟨Wh,agree,starts,hist,empty⟩ := shape.history_starts
  set L₁ := replayRecord (entranceLabel Wh) s.wiring with hL₁
  have hE₃ := hist e₃ he₃ oldE₃
  have hlenL : (L₁ e₃).length ≤ len := by rw [hlen,← hE₃,List.length_map]
  obtain ⟨rY,rOff⟩ := replay_contEvents e₃ len Y L₁ hlenL e₃Y Ynd (fun y hy => empty y (Yhigh y hy))
  refine ⟨wiring,fun e he => ?_,fun st hst => ?_,Wh,agree,starts.of_strands rfl,fun e he hold => ?_⟩
  · -- the ribbons of the entrance stay named
    unfold recordNames
    rw [List.flatMap_append]
    exact List.mem_append_left _ (shape.entranceNames e he)
  · -- the strand starts stay named
    unfold recordNames
    rw [List.flatMap_append]
    exact List.mem_append_left _ (shape.strands st hst)
  · -- the replay gives every new `Y` ribbon the word of `e₃`
    rw [replayRecord_append,← hL₁]
    rcases ribbons e he with ⟨lt,em,hw⟩ | ⟨-,hy,hw⟩ | ⟨-,sh,hw⟩
    · have eY : e ∉ Y := fun h => by have := Yhigh e h; omega
      rw [rOff e eY,hw]
      exact hist e em (by rw [← hw]; exact hold)
    · rw [rY e hy,hw,hE₃]
    · exact absurd (hold _ (by rw [hw]; exact List.mem_singleton_self _)) (physLetter sh)

/-- **The state after the move on a white bigon read as one chord writes the live map after the
cut** (Section 14), when every node of the interior is joined to the inner side `u` of the deleted `P` stem
or to the inner side `w` of the deleted `Q` stem through the ribbons of the interior, from the face assignment of the
written state before the move. -/
theorem tag3StateChord_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (b : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M.count ≠ 0 → ∀ e ∈ s.1.ribbonNames, (∃ a ∈ macroWord s.1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false) ∧
      (∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
        M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
        M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    Shape T entrance M' (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s) (hostInW M hostIn d)
      (chordLegsAfter M legs root fringe s.freshBase d) [] (chordPhysicalAfter T M M' root stem fringe s.freshBase d w)
      (chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old s.freshBase s.1) := by
  set base := s.freshBase with hbase
  have below : ∀ x ∈ s.1.2.1.map Prod.fst, x < base := fun x hx => s.drawingName_lt_freshBase hx
  have mod : base % 3 = 2 := s.freshBase_mod
  have W' := tag3WriteChord_written T W b base below mod C col' sh' step
  obtain ⟨wiring,entranceNames,strands,history⟩ :=
    T.tag3StateChord_record entrance M s hostIn legs physical old root stem fringe shape W d b C
  have ribbons := tag3WriteChord_ribbons T W b base below mod C
  have ys := tag3WriteChord_ys T W b base below mod C
  have opposite := tag3WriteChord_opposite T W b base below mod C shape.opposite shape.oldPorts
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh; cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  obtain ⟨⟨pB,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  have e₃Q : e₃ ∈ chainYs (stem (M.bigonQ d)) := by rw [C.stemQ]; simp [chainYs]
  have he₃ : e₃ ∈ s.1.2.1.map Prod.fst := W.stemNames qB e₃ (List.mem_append_right _ e₃Q)
  have lQ := (W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false)
    (by rw [C.stemQ]; exact List.mem_singleton_self _)
  simp only at lQ
  obtain ⟨we₃,oldW,basedW⟩ := lQ
  have lProgram := (W.chains _ pB).2 (e₁,u,legName (M.name (M.bigonP d)),true)
    (by rw [C.stemP]; exact List.mem_singleton_self _)
  simp only at lProgram
  obtain ⟨wue₁,-,-⟩ := lProgram
  set m' := T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base s.1 with hm'
  have d1 : (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).1 = m' := rfl
  have ws1 : m'.1 = s.1.1 ++ [WordNode.empty] := rfl
  have hn := W'.nodes
  -- the ports of the nodes of the layout are ribbons of the new drawing, the old ones below the base
  have oldIn : ∀ v ∈ chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base s.1, v ∈ m'.2.2 := fun v hv =>
    hn.symm.subset (List.mem_append_right _ hv)
  have low : ∀ e ∈ m'.2.1.map Prod.fst, e < base → macroWord m' e = macroWord s.1 e := fun e he lt => by
    rcases ribbons e he with ⟨-,-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩
    · exact h
    · omega
    · omega
  -- the junctions of the unfolded segment
  have junctionRecipe_of : ∀ (e₀ aW yOut : ℕ) (ts : List SegTerm), ∀ x ∈ unfoldJunctions e₀ aW yOut ts,
      x.1 = .inr (junctionRecipe e₀ aW) := by
    intro e₀ aW yOut ts
    induction ts with
    | nil => intro x hx; exact absurd hx List.not_mem_nil
    | cons t l ih =>
        intro x hx
        cases l with
        | nil =>
            simp only [unfoldJunctions,List.mem_singleton] at hx
            subst hx; rfl
        | cons t' l =>
            simp only [unfoldJunctions,List.mem_cons] at hx
            rcases hx with rfl | hx
            · rfl
            · exact ih x (by simpa [unfoldJunctions] using hx)
  have junctionPorts : ∀ (e₀ aW yOut : ℕ) (ts : List SegTerm), ∀ x ∈ unfoldJunctions e₀ aW yOut ts, ∀ p ∈ x.2,
      p.1 ∈ ts.map SegTerm.yo ∨ p.1 ∈ ts.dropLast.map SegTerm.y ∨ p.1 = yOut := by
    intro e₀ aW yOut ts
    induction ts with
    | nil => intro x hx; exact absurd hx List.not_mem_nil
    | cons t l ih =>
        intro x hx p hp
        cases l with
        | nil =>
            simp only [unfoldJunctions,List.mem_singleton] at hx
            subst hx
            simp [bundleNode] at hp
            rcases hp with rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inr (Or.inr rfl)
        | cons t' l =>
            simp only [unfoldJunctions,List.mem_cons] at hx
            rcases hx with rfl | hx
            · simp [bundleNode] at hp
              rcases hp with rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr (Or.inl (by simp))
            · rcases ih x (by simpa [unfoldJunctions] using hx) p hp with h | h | h
              · exact Or.inl (List.mem_cons_of_mem _ h)
              · exact Or.inr (Or.inl (by rw [List.dropLast_cons_cons,List.map_cons]; exact List.mem_cons_of_mem _ h))
              · exact Or.inr (Or.inr h)
  -- the words of the junctions
  have e₀word : m'.1.word s.1.1.length = [] := by rw [ws1]; exact WordProgram.word_snoc_empty s.1.1
  have aWword : m'.1.word (s.1.address e₃) = macroWord s.1 e₃ := by
    rw [ws1]; exact WordProgram.word_append s.1.1 _ (Macro.address_lt s.1 W.wf e₃ he₃)
  have oldE₃ : ∀ a ∈ macroWord s.1 e₃, a.1 ∈ T.oldLetters := by rw [we₃]; exact oldW
  -- the segment of the move
  have segJ : ∀ x ∈ unfoldJunctions s.1.1.length (s.1.address e₃) e₃ ((chordSeg M fringe base d).map SegTerm.xOut),
      ∀ p ∈ x.2, p.1 ∈ chordNewYs M fringe base d ∨ p.1 = e₃ := by
    intro x hx p hp
    rcases junctionPorts _ _ _ _ x hx p hp with h | h | h
    · obtain ⟨t,ht,e⟩ := List.mem_map.mp h
      obtain ⟨t₀,ht₀,rfl⟩ := List.mem_map.mp ht
      exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨t₀,ht₀,e⟩))
    · rw [← List.map_dropLast] at h
      obtain ⟨t,ht,e⟩ := List.mem_map.mp h
      obtain ⟨t₀,ht₀,rfl⟩ := List.mem_map.mp ht
      exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨t₀,ht₀,e⟩))
    · exact Or.inr h
  -- the interior writes `e₁` in place of `u`
  have interiorPorts : ∀ v ∈ Oold, (renameNode (fun e => if e = u then e₁ else e) v).2.flatMap
      (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord s.1)) := by
    intro v hv
    simp only [renameNode,List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    have vIn : v ∈ s.1.2.2 := W.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv))
    have pIn : p.1 ∈ s.1.2.1.map Prod.fst := W.wf.ports v vIn p hp
    have rIn : (if p.1 = u then e₁ else p.1) ∈ m'.2.1.map Prod.fst := by
      have hv' : renameNode (fun e => if e = u then e₁ else e) v ∈
          chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base s.1 :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hv))
      exact W'.wf.ports _ (oldIn _ hv') (_,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have e₁In : e₁ ∈ s.1.2.1.map Prod.fst :=
      W.stemNames pB e₁ (List.mem_append_right _ (by rw [C.stemP]; simp [chainYs]))
    have hword : macroWord m' (if p.1 = u then e₁ else p.1) = macroWord s.1 p.1 := by
      by_cases hu : p.1 = u
      · rw [show (if p.1 = u then e₁ else p.1) = e₁ from by simp [hu]] at rIn ⊢
        rw [low e₁ rIn (below e₁ e₁In),← wue₁,hu]
      · rw [show (if p.1 = u then e₁ else p.1) = p.1 from by simp [hu]] at rIn ⊢
        exact low p.1 rIn (below _ pIn)
    simp only [portWord,hword]
  refine { wellFormed := W'.wf
           plane := ?_
           nodes := W'.nodes
           legWord := fun i hi => ?_
           hostWord := W'.hostWord
           oldNodes := ?_
           oldNatural := ?_
           normalForm := ?_
           letters := ?_
           oldPorts := ?_
           oldBased := fun e he hold => by
             rcases ribbons e he with ⟨-,em,hw⟩ | ⟨-,-,hw⟩ | ⟨-,sh,hw⟩
             · rw [d1,hw] at hold ⊢
               exact shape.oldBased e em hold
             · rw [d1,hw,we₃]
               exact basedW
             · rw [d1,hw] at hold
               exact absurd (hold _ (List.mem_singleton_self _)) (physLetter sh)
           entranceNames := entranceNames
           probes := ?_
           probesWithin := fun p hp => by
             rw [d1,ws1,List.length_append]
             exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
           wiring := wiring
           strands := strands
           opposite := ?_
           history := history
           physicalClause := ?_ }
  · -- the new drawing is plane with its nesting record
    exact Macro.isPlaneDrawing_nestingOf m'
      (tag3WriteChord_isPlanar T W b base below mod C (copyRot_nodup W.copy_rot) attached shape.plane.planar)
  · rw [d1,W'.legWord T hi]
    simp [LiveMap.letter,PhysicalLabels.strand]
  · -- the old nodes are record nodes
    intro v hv
    simp only [chordOldAfter,chordInterior,chordNamesOf,List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · rcases shape.oldNodes v (eraseAll_subset _ _ v hv) with ⟨l,hl,e⟩ | ⟨recipe,e,labels,words⟩
      · exact Or.inl ⟨l,hl,e⟩
      · refine Or.inr ⟨recipe,e,labels,fun w' hw' a ha => ?_⟩
        rw [d1,ws1,word_extendEmpty] at ha
        exact words w' hw' a ha
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
      rcases shape.oldNodes v₀ (C.interior.subset hv₀) with ⟨l,hl,e⟩ | ⟨recipe,e,labels,words⟩
      · exact Or.inl ⟨l,hl,by simpa [renameNode] using e⟩
      · refine Or.inr ⟨recipe,by simpa [renameNode] using e,labels,fun w' hw' a ha => ?_⟩
        rw [d1,ws1,word_extendEmpty] at ha
        exact words w' hw' a ha
    · refine Or.inr ⟨junctionRecipe s.1.1.length (s.1.address e₃),junctionRecipe_of _ _ _ _ v hv,
        by simp [junctionRecipe,Expr.labels],fun w' hw' a ha => Or.inl ?_⟩
      simp [junctionRecipe,Expr.addresses] at hw'
      rcases hw' with rfl | rfl
      · rw [d1,e₀word] at ha; exact absurd ha List.not_mem_nil
      · rw [d1,aWword] at ha; exact oldE₃ a ha
  · -- natural or vacua
    intro v hv hl
    obtain ⟨l,el⟩ := hl
    have hvo := hv
    simp only [chordOldAfter,chordInterior,chordNamesOf,List.mem_append] at hvo
    rcases hvo with (hv' | hv') | hv'
    · have hv₀ := eraseAll_subset _ _ v hv'
      rcases shape.oldNatural v hv₀ ⟨l,el⟩ with nat | vac
      swap
      · exact Or.inr vac
      refine Or.inl ?_
      have ports : v.2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord s.1)) := by
        refine List.flatMap_congr fun p hp => ?_
        have vIn : v ∈ s.1.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv₀)
        have pIn : p.1 ∈ s.1.2.1.map Prod.fst := W.wf.ports v vIn p hp
        have rIn : p.1 ∈ m'.2.1.map Prod.fst := W'.wf.ports v (oldIn v hv) p hp
        simp only [portWord,low p.1 rIn (below _ pIn)]
      intro n' h hp'
      have := nat n' h hp'
      unfold nodeState at this ⊢
      rw [el] at this ⊢
      simp only at this ⊢
      rw [d1,ports]
      exact this
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv'
      have el₀ : v₀.1 = .inl l := by simpa [renameNode] using el
      rcases shape.oldNatural v₀ (C.interior.subset hv₀) ⟨l,el₀⟩ with nat | ⟨sh,l',hl',e'⟩
      swap
      · exact Or.inr ⟨sh,l',hl',by simpa [renameNode] using e'⟩
      refine Or.inl ?_
      intro n' h hp'
      have := nat n' h hp'
      unfold nodeState at this ⊢
      rw [el₀] at this
      rw [el]
      simp only at this ⊢
      rw [← interiorPorts v₀ hv₀] at this
      rw [d1]
      exact this
    · rw [junctionRecipe_of _ _ _ _ v hv'] at el
      cases el
  · -- the owner form
    intro v hv recipe hr
    simp only [chordOldAfter,chordInterior,chordNamesOf,List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · have hv₀ := eraseAll_subset _ _ v hv
      have within := W.wf.recipes v (W.nodes.symm.subset (List.mem_append_right _ hv₀)) recipe hr
      rw [d1,ws1]
      exact ownerForm_append T _ _ recipe within (shape.normalForm v hv₀ recipe hr)
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv
      have hr₀ : v₀.1 = .inr recipe := by simpa [renameNode] using hr
      have within := W.wf.recipes v₀ (W.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv₀)))
        recipe hr₀
      rw [d1,ws1]
      exact ownerForm_append T _ _ recipe within (shape.normalForm v₀ (C.interior.subset hv₀) recipe hr₀)
    · rw [junctionRecipe_of _ _ _ _ v hv] at hr
      cases hr
      rw [d1]
      exact (T.junctionRecipe_normalForm m'.1 _ _ e₀word (by rw [aWword]; exact oldE₃)).ownerForm
  · -- the letters
    intro e he a ha
    rcases ribbons e he with ⟨-,em,hw⟩ | ⟨-,-,hw⟩ | ⟨-,sh,hw⟩
    · rw [d1,hw] at ha
      exact shape.letters e em a ha
    · rw [d1,hw] at ha
      exact Or.inl (oldE₃ a ha)
    · rw [d1,hw,List.mem_singleton] at ha
      subst ha
      right
      cases sh
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · -- the old nodes touch ribbons of old letters only
    intro v hv p hp a ha
    have hvo := hv
    simp only [chordOldAfter,chordInterior,chordNamesOf,List.mem_append] at hvo
    rcases hvo with (hv' | hv') | hv'
    · have hv₀ := eraseAll_subset _ _ v hv'
      have vIn : v ∈ s.1.2.2 := W.nodes.symm.subset (List.mem_append_right _ hv₀)
      have pIn : p.1 ∈ s.1.2.1.map Prod.fst := W.wf.ports v vIn p hp
      have rIn : p.1 ∈ m'.2.1.map Prod.fst := W'.wf.ports v (oldIn v hv) p hp
      rw [d1,low p.1 rIn (below _ pIn)] at ha
      exact shape.oldPorts v hv₀ p hp a ha
    · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have vIn : v₀ ∈ s.1.2.2 := W.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv₀))
      have qIn : q.1 ∈ s.1.2.1.map Prod.fst := W.wf.ports v₀ vIn q hq
      have rIn : (if q.1 = u then e₁ else q.1) ∈ m'.2.1.map Prod.fst :=
        W'.wf.ports _ (oldIn _ hv) (_,q.2) (List.mem_map.mpr ⟨q,hq,rfl⟩)
      have e₁In : e₁ ∈ s.1.2.1.map Prod.fst :=
        W.stemNames pB e₁ (List.mem_append_right _ (by rw [C.stemP]; simp [chainYs]))
      change a ∈ macroWord m' (if q.1 = u then e₁ else q.1) at ha
      by_cases hu : q.1 = u
      · rw [show (if q.1 = u then e₁ else q.1) = e₁ from by simp [hu]] at rIn ha
        rw [low e₁ rIn (below e₁ e₁In),← wue₁,← hu] at ha
        exact shape.oldPorts v₀ (C.interior.subset hv₀) q hq a ha
      · rw [show (if q.1 = u then e₁ else q.1) = q.1 from by simp [hu]] at rIn ha
        rw [low q.1 rIn (below _ qIn)] at ha
        exact shape.oldPorts v₀ (C.interior.subset hv₀) q hq a ha
    · rcases segJ v hv' p hp with h | h
      · rw [d1,ys p.1 h] at ha; exact oldE₃ a ha
      · have rIn : p.1 ∈ m'.2.1.map Prod.fst := W'.wf.ports v (oldIn v hv) p hp
        rw [d1,low p.1 rIn (by rw [h]; exact below _ he₃),h] at ha
        exact oldE₃ a ha
  · -- the island probes read the old program
    intro p hp
    obtain ⟨labels,words⟩ := shape.probes p hp
    refine ⟨labels,fun w' hw' a ha => ?_⟩
    rw [d1,ws1,word_extendEmpty] at ha
    exact words w' hw' a ha
  · -- the two ends of every old ribbon
    intro e he hold
    rw [d1] at hold ⊢
    exact opposite e he hold
  · -- the physical material
    obtain ⟨rf₀,-,g₂,g₃,g₄⟩ := faces
    exact WrittenData.physicalClause W' (tag3WriteChord_faces T W b M' base below mod C attached col' step rf₀ g₂ g₃ g₄)

end ReplayTable

end SymPlGH.Record.Direct
