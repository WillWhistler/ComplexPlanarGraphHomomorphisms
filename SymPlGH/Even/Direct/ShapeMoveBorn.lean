module

public import SymPlGH.Even.Direct.GatherShape

/-!
# The state after a move with born wires writes the live map after the cut

Theorem 14.10 and Lemma 14.23. A move from a state that writes
the live map `M`, to a drawing written by data on the live map `M'` after the cut, with a face assignment of those data,
plane, whose old nodes are nodes the gather writes, whose new words read old and physical letters, whose ribbons of old
letters are based at the source one and keep a port of each flag, and whose events are well formed, named at the slots
of the move and replay the ribbons of old letters, gives a shape of `M'` (`ReplayTable.Shape.afterBornAt`): the state
after the drawing, the events and the born wires (`MacroState.afterBorn`). The record and the history are those of
`ReplayTable.Shape.afterRunBorn`, read on the drawing after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after a move with born wires writes the live map after the cut** (for Lemma 14.13):
from a state that writes `M`, a drawing written by data on `M'` with a face assignment of them, plane, with old nodes
the gather writes, new words of old and physical letters, based and flagged old ribbons, and events above the base that
replay the old ribbons from the history of the state below its base and the words `Wb` of the born wires `B` above it,
gives a shape of `M'`. -/
theorem Shape.afterBornAt (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs [] physical old)
    (m' : Macro) (E : List WiringEvent) (B : List (ℕ × Word)) (Wb : ℕ → Word) {hostIn' : ℕ → ℕ}
    {legs' : ℕ → List ℕ} {physical' old' : List MacroVertex} {root' : ℕ → ℕ} {stem' : ℕ → List StripLink}
    {fringe' : ℕ → List FringeLeaf} (rf' : ℕ → ℕ)
    (W' : WrittenData T M' m' hostIn' legs' physical' old' root' stem' fringe')
    (f₁ : M'.count ≠ 0 → ∀ e ∈ m'.ribbonNames, (∃ a ∈ macroWord m' e, a.1 ∈ T.oldLetters) →
      rf' e ∈ M'.darts ∧ M'.black (rf' e) = false)
    (f₂ : ∀ v ∈ old', ∀ p ∈ v.2, ∀ p' ∈ v.2, M'.SameFace (rf' p.1) (rf' p'.1))
    (f₃ : ∀ i ∈ M'.blackDarts, ∀ f ∈ fringe' i, M'.SameFace (M'.pair i) (rf' f.input) ∧
      ∀ link ∈ f.links, M'.SameFace (M'.pair i) (rf' link.1) ∧ M'.SameFace (M'.pair i) (rf' link.2.1))
    (f₄ : ∀ i ∈ M'.blackDarts, ∀ link ∈ stem' i, ∃ w ∈ M'.darts, M'.rot w = i ∧
      M'.SameFace (M'.pair i) (rf' (if link.2.2.2 then link.2.1 else link.1)) ∧
      M'.SameFace w (rf' (if link.2.2.2 then link.1 else link.2.1)))
    (planar : m'.toMap.IsPlanar) (gD : ∀ v ∈ old', T.GatherNode m' v)
    (prog : ∃ more : WordProgram, m'.1 = s.1.1 ++ more ∧ ∀ n ∈ more, NodeLetters s.1.1 T.LetterOK n)
    (based : T.OldBased m') (opp : OldOpposite T.oldLetters m')
    (wf : WiringWellFormed E) (outputs : OutputsFrom s.freshBase 0 E)
    (replay : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters s.1 L →
      (∀ k j, L (sweepName s.freshBase k j) = entranceLabel Wb (sweepName s.freshBase k j)) →
      ReplaysOn T.oldLetters m' (replayRecord L E))
    (bornAbove : ∀ p ∈ B, s.freshBase ≤ p.1) (bornNodup : (B.map Prod.fst).Nodup)
    (bornWords : ∀ e, s.freshBase ≤ e → Wb e = bornWb B e) :
    Shape T entrance M' (s.afterBorn m' E B) hostIn' legs' [] physical' old' := by
  have oldPorts' : ∀ v ∈ old', ∀ p ∈ v.2, ∀ a ∈ macroWord m' p.1, a.1 ∈ T.oldLetters := fun v hv =>
    (gD v hv).2.2.2
  obtain ⟨more,hmore,ok⟩ := prog
  -- the new words of the program read old and physical letters
  have newLetters : ∀ w', s.1.1.length ≤ w' → ∀ a ∈ m'.1.word w', T.LetterOK a.1 := by
    intro w' hw a ha
    rw [hmore] at ha
    exact word_append_letters s.1.1 more T.LetterOK ok w' hw a ha
  -- the history: the labelled words of the state below the fresh base, those of the born wires above it
  have entBelow := shape.entrance_below
  have startsBelow := startsBelow_of_named shape.strands
  obtain ⟨Wh,agree,starts,hist,-⟩ := shape.history_starts
  classical
  let W₂ : ℕ → Word := fun e => if s.freshBase ≤ e then Wb e else Wh e
  have inputsBelow : ∀ e ∈ recordNames s.wiring, ¬ s.freshBase ≤ e := fun e he => by
    obtain ⟨ev,hev,he'⟩ := List.mem_flatMap.mp he
    obtain ⟨iv,hiv,rfl⟩ := List.mem_map.mp he'
    exact Nat.not_le.mpr (s.recordName_lt_freshBase hev hiv)
  have agreeBelow : ∀ e, ¬ s.freshBase ≤ e →
      replayRecord (entranceLabel W₂) s.wiring e = replayRecord (entranceLabel Wh) s.wiring e :=
    replayRecord_agree (fun e => s.freshBase ≤ e) s.wiring
      (fun x hx => entranceLabel_eq_of (by simp only [W₂,hx,↓reduceIte])) inputsBelow
  have rep₀ : ReplaysOn T.oldLetters s.1 (replayRecord (entranceLabel W₂) s.wiring) := fun e he hold => by
    rw [agreeBelow e (Nat.not_le.mpr (s.drawingName_lt_freshBase he))]
    exact hist e he hold
  have fresh₀ : ∀ k j, replayRecord (entranceLabel W₂) s.wiring (sweepName s.freshBase k j) =
      entranceLabel Wb (sweepName s.freshBase k j) := by
    intro k j
    have ge : s.freshBase ≤ sweepName s.freshBase k j := by unfold sweepName; omega
    rw [replayRecord_off _ _ _ fun h => inputsBelow _ h ge]
    exact entranceLabel_eq_of (by simp only [W₂,ge,↓reduceIte])
  have rep := replay _ rep₀ fresh₀
  -- the record with the continuations of the born wires onto themselves
  have namesBorn : ∀ {e}, e ∈ recordNames (s.wiring ++ E) → e ∈ recordNames (s.wiring ++ E ++ bornEvents B) := by
    intro e he
    simp only [recordNames,List.flatMap_append,List.mem_append] at he ⊢
    exact Or.inl he
  have wiringBorn : WiringWellFormed (s.wiring ++ E ++ bornEvents B) := by
    rw [List.append_assoc]
    refine wiringWellFormed_append_of_base s _ shape.wiring
      (wiringWellFormed_append _ _ wf (wiringWellFormed_bornEvents B) (fun ev hev creates => ?_)
        (fun ev hev _ _ _ _ _ _ _ => ?_)) (fun ev hev out hout => ?_)
    · obtain ⟨p,-,rfl⟩ := List.mem_map.mp hev
      rcases creates with h | h | h <;> simp [WiringEvent.continuation,WiringEvent.cut,WiringEvent.join,
        WiringEvent.subdivide] at h
    · obtain ⟨p,-,rfl⟩ := List.mem_map.mp hev
      exact ⟨_,rfl⟩
    · rcases List.mem_append.mp hev with hev | hev
      · obtain ⟨k,j,-,e⟩ := outputs ev hev out hout
        rw [e]
        unfold sweepName
        exact Or.inr (by omega)
      · obtain ⟨p,-,rfl⟩ := List.mem_map.mp hev
        exact Or.inl ⟨_,rfl⟩
  have strandsBorn : ∀ st ∈ s.strands ++ bornStarts B, st.1 ∈ recordNames (s.wiring ++ E ++ bornEvents B) := by
    intro st hst
    rcases List.mem_append.mp hst with h | h
    · exact namesBorn (by
        simp only [recordNames,List.flatMap_append,List.mem_append]
        exact Or.inl (shape.strands st h))
    · simp only [bornStarts,List.mem_flatMap,List.mem_map,List.mem_range] at h
      obtain ⟨p,hp,j,-,rfl⟩ := h
      simp only [recordNames,List.flatMap_append,List.mem_append] at ⊢
      exact Or.inr (mem_recordNames_bornEvents hp)
  -- the starts after the move are the positions of `W₂`
  have bornOff : ∀ x, x < s.freshBase → x ∉ B.map Prod.fst := fun x hx hxB => by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hxB
    have := bornAbove p hp
    omega
  have startsBorn : (s.afterBorn m' E B).StartsOf W₂ := by
    intro x
    show (startsLabelled (s.strands ++ bornStarts B) x).map Prod.snd = (entranceLabel W₂ x).map Prod.snd
    rw [startsLabelled_append,List.map_append]
    by_cases hx : s.freshBase ≤ x
    · have off : startsLabelled s.strands x = [] := by
        unfold startsLabelled
        rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
        intro st hst hst'
        have := startsBelow st hst
        have := of_decide_eq_true hst'
        omega
      rw [off,List.map_nil,List.nil_append,startsLabelled_bornStarts B bornNodup x,
        entranceLabel_eq_of (W₁ := W₂) (W₂ := bornWb B) (by simp only [W₂,hx,↓reduceIte]; exact bornWords x hx)]
    · rw [startsLabelled_bornStarts_off (bornOff x (Nat.not_le.mp hx)),List.map_nil,List.append_nil,starts x]
      exact congrArg (List.map Prod.snd) (entranceLabel_eq_of (by simp only [W₂,hx,↓reduceIte]))
  refine
    { wellFormed := W'.wf
      plane := Macro.isPlaneDrawing_nestingOf m' planar
      nodes := W'.nodes
      legWord := fun i hi => (W'.legWord T hi).trans (by simp [LiveMap.letter,PhysicalLabels.strand])
      hostWord := W'.hostWord
      oldNodes := fun v hv => (gD v hv).1
      oldNatural := fun v hv => (gD v hv).2.1
      normalForm := fun v hv => (gD v hv).2.2.1
      letters := W'.letters T oldPorts'
      oldPorts := oldPorts'
      oldBased := based
      entranceNames := fun e he => by
        have := shape.entranceNames e he
        simp only [MacroState.afterBorn,MacroState.wiring,recordNames,List.flatMap_append,List.mem_append] at this ⊢
        exact Or.inl (Or.inl this)
      probes := ?_
      probesWithin := fun p hp => by
        show p.Within m'.1.length
        rw [hmore,List.length_append]
        exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
      wiring := wiringBorn
      strands := strandsBorn
      opposite := opp
      history := ⟨W₂,fun e he => by
        have lt := entBelow e he
        simp only [W₂,Nat.not_le.mpr lt,↓reduceIte]
        exact agree e he,startsBorn,by
        show ReplaysOn T.oldLetters m' (replayRecord (entranceLabel W₂) (s.wiring ++ E ++ bornEvents B))
        rw [replayRecord_afterBorn,replayRecord_append]
        exact rep⟩
      physicalClause := ⟨root',stem',fringe',fun k => (fringe' k).map HostItem.leaf,[],rf',
        { ends := W'.ends
          copyLegs := W'.copyLegs
          copy_rot := W'.copy_rot
          leafItems := fun i _ => filterMap_leaf_map_leaf _
          paths := fun i hi => (hostPathI_map_leaf _ _ _).mpr (W'.paths i hi)
          passClosed := by
            simp only [filterMap_opens_map_leaf,filterMap_closes_map_leaf,flatMap_fun_nil]
            exact List.Perm.refl _
          passFaces := fun i _ j _ g hg => by
            simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
          passWords := fun i _ g hg => by
            simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
          roots := by simp
          phys := ?_
          graftWords := fun g hg => absurd hg List.not_mem_nil
          graftShores := fun _ _ g hg => absurd hg List.not_mem_nil
          graftLegs := by simp
          chains := W'.chains
          leaves := W'.leaves
          stemOld := W'.stemOld
          stemYs := W'.stemYs
          stemsApart := W'.stemsApart
          leafOlds := W'.leafOlds
          hostOutWord := W'.hostOutWord
          faceDarts := f₁
          faceOld := f₂
          faceLeaves := f₃
          faceStems := f₄
          faceGrafts := fun _ _ g hg => absurd hg List.not_mem_nil }⟩ }
  · -- the island probes read the old program or new words of old and physical letters
    intro p hp
    obtain ⟨labels,words⟩ := shape.probes p hp
    refine ⟨labels,fun w' hw a ha => ?_⟩
    by_cases hlt : w' < s.1.1.length
    · have same : m'.1.word w' = s.1.1.word w' := by rw [hmore]; exact WordProgram.word_append _ _ hlt
      exact words w' hw a (by rw [← same]; exact ha)
    · exact newLetters w' (by omega) a ha
  · simp only [filterMap_opens_map_leaf,flatMap_fun_nil,List.map_nil,List.append_nil]
    simpa using W'.phys

end ReplayTable

end SymPlGH.Record.Direct
