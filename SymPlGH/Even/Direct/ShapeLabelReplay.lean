module

public import SymPlGH.Even.Direct.LabelReplayFacts
public import SymPlGH.Even.Direct.NodesAvoid
public import SymPlGH.Even.Direct.NodeClauses
public import SymPlGH.Even.Direct.ShapeHistory
public import SymPlGH.Even.Direct.ClearStepRegion

/-!
# The replay facts of a state that writes the live map

Lemmas 14.23 and 14.34. In a state that writes
the live map the owners are old nodes, which touch ribbons of old letters only (`Shape.owners`): the corners, the COPY
nodes and the physical material are coupons. Its strips are the strips of the stems, of the fringe leaves and of the
grafted decoders, whose chains carry old words (`Shape.strip_ys`): the corners, the COPY nodes, the decoders and the host
passages are no strips, and no old node carries the label of a strip. With the history of the state, whose words of the
starts may be emptied above its base, they give the replay facts of the state (`Shape.labelReplay`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

open SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The owners of a state that writes the live map touch ribbons of old letters only.** -/
theorem Shape.owners {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) :
    ∀ u ∈ m.1.2.2, ∀ recipe, u.1 = .inr recipe → ∀ q ∈ u.2, ∀ a ∈ macroWord m.1 q.1, a.1 ∈ T.oldLetters := by
  intro u hu recipe hr q hq a ha
  rcases shape.mem_nodes u hu with ⟨l,hl⟩ | ho
  · rw [hl] at hr; exact absurd hr (by simp)
  · exact shape.oldPorts u ho q hq a ha

/-- **The strips of a state that writes the live map read old words at their `Y` ports**: they are the strips of the
chains of the stems, of the fringe leaves and of the grafted decoders. -/
theorem Shape.strip_ys {entrance : MacroState} {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) :
    ∀ v ∈ m.1.2.2, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
      (∀ a ∈ macroWord m.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord m.1 yOut, a.1 ∈ T.oldLetters := by
  intro v hv sh legIn yIn yOut legOut hvs
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  -- a strip of a chain of old words
  have link : ∀ (t : Bool) (r : ℕ) (links : List StripLink),
      ChainWords (macroWord m.1) T.oldLetters T.letterPath (T.L.strand t) r links →
      v ∈ linkNodes (T.strip t) r links →
        (∀ a ∈ macroWord m.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord m.1 yOut, a.1 ∈ T.oldLetters := by
    intro t r links cw hl
    obtain ⟨l,hl',a₀,c₀,-,-,rfl⟩ := mem_linkNodes (T.strip t) r links v hl
    simp only [stripNode,Prod.mk.injEq,List.cons.injEq,and_true] at hvs
    obtain ⟨-,-,rfl,-,rfl⟩ := hvs
    obtain ⟨wl,ol,-⟩ := cw.2 l hl'
    exact ⟨ol,fun a ha => ol a (by rw [← wl]; exact ha)⟩
  have unflagged : ∀ w : MacroVertex, (∀ q ∈ w.2, q.2 = false) → v = w →
      (∀ a ∈ macroWord m.1 yIn, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ macroWord m.1 yOut, a.1 ∈ T.oldLetters :=
    fun w hw e => absurd (e.symm.trans hvs) (ne_stripNode_of_unflagged hw _ _ _ _ _)
  have corner : ∀ l a b c : ℕ, ∀ q ∈ (cornerNode l a b c).2, q.2 = false := fun l a b c q hq => by
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  have copy : ∀ ls : List ℕ, ∀ q ∈ (copyNode T.L ls).2, q.2 = false := fun ls q hq => by
    simp only [copyNode,List.mem_map] at hq
    obtain ⟨_,_,rfl⟩ := hq
    rfl
  have decoder : ∀ l a b : ℕ, ∀ q ∈ (decoderNode l a b).2, q.2 = false := fun l a b q hq => by
    simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  have hv' := shape.nodes.subset hv
  simp only [List.mem_append,LiveMap.corners,LiveMap.copies,List.mem_map] at hv'
  rcases hv' with ((((⟨i,-,rfl⟩ | ⟨u,-,rfl⟩) | ⟨ls,-,rfl⟩) | hp) | ho)
  · exact unflagged _ (corner _ _ _ _) rfl
  · exact unflagged _ (copy _) rfl
  · exact unflagged _ (copy _) rfl
  · rcases List.mem_append.mp (D.phys.subset hp) with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨i,hi,hvi⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp hvi with h | h
        · exact link _ _ _ (D.chains i hi) h
        · obtain ⟨f,hf,hvf⟩ := List.mem_flatMap.mp h
          simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hvf
          rcases hvf with hvf | hvf | hvf
          · exact unflagged _ (decoder _ _ _) hvf
          · exact link _ _ _ (D.leaves i hi f hf).2.2.1 hvf
          · exact unflagged _ (corner _ _ _ _) hvf
      · obtain ⟨g,hg,hvg⟩ := List.mem_flatMap.mp h
        simp only [GraftedDecoder.nodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hvg
        rcases hvg with hvg | hvg
        · exact link _ _ _ (D.graftWords g hg).2.1 hvg
        · exact unflagged _ (decoder _ _ _) hvg
    · obtain ⟨g,-,rfl⟩ := List.mem_map.mp h
      have := congrArg (fun w : MacroVertex => w.2.length) hvs
      simp [hostPassNode,stripNode] at this
  · rcases shape.oldNodes v ho with ⟨l,hl,hv1⟩ | ⟨recipe,hv1,-⟩
    · rw [hvs] at hv1
      simp only [stripNode,Sum.inl.injEq] at hv1
      exact absurd (show T.strip sh ∈ T.oldLabels by rw [hv1]; exact hl) (T.strip_not_old sh)
    · rw [hvs] at hv1
      exact absurd hv1 (by simp [stripNode])

/-- **The replay facts of a state that writes the live map** (for Lemma 14.13): the words of the starts of
its history, emptied above its base, give labelled letters that reproduce its ribbons of old letters, with the lengths
of the labelled replay of its starts; its owners touch ribbons of old letters only, and its strips read old words at
their `Y` ports. -/
theorem Shape.labelReplay {entrance : MacroState} {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) :
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧ s.StartsOf Wh ∧
      LabelReplay T s (replayRecord (entranceLabel Wh) s.wiring) ∧
      ∀ e, s.freshBase ≤ e → replayRecord (entranceLabel Wh) s.wiring e = [] := by
  obtain ⟨Wh,agree,hstarts,hist,empty⟩ := shape.history_starts
  exact ⟨Wh,agree,hstarts,⟨hist,fun e => hstarts.replay_length s.wiring e,shape.owners,shape.strip_ys⟩,empty⟩

end SymPlGH.Record.Direct
