module

public import SymPlGH.Even.Direct.StepReplayKeep
public import SymPlGH.Even.Direct.OldSteps

/-!
# The replay of a clearing named at one step

See Section 14. A clearing whose new names are those of one step `K`
(`StepChain`), with auxiliary names of the same step for its events, keeps labelled words that reproduce the ribbons
of old letters when they are empty on the names of the step, and changes no label off them (`clearChainGen_replays`);
so does a clearing between two reorderings of its COPY node (`clearRot_replays`). A region step without fresh
ribbons keeps the replay (`ReplaysOn.replaceRegion_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **A region step without fresh ribbons keeps the replay**: every remaining ribbon keeps its word. -/
theorem ReplaysOn.replaceRegion_nil {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord}
    (rep : ReplaysOn oldLetters m L) (R R' : List MacroVertex) (I : List ℕ) :
    ReplaysOn oldLetters (m.replaceRegion R R' I []) L := by
  intro e he old
  rcases (mem_names_replaceRegion m R R' I [] e).mp he with ⟨hm,hI⟩ | h
  · rw [macroWord_replaceRegion m R R' I [] e hI (by simp)] at old ⊢
    exact rep e hm old
  · exact absurd h (by simp)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The replay of a clearing named at one step** (Section 14). -/
theorem clearChainGen_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (lne : links ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) root links)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (tmpK : ∀ j, ∃ j', tmp j = sweepName base K j')
    (tmpOut : ∀ j, ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]), tmp j ≠ w)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    ReplaysOn T.oldLetters (T.clearOpt m t root links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀)
      (replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp links ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts))) ∧
    ∀ x, (∀ j, x ≠ sweepName base K j) →
      replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp links ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts)) x = L x := by
  obtain ⟨-,-,outNe,tsNe,ndts,tsJ,outJ⟩ := sc
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have B'New : chainOut (sweepName base K 0) ts ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  have tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ sweepName base K 0 ∧
      x ≠ chainOut (sweepName base K 0) ts := fun x hx =>
    ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩
  have ports_in : ∀ v ∈ copyNode T.L (root :: others) :: linkNodes (T.strip t) root links, ∀ p ∈ v.2,
      p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp
  have inRoot : root ∈ m.2.1.map Prod.fst := ports_in _ List.mem_cons_self (root,false) (by simp [copyNode])
  have rootOut : root ∉ (linkLegs root links).tail.dropLast := by
    have ndl : (linkLegs root links).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
    rw [linkLegs_eq_cons_tail root links] at ndl
    exact fun h => (List.nodup_cons.mp ndl).1 (List.dropLast_subset _ h)
  have ysIn : ∀ x ∈ chainYs links, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip t) root links x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact ports_in v (List.mem_cons_of_mem _ hv) p hp'
  have inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact ysIn _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · exact ysIn _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have rootWord : ∃ a ∈ macroWord m root, a.1 ∉ T.oldLetters :=
    ⟨_,by rw [cw.1 root (head_mem_linkLegs root links)]; exact List.mem_singleton_self _,T.strand_notOld t⟩
  have freshT : ∀ j, L (tmp j) = [] := fun j => by
    obtain ⟨j',e⟩ := tmpK j; rw [e]; exact emptyL j'
  have outK : ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]),
      ∃ j, w = sweepName base K j := by
    intro w hw
    rcases List.mem_cons.mp hw with h | hw
    · exact ⟨0,h⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact tsJ w (List.mem_append_right _ hw)
    · rw [List.mem_singleton.mp hw]; exact outJ
  have freshW : ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]), L w = [] :=
    fun w hw => by obtain ⟨j,e⟩ := outK w hw; rw [e]; exact emptyL j
  have tmpOut' : ∀ j, tmp j ∉ m.2.1.map Prod.fst ∧
      ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]), tmp j ≠ w := fun j =>
    ⟨by obtain ⟨j',e⟩ := tmpK j; rw [e]; exact new j',tmpOut j⟩
  obtain ⟨r,off⟩ := T.replaysOn_clearOpt m (NamesOK.of_wellFormed wf) t root links ts (sweepName base K 0)
    (chainOut (sweepName base K 0) ts) e₀ inRoot rootOut inCross (new 0) B'New outNe.symm tsFresh ndts rootWord
    (chainCross_old cw) tmp inj L rep freshT freshW tmpOut'
  simp only [lne,↓reduceIte] at r off
  refine ⟨r,fun x hx => off x (fun h => ?_) (fun j h => ?_)⟩
  · obtain ⟨j,e⟩ := outK x h
    exact hx j e
  · obtain ⟨j',e⟩ := tmpK j
    exact hx j' (h.trans e)

/-- **The replay of a clearing between two reorderings of the COPY node** (Section 14). -/
theorem clearRot_replays (m : Macro) (wf : m.WellFormed) (t : Bool) (f : ℕ) (l₀ others : List ℕ)
    (Lk : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ) (lne : Lk ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts) (pr : l₀.Perm (f :: others))
    (hn : m.2.2.Perm ((copyNode T.L l₀ :: linkNodes (T.strip t) f Lk) ++ Z))
    (nd : (others ++ (linkLegs f Lk ++ chainYs Lk)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j) (l₂ : List ℕ)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (tmpK : ∀ j, ∃ j', tmp j = sweepName base K j')
    (tmpOut : ∀ j, ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]), tmp j ≠ w)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    ReplaysOn T.oldLetters (T.permCopy (T.clearOpt (T.permCopy m l₀ (f :: others)) t f Lk ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts) e₀) (linkEnd f Lk :: ts.map (·.2.1)) l₂)
      (replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp Lk ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts))) ∧
    ∀ x, (∀ j, x ≠ sweepName base K j) →
      replayRecord L (clearEvents (fun e => (macroWord m e).length) tmp Lk ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts)) x = L x := by
  obtain ⟨-,wf₁,hn₁,cw₁,fresh₁,w₁⟩ := T.clearRot_steps m wf t f l₀ others Lk Z base K pr hn cw fresh
  set m₁ := T.permCopy m l₀ (f :: others) with hm₁
  have len : (fun e => (macroWord m₁ e).length) = fun e => (macroWord m e).length := funext fun e => by rw [w₁]
  obtain ⟨r,off⟩ := T.clearChainGen_replays m₁ wf₁ t f others Lk Z base K e₀ lne ts sc hn₁ nd cw₁ fresh₁ tmp inj tmpK
    tmpOut L (T.replaysOn_permCopy m l₀ (f :: others) rep) emptyL
  rw [len] at r off
  exact ⟨T.replaysOn_permCopy _ _ l₂ r,off⟩

end ReplayTable

end SymPlGH.Record.Direct
