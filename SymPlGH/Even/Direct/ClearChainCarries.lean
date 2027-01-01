module

public import SymPlGH.Even.Direct.StepCarries

/-!
# The clearings named at one step carry the label invariants

Lemmas 14.7, 14.23 and 14.34. A clearing whose new names are those of
one step `K` (`StepChain`), with auxiliary names of the same step for its events, carries the label invariants and keeps
the replay facts (`ReplayTable.clearChainGen_carries`), when the labelled letters are empty on the names of the step; so
does a clearing between two reorderings of its COPY node (`ReplayTable.clearRot_carries`). The auxiliary names of the
clearings of the black bigon move are no new legs (`clearAux_legs`). Both clearings also carry the owner labels, from
the same derivation (`ReplayTable.clearChainGen_carriesOwners`, `ReplayTable.clearRot_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The auxiliary names of the events of a clearing along a reversed chain are none of its new legs. -/
theorem clearAux_legs (base K : ℕ) (os : List ℕ) (j : ℕ) :
    clearAux base K os j ∉ (clearChainRev base K os).map (·.2.1) := by
  intro h
  rw [clearChainRev_new] at h
  obtain ⟨j', hj', e⟩ := clearNames_le base K os.reverse _ (Or.inr (Or.inr (Or.inr (List.mem_reverse.mp h))))
  unfold clearAux at e
  have := (sweepName_injective base e).2
  rw [List.length_reverse] at hj'
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A clearing named at one step carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.7 and 14.23): the hypotheses of the replay of the clearing
(`clearChainGen_replays`), the words of the other legs,
the auxiliary names off the new legs, and the labelled letters empty on the names of the step; the replay changes no
label off the step. -/
theorem clearChainGen_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (lne : links ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts)
    (hn : st.1.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) root links)
    (wO : ∀ o ∈ others, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (tmpK : ∀ j, ∃ j', tmp j = sweepName base K j')
    (tmpOut : ∀ j, ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]), tmp j ≠ w)
    (tmpLegs : ∀ j, tmp j ∉ ts.map (·.2.1))
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp links ts
      (sweepName base K 0) (chainOut (sweepName base K 0) ts)))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.clearOpt st.1 t root links ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts) e₀) (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts
          (sweepName base K 0) (chainOut (sweepName base K 0) ts))) ∧
      LabelReplay T (st.afterMove (T.clearOpt st.1 t root links ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts) e₀) (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts
          (sweepName base K 0) (chainOut (sweepName base K 0) ts)))
        (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts))) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.clearOpt st.1 t root links ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts) e₀) (clearEvents (fun e => (macroWord st.1 e).length) tmp links ts
          (sweepName base K 0) (chainOut (sweepName base K 0) ts))) := by
  obtain ⟨rep, off⟩ := T.clearChainGen_replays st.1 wf t root others links Y base K e₀ lne ts sc hn nd cw fresh tmp
    inj tmpK tmpOut L lr.replays emptyL
  obtain ⟨tsne, hfst, outNe, tsNe, ndts, tsJ, outJ⟩ := sc
  subst hfst
  have new : ∀ j, sweepName base K j ∉ st.1.ribbonNames := sweepName_not_mem st.1 base K fresh
  have outIn : ∀ w ∈ chainMiddles ts ++ [chainOut (sweepName base K 0) ts], ∃ j, w = sweepName base K j := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact tsJ w (List.mem_append_right _ hw)
    · rw [List.mem_singleton.mp hw]; exact outJ
  have h := T.clearOpt_carriesOwners listOne tsrc st t root links ts (sweepName base K 0)
    (chainOut (sweepName base K 0) ts) e₀ tmp Y wf lne hn nd cw wO (new 0)
    (by obtain ⟨j, e⟩ := outJ; rw [e]; exact new j) outNe.symm empty helen mates tsne rfl
    (fun x hx => ⟨by obtain ⟨j, e⟩ := tsJ x hx; rw [e]; exact new j, (tsNe x hx).1, (tsNe x hx).2⟩) ndts inj
    (fun j => by obtain ⟨j', e⟩ := tmpK j; rw [e]; exact new j')
    (fun j => ⟨tmpOut j _ List.mem_cons_self, tmpOut j _ (by simp), fun h => by
      rcases List.mem_append.mp h with h | h
      · exact tmpLegs j h
      · exact tmpOut j _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)) rfl⟩)
    rec lr (fun j => by obtain ⟨j', e⟩ := tmpK j; rw [e]; exact emptyL j') (emptyL 0)
    (fun w hw => by obtain ⟨j, e⟩ := outIn w hw; rw [e]; exact emptyL j) rep
  exact ⟨⟨h.1.1, h.1.2, off⟩, h.2⟩

/-- **A clearing between two reorderings of the COPY node carries the labels and the owner labels and keeps the
replay facts** (Lemmas 14.7 and 14.23): the COPY node read from the root of the chain, the clearing named at the
step `K`, and the COPY node read in the order `l₂` of its new legs. -/
theorem clearRot_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (t : Bool) (f : ℕ) (l₀ others : List ℕ)
    (Lk : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ) (lne : Lk ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts) (pr : l₀.Perm (f :: others))
    (hn : st.1.2.2.Perm ((copyNode T.L l₀ :: linkNodes (T.strip t) f Lk) ++ Z))
    (nd : (others ++ (linkLegs f Lk ++ chainYs Lk)).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (wO : ∀ o ∈ others, macroWord st.1 o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (l₂ : List ℕ) (pr₂ : (linkEnd f Lk :: ts.map (·.2.1)).Perm l₂)
    (tmp : ℕ → ℕ) (inj : Function.Injective tmp) (tmpK : ∀ j, ∃ j', tmp j = sweepName base K j')
    (tmpOut : ∀ j, ∀ w ∈ sweepName base K 0 :: (chainMiddles ts ++ [chainOut (sweepName base K 0) ts]), tmp j ≠ w)
    (tmpLegs : ∀ j, tmp j ∉ ts.map (·.2.1))
    (rec : WiringWellFormed (st.wiring ++ clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts
      (sweepName base K 0) (chainOut (sweepName base K 0) ts)))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base K j) = []) :
    (CarriesLabels T listOne tsrc st (st.afterMove (T.permCopy (T.clearOpt (T.permCopy st.1 l₀ (f :: others)) t f Lk ts
        (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀) (linkEnd f Lk :: ts.map (·.2.1)) l₂)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts))) ∧
      LabelReplay T (st.afterMove (T.permCopy (T.clearOpt (T.permCopy st.1 l₀ (f :: others)) t f Lk ts
        (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀) (linkEnd f Lk :: ts.map (·.2.1)) l₂)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts)))
        (replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts))) ∧
      ∀ x, (∀ j, x ≠ sweepName base K j) →
        replayRecord L (clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts)) x = L x) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.permCopy (T.clearOpt (T.permCopy st.1 l₀ (f :: others)) t f Lk ts
        (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀) (linkEnd f Lk :: ts.map (·.2.1)) l₂)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts))) := by
  have strandOld := T.strand_notOld t
  -- the COPY node read from the root of the chain
  have phys₀ : ∀ e ∈ l₀, ∀ a ∈ macroWord st.1 e, a.1 ∉ T.oldLetters := fun e he a ha => by
    have hw : macroWord st.1 e = [(T.L.strand t,false)] := by
      rcases List.mem_cons.mp (pr.subset he) with rfl | he
      · exact cw.1 _ (head_mem_linkLegs _ _)
      · exact wO e he
    rw [hw, List.mem_singleton] at ha
    rw [ha]
    exact strandOld
  have hn₀ : st.1.2.2.Perm ([copyNode T.L l₀] ++ (linkNodes (T.strip t) f Lk ++ Z)) := hn.trans (by simp)
  have rec₀ : WiringWellFormed st.wiring := wiringWellFormed_of_append_left rec
  obtain ⟨c₁, lr₁⟩ := T.permCopy_carries listOne tsrc st l₀ (f :: others) pr rec₀ wf _ hn₀ phys₀ lr
  obtain ⟨-, wf₁, hn₁, cw₁, fresh₁, w₁⟩ := T.clearRot_steps st.1 wf t f l₀ others Lk Z base K pr hn cw fresh
  set m₁ := T.permCopy st.1 l₀ (f :: others) with hm₁
  set st₁ := st.afterMove m₁ [] with hst₁
  have o₁ : CarriesOwners T listOne tsrc st st₁ := fun _ hs =>
    T.permCopy_owners listOne tsrc st l₀ (f :: others) pr rec₀ wf _ hn₀ phys₀ hs
  have wO₁ : ∀ o ∈ others, macroWord m₁ o = [(T.L.strand t,false)] := fun o ho => (w₁ o).trans (wO o ho)
  have E₁ : clearEvents (fun e => (macroWord m₁ e).length) tmp Lk ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts) = clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts
        (sweepName base K 0) (chainOut (sweepName base K 0) ts) := by
    have hl : (fun e => (macroWord m₁ e).length) = fun e => (macroWord st.1 e).length := funext fun e => by rw [w₁]
    rw [hl]
  have rec₁ : WiringWellFormed ((st.wiring ++ []) ++ clearEvents (fun e => (macroWord m₁ e).length) tmp Lk ts
      (sweepName base K 0) (chainOut (sweepName base K 0) ts)) := by
    rw [List.append_nil, E₁]; exact rec
  -- the clearing
  obtain ⟨⟨c₂, lr₂, off⟩, o₂⟩ := T.clearChainGen_carriesOwners listOne tsrc st₁ wf₁ t f others Lk Z base K e₀ lne ts sc
    hn₁ nd cw₁ wO₁ fresh₁ empty helen mates tmp inj tmpK tmpOut tmpLegs rec₁ lr₁ emptyL
  -- the COPY node read in the order `l₂`
  obtain ⟨-, wf₂, n₂, keep₂, -, legs₂, -, -, -, -, -⟩ := T.clearChainGen_spec m₁ wf₁ t f others Lk Z base K e₀ lne
    ts sc hn₁ nd cw₁ wO₁ fresh₁ empty helen mates
  set m₂ := T.clearOpt m₁ t f Lk ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀ with hm₂
  have hn₂ : m₂.2.2.Perm ([copyNode T.L (linkEnd f Lk :: ts.map (·.2.1))] ++
      (Z ++ T.clearExtra m₁ t Lk ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀)) := by
    refine n₂.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have legsNd : (linkLegs f Lk).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have endIn : linkEnd f Lk ∈ m₁.2.1.map Prod.fst := by
    obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) f Lk lne _ (linkEnd_mem f Lk))
    obtain ⟨q, hq', e⟩ := List.mem_map.mp hq
    rw [← e]
    exact wf₁.ports v (hn₁.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) q hq'
  have endOut : linkEnd f Lk ∉ clearRemoved f Lk := by
    simp only [clearRemoved, lne, ↓reduceIte]
    have nd' := legsNd
    rw [linkLegs_split f Lk lne] at nd'
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp nd'
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact h₁ (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _))
    · exact (List.nodup_append.mp h₂).2.2 _ h _ (List.mem_singleton_self _) rfl
  have phys₂ : ∀ e ∈ linkEnd f Lk :: ts.map (·.2.1), ∀ a ∈ macroWord m₂ e, a.1 ∉ T.oldLetters :=
    fun e he a ha => by
      have hw : macroWord m₂ e = [(T.L.strand t,false)] := by
        rcases List.mem_cons.mp he with rfl | he
        · rw [(keep₂ _ endIn endOut).2, w₁]
          exact cw.1 _ (linkEnd_mem f Lk)
        · exact legs₂ e he
      rw [hw, List.mem_singleton] at ha
      rw [ha]
      exact strandOld
  set st₂ := st₁.afterMove (T.clearOpt st₁.1 t f Lk ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀)
    (clearEvents (fun e => (macroWord st₁.1 e).length) tmp Lk ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts)) with hst₂
  obtain ⟨c₃, lr₃⟩ := T.permCopy_carries listOne tsrc st₂ (linkEnd f Lk :: ts.map fun x : ℕ × ℕ × ℕ => x.2.1) l₂
    pr₂ rec₁ wf₂ _ hn₂ phys₂ lr₂
  have o₃ : CarriesOwners T listOne tsrc st₂ (st₂.afterMove (T.permCopy st₂.1
      (linkEnd f Lk :: ts.map fun x : ℕ × ℕ × ℕ => x.2.1) l₂) []) := fun _ hs =>
    T.permCopy_owners listOne tsrc st₂ _ l₂ pr₂ rec₁ wf₂ _ hn₂ phys₂ hs
  -- the three steps are one move
  have e₃ : st₂.afterMove (T.permCopy st₂.1 (linkEnd f Lk :: ts.map fun x : ℕ × ℕ × ℕ => x.2.1) l₂) [] =
      st.afterMove (T.permCopy (T.clearOpt (T.permCopy st.1 l₀ (f :: others)) t f Lk ts (sweepName base K 0)
        (chainOut (sweepName base K 0) ts) e₀) (linkEnd f Lk :: ts.map (·.2.1)) l₂)
        (clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts (sweepName base K 0)
          (chainOut (sweepName base K 0) ts)) := by
    simp only [hst₂, hst₁, MacroState.afterMove_afterMove, List.nil_append, List.append_nil]
    congr 1
  have hE : clearEvents (fun e => (macroWord st₁.1 e).length) tmp Lk ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts) = clearEvents (fun e => (macroWord st.1 e).length) tmp Lk ts
        (sweepName base K 0) (chainOut (sweepName base K 0) ts) := E₁
  rw [hE, e₃] at lr₃
  rw [hE] at off
  exact ⟨⟨(c₁.trans (c₂.trans c₃)).of_eq e₃, lr₃, off⟩,
    (CarriesOwners.trans c₁ o₁ (CarriesOwners.trans c₂ o₂ o₃)).of_eq e₃⟩

end ReplayTable

end SymPlGH.Record.Direct
